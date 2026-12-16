#!/bin/bash
#SBATCH --job-name=tpls_refine_odd
#SBATCH --cpus-per-task=1
#SBATCH --mem-per-cpu=8G
#
# --account, --time, --array, --output and --export are supplied on the sbatch command line by submit_batch_dynamic.sh and override the
# placeholders below. They're only here so this script is also sbatch-able by itself while testing on a single index.
#SBATCH --account=__SET_ME__
#SBATCH --time=00:10:00
#SBATCH --array=1-1
#
# Expects ONE argument: the idxmap file; line N holds "i path" for array task N (written by submit_batch_dynamic.sh).
# path is "-" for the template's own run (root cubing, r=ROOT_R), or the chain of cubes that were split off, outermost first, e.g. "37" or "37/5":
# the job then runs that split (template_NNNN/splits/s37[/splits/s5], r=SPLIT_R at every level, see lib_dynamic.sh) instead of the template.
# One job = one core = one template or one split. A job that runs out of time is simply resumed by the next job on the same cubes file.

set -uo pipefail

# ---------------------------------------------------------------------
# EDIT THESE for your layout on the clusters
# ---------------------------------------------------------------------
WORKDIR="${PROJECTDIR:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}"

BINDIR="$HOME/projects/def-stevens/mo13/Refinement-with-Candidate-Lines-in-Odd-Relation"
BINARY="${BINARY:-./template_dynamic}"     # compiled with ISCLUSTER=1, lives in BINDIR

RANGES_CONF="$WORKDIR/ranges.conf"

# Optional overrides, passed to the binary only when set (otherwise its compiled-in ISCLUSTER=1 defaults are used).
BIN_FILE="${BIN_FILE:-}"       # --bin   (templates.bin)
MARCH_CU="${MARCH_CU:-}"       # --march-cu

OUTPUTDIR="${OUTPUTDIR:-${SCRATCH:?SCRATCH is not set -- are you on the cluster?}/sat_solver/runs_odd}"

# Time left under the SLURM limit for the graceful stop. SIGTERM is sent at (limit - MARGIN); the binary then stops the cube in flight right away (that cube
# is solved again by the next job) and exits. SIGKILL follows KILL_GRACE seconds later, which only has to cover that unwinding. MARGIN must be > KILL_GRACE.
# The binary also gets --deadline = the SIGTERM time and does not start a cube that cannot use its full timeout before it, so very little work is thrown away.
# The job time must exceed the cube timeout plus about 10 minutes of setup, or the binary refuses to start (lower CUBE_TIMEOUT for short test jobs).
MARGIN="${MARGIN:-600}"
KILL_GRACE="${KILL_GRACE:-120}"
CUBE_TIMEOUT="${CUBE_TIMEOUT:-}"           # --cube-timeout (seconds); empty = the binary's default. The same value must be used for every job of a template.
MAX_SPLIT_DEPTH="${MAX_SPLIT_DEPTH:-}"     # --max-split-depth; empty = the binary's compiled-in default (see g_maxSplitDepth in template_dynamic.cpp).
                                           # Must be at least the depth of every split path submitted, and the same for all jobs of a template.
# ROOT_R / SPLIT_R (r=100 first pass, r=40 for every split) come from lib_dynamic.sh and are passed to the binary explicitly.
# ---------------------------------------------------------------------

source "$WORKDIR/lib_dynamic.sh"

module load gcc/13.3

IDXMAP="${1:?usage: sbatch run_array_task_dynamic.sh <idxmap_file>}"

read -r i path_arg < <(sed -n "${SLURM_ARRAY_TASK_ID}p" "$IDXMAP")
if [[ -z "${i:-}" ]]; then
    echo "Array task $SLURM_ARRAY_TASK_ID has no entry in $IDXMAP -- nothing to do."
    exit 0
fi
path_arg="${path_arg:--}"
is_split=0
[[ "$path_arg" != "-" ]] && is_split=1

TEMPLATE_DIR="$OUTPUTDIR/template_$(printf '%04d' "$i")"
# NODE_DIR: where this job's run lives: the template folder itself, or the folder of the split it continues (the binary creates the same folders)
NODE_DIR=$(split_node_dir "$TEMPLATE_DIR" "$path_arg")
mkdir -p "$NODE_DIR"
WHAT="i=$i"; (( is_split )) && WHAT="i=$i split $path_arg"

jobid="${SLURM_ARRAY_JOB_ID:-manual}_${SLURM_ARRAY_TASK_ID:-0}"
logfile="$NODE_DIR/dynamic_${jobid}.log"

if is_run_completed "$NODE_DIR"; then
    echo "$WHAT already has a completed log -- skipping."
    exit 0
fi

hours=$(lookup_hours "$i" "$RANGES_CONF")
budget=$(( ${JOB_TIME_SECONDS:-$((hours * 3600))} - MARGIN ))
(( budget < 60 )) && budget=60

[[ -x "$BINDIR/${BINARY#./}" ]] || { echo "Binary $BINDIR/${BINARY#./} not found or not executable" >&2; exit 1; }
cd "$BINDIR" || { echo "Cannot cd to $BINDIR" >&2; exit 1; }

# ---------------------------------------------------------------------
# What to cube. --r always names the ROOT cubing (r=ROOT_R). A split run adds one "--split cube:SPLIT_R" per level of the path, outermost first;
# the last one is this run's own cubing. Every parent's cubes file must already exist (it was written when the parent started), which holds
# because a cube is only ever marked by a run that has its cubes file.
# ---------------------------------------------------------------------
cube_args=(--r "$ROOT_R")
extra=()
leaf_cube=""
parent_dir="$TEMPLATE_DIR"
if (( is_split )); then
    IFS=/ read -ra levels <<< "$path_arg"
    walk="$TEMPLATE_DIR"
    for idx in "${!levels[@]}"; do
        c="${levels[$idx]}"
        parent_dir="$walk"
        walk="$walk/splits/s$c"
        cube_args+=(--split "$c:$SPLIT_R")
    done
    leaf_cube="${levels[$(( ${#levels[@]} - 1 ))]}"
    # The cube's hash from the parent's log guards against a parent cubes file that was regenerated since the cube was marked.
    if h=$(split_mark_hash "$parent_dir" "$leaf_cube"); then extra+=(--expect-cube-hash "$h"); fi
    if [[ -n "$MAX_SPLIT_DEPTH" ]] && (( ${#levels[@]} > MAX_SPLIT_DEPTH )); then
        echo "ERROR: $WHAT: path depth ${#levels[@]} exceeds MAX_SPLIT_DEPTH=$MAX_SPLIT_DEPTH." >&2
        exit 1
    fi
fi

# ---------------------------------------------------------------------
# Resume point. The binary reuses this folder's cubes file when it is populated (never regenerates it), so cube numbers of earlier jobs stay valid.
# ---------------------------------------------------------------------
start_cube=0
prev_log=$(latest_incomplete_log "$NODE_DIR")
if [[ -n "$prev_log" ]]; then
    start_cube=$(next_cube_to_run "$NODE_DIR" 0)
    echo "=== $WHAT: resuming from $prev_log: reusing cubes, starting at cube $start_cube ==="
    # Insist on the very cubes file the earlier jobs of this folder logged (same partition, same cube numbers).
    if h=$(node_cubes_hash "$NODE_DIR"); then extra+=(--expect-cubes-hash "$h"); fi
    fc=$(cubes_file_count "$NODE_DIR" "$i")
    if (( fc > 0 && start_cube >= fc )); then
        echo "WARNING: $WHAT: resume point $start_cube is at or past the $fc cubes in the file (every cube was handled but no run printed its summary); the binary will just finish." >&2
    fi
else
    echo "=== $WHAT: no incomplete log -- fresh start (cubes file is reused if one exists, else made with march_cu at r=$([[ $is_split == 1 ]] && echo "$SPLIT_R" || echo "$ROOT_R")) ==="
fi

# ---------------------------------------------------------------------
# Run. Runner header/footer go into the same log file the binary's stdout+stderr are appended to.
# ---------------------------------------------------------------------
echo "=== runner: template=$i jobid=$jobid split_path=$path_arg cube_start=$start_cube host=$(hostname) date=$(date +%Y-%m-%dT%H:%M:%S) ===" > "$logfile"

[[ -n "$BIN_FILE" ]] && extra+=(--bin "$BIN_FILE")
[[ -n "$MARCH_CU" ]] && extra+=(--march-cu "$MARCH_CU")
[[ -n "$CUBE_TIMEOUT" ]] && extra+=(--cube-timeout "$CUBE_TIMEOUT")
[[ -n "$MAX_SPLIT_DEPTH" ]] && extra+=(--max-split-depth "$MAX_SPLIT_DEPTH")
# Do not start a cube that cannot use its full timeout before SIGTERM arrives (see MARGIN above).
extra+=(--deadline $(( $(date +%s) + budget )))

# SCRATCH is overridden for the binary only: it builds its output dir as $SCRATCH/template_NNNN (plus /splits/s<c>... for a split), so this puts everything in $OUTPUTDIR.
SCRATCH="$OUTPUTDIR" timeout --kill-after="${KILL_GRACE}s" "${budget}s" \
    "$BINARY" "$i" \
        "${cube_args[@]}" --cube-start "$start_cube" --job-id "$jobid" \
        ${extra[@]+"${extra[@]}"} >> "$logfile" 2>&1
rc=$?

echo "=== runner: exit code $rc ===" >> "$logfile"

n_marked=$(log_split_cubes "$logfile" | wc -l)
if log_is_complete "$logfile"; then
    echo "$WHAT completed. Output in $NODE_DIR"
    (( n_marked > 0 )) && echo "      $n_marked cube(s) were marked to be split; they are submitted as separate jobs by submit_batch_dynamic.sh."
elif grep -qF "$DEADLINE_MARKER" "$logfile"; then
    echo "$WHAT: stopped at the job deadline (no further cube could finish in time); the next job continues. Output in $NODE_DIR"
else
    echo "$WHAT DID NOT complete (rc=$rc) -- will be retried next time submit_batch_dynamic.sh is run." >&2
    case "$rc" in
        124|143) echo "      (stopped by the time budget; the cube in flight is solved again by the next job)" >&2 ;;
        137)     echo "      (SIGKILL: the binary did not exit within KILL_GRACE=${KILL_GRACE}s of SIGTERM; solutions records are written whole, so the files are intact)" >&2 ;;
        3)       echo "      (the cubes file does not match the hash logged by earlier jobs of this folder: do not delete anything, find out why the file changed)" >&2 ;;
    esac
fi

# Move Slurm's own .out into the folder of the run now that this script is finishing.
slurm_out="$OUTPUTDIR/slurm_${SLURM_ARRAY_JOB_ID:-}_${SLURM_ARRAY_TASK_ID:-}.out"
if [[ -f "$slurm_out" ]]; then
    mv "$slurm_out" "$NODE_DIR/slurm_${jobid}.out"
fi

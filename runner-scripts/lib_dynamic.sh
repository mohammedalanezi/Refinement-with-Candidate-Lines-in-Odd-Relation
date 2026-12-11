#!/bin/bash
# lib_dynamic.sh: shared helpers for the template_dynamic SLURM workflow. Sourced by submit_batch_dynamic.sh, run_array_task_dynamic.sh and summarize_dynamic.sh.
# Not meant to be run directly.
#
# Workflow these helpers describe (no tuning, no sections):
#   * a template is run on ONE core with the root cubing r=ROOT_R; the job is resumed (same cubes file, next unfinished cube) until a run finishes all cubes;
#   * a cube that exceeds the binary's cube timeout is "marked to be split" ([split-mark] line); each marked cube is later run as a split on its own core
#     (r=SPLIT_R, folder <template>/splits/s<cube>), and a split can itself mark cubes, down to the binary's --max-split-depth.

LOG_GLOB="dynamic_*.log"

# These must equal CUBE_ROOT_R / CUBE_SPLIT_R in template_dynamic.cpp (they are passed to the binary explicitly, so the values here are the ones that count)
ROOT_R="${ROOT_R:-100}"
SPLIT_R="${SPLIT_R:-40}"

# Strings printed by template_dynamic.cpp
SUMMARY_MARKER="===== A/refinement enumeration ====="
INTERRUPT_MARKER="RUN INTERRUPTED"
STOPREQ_MARKER="[cubing] Stop requested"
DEADLINE_MARKER="[cubing] Deadline:"        # the run stopped before the end of its cubes because the next one could not finish before the job's deadline
CUBES_DONE_MARKER="[cubing] Cube-solving wall time:"

# log_header_field <logfile> <field>   e.g. log_header_field f cube_start  -> "5000"
log_header_field() {
    grep -m1 '^=== runner:' "$1" 2>/dev/null | grep -oP "(^|\s)$2=\K[^\s]+" | head -1
}

# log_is_complete <logfile>
# True iff the binary reached its end-of-run summary, was not interrupted, and actually finished the cube loop.
# "No cubes generated" (march_cu failure / UNSAT during cubing) prints the summary but never "Cube-solving wall time", so it is NOT complete.
log_is_complete() {
    local f="$1"
    grep -qF "$SUMMARY_MARKER" "$f" 2>/dev/null || return 1
    grep -qF "$INTERRUPT_MARKER" "$f" 2>/dev/null && return 1
    grep -qF "$STOPREQ_MARKER" "$f" 2>/dev/null && return 1
    grep -qF "$DEADLINE_MARKER" "$f" 2>/dev/null && return 1
    grep -qF "$CUBES_DONE_MARKER" "$f" 2>/dev/null || return 1
    return 0
}

# dir_template_id <dir> -> template number of a template folder or of any split folder below it (template_0012/splits/s2/... -> 12)
dir_template_id() {
    local d="${1%%/splits/*}"; d="${d%/}"
    local tid="${d##*/template_}"
    [[ "$tid" =~ ^[0-9]+$ ]] || tid=0
    echo $((10#$tid))
}

# dir_split_cube <dir> -> the cube a split folder splits (".../splits/s5" -> 5), empty for a template's own folder
dir_split_cube() {
    [[ "${1%/}" =~ /splits/s([0-9]+)$ ]] && echo "${BASH_REMATCH[1]}"
}

# dir_r <dir> -> the r the cubing of that folder uses: ROOT_R for a template folder, SPLIT_R for a split folder
dir_r() {
    [[ -n "$(dir_split_cube "$1")" ]] && echo "$SPLIT_R" || echo "$ROOT_R"
}

# cubes_file_count <dir> <template_id> [r]  -> number of cubes in the cubes file of that folder (0 if missing)
# Template folder: t<id>-r<R>-m<m>.cubes.  Split folder (.../splits/s<c>): t<id>-r<R>-m<m>[-s<c>-r<r>]...-s<c>-r<r>.cubes, i.e. it ends in the folder's own -s<c>-r<r>.
# (-l<n> / -v<blocks> are appended only for non-default options.) r defaults to dir_r. Temporary files (.tmp.<pid>) never match.
cubes_file_count() {
    local dir="$1" id="$2" r="${3:-}" f best="" c re
    [[ -n "$r" ]] || r=$(dir_r "$dir")
    c=$(dir_split_cube "$dir")
    if [[ -n "$c" ]]; then
        re="^t${id}-r[0-9]+-m[0-9]+(-s[0-9]+-r[0-9]+)*-s${c}-r${r}(-l[0-9]+)?(-v[A-C]+)?\.cubes$"
    else
        re="^t${id}-r${r}-m[0-9]+(-l[0-9]+)?(-v[A-C]+)?\.cubes$"
    fi
    shopt -s nullglob
    for f in "$dir"/t"$id"-r*-m[0-9]*.cubes; do
        [[ "${f##*/}" =~ $re ]] || continue
        if [[ -z "$best" || "$f" -nt "$best" ]]; then best="$f"; fi
    done
    shopt -u nullglob
    [[ -n "$best" ]] || { echo 0; return; }
    grep -c '^a ' "$best"
}

# logs_newest_first <dir> -> the folder's run logs (this folder only), newest first
logs_newest_first() {
    find "$1" -maxdepth 1 -type f -name "$LOG_GLOB" -printf '%T@ %p\n' 2>/dev/null | sort -rn | cut -d' ' -f2-
}

# node_cubes_hash <dir> -> hash (as logged by the binary's "[cubes] file=... hash=H r=R" line) of the folder's cubes file, from the newest log that has one
node_cubes_hash() {
    local dir="$1" r f h
    r=$(dir_r "$dir")
    while read -r f; do
        h=$(grep -F '[cubes] file=' "$f" 2>/dev/null | grep -E " r=${r}\$" | tail -1 | grep -oP ' hash=\K[0-9a-f]+')
        [[ -n "$h" ]] && { echo "$h"; return 0; }
    done < <(logs_newest_first "$dir")
    return 1
}

# split_mark_hash <parent_dir> <cube> -> cube_hash logged by the "[split-mark]" line of that cube (newest log first)
split_mark_hash() {
    local dir="$1" c="$2" f h
    while read -r f; do
        h=$(grep -E "^\[split-mark\] cube=${c} " "$f" 2>/dev/null | tail -1 | grep -oP ' cube_hash=\K[0-9a-f]+')
        [[ -n "$h" ]] && { echo "$h"; return 0; }
    done < <(logs_newest_first "$dir")
    return 1
}

# latest_incomplete_log <dir>  -> newest not-completed log of that folder
latest_incomplete_log() {
    local dir="$1" f
    while read -r f; do
        [[ -n "$f" ]] || continue
        log_is_complete "$f" && continue
        echo "$f"; return 0
    done < <(ls -1t "$dir"/$LOG_GLOB 2>/dev/null)
    return 1
}

# log_split_cubes <logfile> -> indices of the cubes this run marked to be split ("[split-mark] cube=N ..."), ascending, one per line
log_split_cubes() {
    grep -oP '^\[split-mark\] cube=\K[0-9]+' "$1" 2>/dev/null | sort -un
}

# next_cube_to_run <dir> <default_start>
# Highest "first cube still to do" over all incomplete logs of the folder (the cubes file never changes, so every log's cube numbers are valid).
# The binary prints "[cubing] Cube N (" only after cube N is FINISHED and all its records are on disk (each record is written with one write()),
# and "[split-mark] cube=N" when it gave up on cube N (to be split, not retried). A cube cut short by SIGTERM prints neither ("[cubing] Interrupted in cube N"),
# so the first cube after the last handled one is always the right place to resume, whether the run ended gracefully or was killed.
next_cube_to_run() {
    local dir="$1" next="${2:-0}" f last_done last_mark last hdr cand
    shopt -s nullglob
    for f in "$dir"/$LOG_GLOB; do
        log_is_complete "$f" && continue
        hdr=$(log_header_field "$f" cube_start); hdr="${hdr:-$next}"
        last_done=$(grep -oP '^\[cubing\] Cube \K[0-9]+(?= \()' "$f" | sort -n | tail -1)
        last_mark=$(log_split_cubes "$f" | tail -1)
        last="$last_done"
        if [[ -n "$last_mark" ]]; then
            if [[ -z "$last" ]] || (( last_mark > last )); then last="$last_mark"; fi
        fi
        if [[ -z "$last" ]]; then cand=$hdr; else cand=$(( last + 1 )); fi
        (( cand > next )) && next=$cand
    done
    shopt -u nullglob
    echo "$next"
}

# is_run_completed <dir>: some log of the folder finished the whole cube loop (see log_is_complete)
is_run_completed() {
    local dir="$1" f
    shopt -s nullglob
    for f in "$dir"/$LOG_GLOB; do
        log_is_complete "$f" || continue
        shopt -u nullglob; return 0
    done
    shopt -u nullglob
    return 1
}

# node_unresolved_splits <dir> -> cubes of that folder that were marked to be split and are not yet solved by a finished split run, one per line.
# A marked cube that some log of the folder also finished normally (e.g. a rerun with a longer timeout) is not pending. The split run of cube c lives in
# <dir>/splits/s<c> and is itself a node of the same kind (recursive).
node_unresolved_splits() {
    local dir="$1" f c
    local -A marked=() solved=()
    shopt -s nullglob
    for f in "$dir"/$LOG_GLOB; do
        while read -r c; do [[ -n "$c" ]] && marked[$c]=1; done < <(log_split_cubes "$f")
        while read -r c; do [[ -n "$c" ]] && solved[$c]=1; done < <(grep -oP '^\[cubing\] Cube \K[0-9]+(?= \()' "$f")
    done
    shopt -u nullglob
    for c in "${!marked[@]}"; do
        [[ -v solved[$c] ]] && continue
        is_node_resolved "$dir/splits/s$c" && continue
        echo "$c"
    done | sort -n
}

# is_node_resolved <dir>: the folder has a finished run AND every cube it marked as split has a resolved split run.
# is_run_completed alone only says "no more stage-1 work": the scheduler uses that to decide what to submit, this to decide what is DONE.
is_node_resolved() {
    local dir="$1"
    is_run_completed "$dir" || return 1
    [[ -z "$(node_unresolved_splits "$dir")" ]]
}

# list_pending_split_nodes <template_dir> -> one split path per line (e.g. "2", "2/5") for every split run that still has to be started or continued:
# a cube marked to be split whose split run has not finished, and, recursively, the unresolved marks of those split runs (which can run while their parent
# split run is still going on). Not recursing further than the binary's --max-split-depth is automatic: a run at that depth has no timeout and so marks nothing.
list_pending_split_nodes() {
    _pending_split_nodes "$1" ""
}
_pending_split_nodes() {
    local dir="$1" prefix="$2" c child p
    while read -r c; do
        [[ -n "$c" ]] || continue
        child="$dir/splits/s$c"; p="${prefix:+$prefix/}$c"
        is_run_completed "$child" || echo "$p"
        _pending_split_nodes "$child" "$p"
    done < <(node_unresolved_splits "$dir")
}

# split_node_dir <template_dir> <path>  ("2/5" -> <template_dir>/splits/s2/splits/s5; "-" or empty -> the template folder itself)
split_node_dir() {
    local d="$1" p="${2:--}" c
    [[ "$p" == "-" ]] && { echo "$d"; return; }
    for c in ${p//\// }; do d="$d/splits/s$c"; done
    echo "$d"
}

# lookup_hours <i> <ranges_conf>  -> HOURS (last matching row wins)
lookup_hours() {
    local i="$1" conf="$2" hours=3 start end hh
    while read -r start end hh _; do
        [[ -z "$start" || "$start" == \#* ]] && continue
        if (( i >= start && i <= end )); then hours="$hh"; fi
    done < "$conf"
    echo "$hours"
}

# build_completed_set <outputdir> <assoc_array_name>  -> completed[i]=1 for every fully finished template (its run and all its split runs, recursively)
build_completed_set() {
    local outputdir="$1"
    local -n _out="$2"
    local dir idx

    shopt -s nullglob
    for dir in "$outputdir"/template_*/; do
        idx="${dir%/}"; idx="${idx##*/template_}"
        idx="${idx##0}"; idx="${idx:-0}"
        [[ "$idx" =~ ^[0-9]+$ ]] || continue
        is_node_resolved "${dir%/}" && _out[$idx]=1
    done
    shopt -u nullglob
}

parse_hms_to_seconds() {
    local t="$1" d=0 h=0 m=0 s=0
    if [[ "$t" == *-* ]]; then d="${t%%-*}"; t="${t#*-}"; fi
    IFS=: read -r h m s <<< "$t"
    echo $(( ((d*24 + ${h:-0})*60 + ${m:-0})*60 + ${s:-0} ))
}

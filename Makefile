CXX = g++

# Include directories
INCLUDES = -I../cadical-exhaust-master/src -I../library/nauty2_9_3 -I.

# Greatest common flags
CXXFLAGS_BASE = -std=c++20 -pipe $(INCLUDES)

# Link CaDiCaL
LDFLAGS_BASE = ../cadical-exhaust-master/build/libcadical.a
NAUTY_LIB = ../library/nauty2_9_3/nauty.a

# ===== Release build (for benchmarking) =====
CXXFLAGS_RELEASE = -O3 -march=native -DNDEBUG
LDFLAGS_RELEASE  = -flto

# Default target
all: auto nodynamic template

auto: automorphisms.cpp
	$(CXX) $(CXXFLAGS_BASE) $(CXXFLAGS_RELEASE) -o automorphisms automorphisms.cpp $(NAUTY_LIB) $(LDFLAGS_BASE) $(LDFLAGS_RELEASE)

nodynamic: no_dynamic_to_all_refinements.cpp no_dynamic_partial_solution_refinement.cpp
	$(CXX) $(CXXFLAGS_BASE) $(CXXFLAGS_RELEASE) -o template_no_dynamic no_dynamic_to_all_refinements.cpp $(NAUTY_LIB) $(LDFLAGS_BASE) $(LDFLAGS_RELEASE)

dynamic: template_dynamic.cpp partial_solution_refinement.cpp
	$(CXX) $(CXXFLAGS_BASE) $(CXXFLAGS_RELEASE) -o template_dynamic template_dynamic.cpp $(NAUTY_LIB) $(LDFLAGS_BASE) $(LDFLAGS_RELEASE)

template: 44222_templates.cpp
	$(CXX) $(CXXFLAGS_BASE) $(CXXFLAGS_RELEASE) -o 44222_templates 44222_templates.cpp $(NAUTY_LIB) $(LDFLAGS_BASE) $(LDFLAGS_RELEASE)

clean:
	rm -f automorphisms template_no_dynamic 44222_templates
	find . -name "*.gcda" -delete
	find . -name "*.gcno" -delete

.PHONY: all clean
# Reproducing the results

Use Python 3.12 with assertions enabled. The Lean driver needs Lean 4.31.0
and its bundled libraries. The scripts below are run from the repository root.

~~~sh
python formalization/check.py --core
python formalization/check.py --move
python formalization/check.py
~~~

The first command checks only [the ordinary four-path proof](PROOF.md).
The second checks the [partial labelled move](MOVE.md) independently in
seven modules with 26 axiom reports. The last includes all 112 modules
and 246 axiom reports. This includes
the general-path results, the separate finite examples and the core proof.

## Independent finite checks

Run from the repository root with Python 3.12 and assertions enabled.

~~~sh
python checks/union_pairs.py
python checks/profile_counts.py
python checks/check_central.py
python checks/check_routing.py
python checks/critical.py
python checks/threshold.py
python checks/phase.py
python checks/many_paths.py
python checks/runs.py
python checks/patterns.py
~~~

The first two scripts compare labelled enumeration and occupancy counts,
including all 35 sorted profiles with entries from zero through three.
The third reconstructs 19,390 rows and checks the central bounds.
The fourth tests 11,152 rows across 33 ordered profiles, comparing
each phase separately. The fifth checks the corank-two formula against
independent counts and tests both threshold transitions. The sixth checks the threshold
algorithm on selected lengths up to $10^{40}$. The remaining scripts check the ray search, general support counts, the two powers via a coefficient recurrence and the five-path examples. The samples overlap. No finite test is used to
deduce an unbounded inequality.

## Build the manuscripts

Run each TeX command twice in the paper directory to resolve cross-references.
The seven-page draft uses TikZ for its labelled union diagram.

~~~sh
cd paper
pdflatex -no-shell-escape -halt-on-error FourPaths.tex
pdflatex -no-shell-escape -halt-on-error DirectEdge.tex
pdflatex -no-shell-escape -halt-on-error Central.tex
~~~

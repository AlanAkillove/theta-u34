# Four paths and one exceptional index

[Read the six-page PDF](paper/Central.pdf) · [LaTeX source](paper/Central.tex) · [Lean proof status](formalization/Layers.lean) · [Theta matroids series](https://github.com/AlanAkillove/theta-matroids)

**Research draft 1.0 · 25 December 2026 · Partial Lean 4 formalization**

For a graph made of four internally disjoint paths between two vertices,
let $h_k$ count flats of corank $k$ in its graphic matroid. The draft
gives a proof of $h_k^2 \ge h_{k-1}h_{k+1}$ for every positive $k$ except
possibly two. The sign at two depends on the path lengths.

## The paired model

In the dual matroid, $h_k$ counts cyclic sets of nullity $k$.
For a fixed labelled union with class sizes $t$, let $U_t(y,z)$ record
the two nullities of an ordered pair of cyclic sets with that union.
Writing $H_m(u)=\sum_k h_k u^k$, grouping by union gives

$$
H_m(y)H_m(z)=\sum_{t\le m}\left(\prod_i\binom{m_i}{t_i}\right)U_t(y,z).
$$

The paper compares the coefficients at $(k,k)$ and $(k-1,k+1)$.
Only permutations of $(1,3,3,3)$ give a negative local difference,
and only at $k=2$. The two counts there are 0 and 27. Other unions
still contribute to the global difference.

## What Lean checks

Run the following with Python 3.12 and Lean 4.31.0. The checker builds
all modules from source in a temporary directory using Lean's bundled
libraries. Set the environment variable LEAN to select a specific executable.

~~~sh
cd formalization
python check.py
~~~

| Result | Entry point |
|---|---|
| Cyclicity and labelled ordered pairs | [BlockSum.lean](formalization/BlockSum.lean) |
| Unconditional weighted gap identity | [Paired.convolution_gap](formalization/Generating.lean) |
| Split by the number of boundary sets | [Paired.split_local](formalization/Phases.lean) |
| Central loss and restored multiplicity | [Central.central_recovery](formalization/ChainCoefficients.lean) |
| Ordinary pair recovery and correction matching | [BoundaryChains.lean](formalization/BoundaryChains.lean) |
| Signed mixed bound for four valid positions | [Central.mixed_signed](formalization/Slots.lean) |
| Conditional assembly of the global inequality | [Paired.gap_of_layers](formalization/Layers.lean) |

**Two proof obligations remain.** The parameter `small` covers unions
with an empty class or singleton. The parameter `rows` requires a
decomposition for larger unions. It must reproduce all three signed
phase counts separately and justify the allocation bounds for every
layer. The graph-to-matroid interpretation is given in the paper.
Passing CI does not certify the full theorem.

## Independent finite checks

Run from the repository root with Python 3.12 and assertions enabled.

~~~sh
python checks/union_pairs.py
python checks/profile_counts.py
python checks/check_central.py
python checks/check_routing.py
~~~

The first two scripts compare labelled enumeration and occupancy counts,
including all 35 sorted profiles with entries from zero through three.
The third reconstructs 19,390 rows and checks the central bounds.
The fourth tests 11,152 rows across 33 ordered profiles, comparing
each phase separately. The samples overlap. No finite test is used to
deduce an unbounded inequality.

## Build the paper

~~~sh
cd paper
pdflatex -no-shell-escape -halt-on-error Central.tex
pdflatex -no-shell-escape -halt-on-error Central.tex
~~~

The draft has not been peer reviewed. AI tools assisted with the proof,
writing, formalization and checks.

# Reading the four-path proof

[Seven-page paper](paper/FourPaths.pdf) 路 [Direct edge](paper/DirectEdge.pdf) 路 [Further results](EXTENSIONS.md)

Start with the obstruction on page 1. Section 2 explains why complete
symmetric chains have a nonnegative central difference. Section 4 finishes
the direct-edge case. Section 5 handles the remaining unions by charging
losses to complete pairs of the same degree. Section 6 evaluates the sign.

[A reversible matching on labelled pairs](MOVE.md) proves the short-class
case independently. The matching is complete for unions with an empty
class or singleton outside the stated exception. When all four sizes
are at least two, the direct construction remains partial. Section 5 of
the paper supplies the full comparison in this case.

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

[Paired.Band.four_paths](formalization/Theorem.lean) proves both conclusions
of Theorem 1 for every quadruple of natural numbers and every positive
index $j$. The local difference is $-27$ precisely in the exceptional
case above and is otherwise nonnegative. For the full sequence it gives

$$
h_{j-1}h_{j+1} \le h_j^2 \qquad (j\ne 2).
$$

The definition of [hNat](formalization/Product.lean) counts occupancies
with binomial weights. [Cyclicity](formalization/Cyclic.lean) means that
deleting one label preserves the rank, the minimum of three and the
number of occupied classes. The proof also covers empty classes.
[Theta.graphic_log_concave](formalization/Graphic.lean) proves the same
inequality for the actual numbers of flats of corank $j$ in the graphic
matroid, for all four positive path lengths. The formalization uses a
direct encoding of the binary incidence matrix for this graph family.
It includes parallel edges when several paths have length one.

Each bit is a labelled edge. An even subgraph uses either all or none
of a path, since the bits at each internal vertex must agree. At the two
terminals the parity conditions coincide. A forest therefore contains at
most one complete path. Breaking each additional complete path costs
exactly one edge. This gives the maximum forest size and hence graphic
rank. In the complement, a path with at least one missing edge contributes
one occupied class. The dual rank is the number of occupied classes
capped at three.

Adding a missing edge raises graphic rank precisely when deleting it
from the complement preserves dual rank. Thus a flat corresponds to a
cyclic complement, and corank equals nullity. The formal count uses
distinct labelled masks and proves their binomial multiplicities by
induction on path length.
The global sign at two can vary with the lengths.

## Checking only the four-path argument

Use Python 3.12 and the [pinned Lean toolchain](formalization/lean-toolchain).
Set the environment variable LEAN to select a specific executable. From the
repository root run

~~~sh
python formalization/check.py --core
~~~

This follows the imports of the ordinary four-path statements, including
their direct-edge and diagonal specializations. The build starts in an empty
directory. It checks 64 modules and 144 axiom reports. The only permitted
dependencies in these reports are propext, Classical.choice and Quot.sound.
A separate full build covers the longer manuscript and example certificates.

The symbolic argument splits according to which classes are missing or
singletons. The four labelled positions, endpoint orientations and rational
shares must be accounted for. Fixed arithmetic side conditions in Lean
can use decide. No grid of lengths or table of union profiles proves the
classification. No native decision or kernel-evaluated example supplies a
case of the theorem. In particular, the two explicit run examples in
RunExample.lean are outside this import closure.

## From the paper to Lean

| Result | Entry point |
|---|---|
| Even subgraphs and complete paths | [forest_iff](formalization/Incidence.lean) |
| Maximum independent column count | [incidence_rank](formalization/BinaryCycle.lean) |
| Complement rank and flat criterion | [dual_formula and flat_corank](formalization/Duality.lean) |
| All labelled edge sets without repetitions | [mem_masks and masks_nd](formalization/EdgeSets.lean) |
| Graphic flat counts and log-concavity | [graphic_identity and graphic_log_concave](formalization/Graphic.lean) |
| Cyclicity and labelled ordered pairs | [BlockSum.lean](formalization/BlockSum.lean) |
| Unconditional weighted gap identity | [Paired.convolution_gap](formalization/Generating.lean) |
| Split by the number of boundary sets | [Paired.split_local](formalization/Phases.lean) |
| Central loss and restored multiplicity | [Central.central_recovery](formalization/ChainCoefficients.lean) |
| Ordinary pair recovery and correction matching | [BoundaryChains.lean](formalization/BoundaryChains.lean) |
| Empty class and singleton cases | [Paired.small](formalization/Layers.lean) |
| Reconstruction of all three signed phase sums | [Paired.Band.recover_rows](formalization/RowGrid.lean) |
| Interior contribution on each row | [Paired.Band.row_pos](formalization/RowInterior.lean) |
| Mixed contribution on each row | [Paired.Band.mixed_row](formalization/MixedBound.lean) |
| First index and upper tail for arbitrary sizes | [Paired.Band.first_gap and tail_gap](formalization/Active.lean) |
| Six unordered pairs from the boundary assignments | [expand_dual](formalization/Relabel.lean) |
| Local recovery for opposite endpoints | [ordinary_refund](formalization/Ordinary.lean) |
| Local recovery for the same-direction correction | [corner_refund](formalization/Correction.lean) |
| Repeated inner chains and the size-four case | [purse_bound](formalization/Reserve.lean), [special_share](formalization/Share.lean) |
| Six pairs in arbitrary order | [all_ledger](formalization/Permutation.lean) |
| Boundary bound and global inequality | [boundary_paid and log_concave](formalization/Closure.lean) |
| Local exception and combined theorem | [four_paths](formalization/Theorem.lean) |

**A path for a loss (page 5).** After the two passive chains shorten
by $2u,2v$, the loss equation fixes their remaining total length.
[ordinary_recovery](formalization/BoundaryChains.lean) chooses the first
join index zero and the second index $j=\max(0,u+v-1)$.
The inequalities $j\le u$ and $j\le v$ put this path inside the admissible
interval. Lean proves membership in the list of paths directly.
[ordinary_refund](formalization/Ordinary.lean) uses the resulting central
coefficient bound. The construction is on chain terms. It does not
give an injection between arbitrary pairs of labelled cyclic sets.

**Adding the six bounds (page 6).** In [positive_six](formalization/Six.lean)
each triangular face uses at most one sixth of the row. Each edge occurs
twice. In the presence of a size-two class in row zero, only its incident
edges can lose. The [size-four estimate](formalization/Share.lean) keeps
the outer and inner copies together. In zero_six, a spoke exceeding one
sixth forces both other spokes below one eighth or equal to it.
The same-direction correction in [Correction.lean](formalization/Correction.lean)
uses a single copy of the second inner chain for the weaker one-forty-eighth
bound sufficient in Lean. The [chain note](formalization/CHAINS.md)
explains the singleton case.

The entry point uses $j$ directly. Intermediate lemmas often use $k=j-1$.

## One direct edge

[Two-page proof](paper/DirectEdge.pdf) 路 [TeX source](paper/DirectEdge.tex)

For $\Theta(a,b,c,1)$ the last union class has at most one label.
[DirectEdge.lean](formalization/DirectEdge.lean) therefore uses
`short_class_gap` directly for $j\ne2$. At two it extracts just the
first three coefficients. On the diagonal, `unique_failure` proves
failure exactly when $j=2$ and $n\ge26$, without native decision certificates.

[Obstruction.lean](formalization/Obstruction.lean) gives a second expression
for the same gap, with $R$ a nonnegative sum over labelled unions.

$$
\Delta_2(a,b,c)=R(a,b,c)-27\binom a3\binom b3\binom c3.
$$

In particular, if $\min(a,b,c)\le2$ there is no failure at any index.

## The sign at two

The three counts on page 7 give the shortest test. For a symmetric
polynomial version, [Critical.failure_iff](formalization/SymmetricGap.lean)
proves the equivalence for the graphic counts. The explicit polynomials
are given on page 7 of the [longer manuscript](paper/Central.pdf).

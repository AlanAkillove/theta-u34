# Flat counts of generalized theta graphs

[Read the 25-page PDF](paper/Central.pdf) · [LaTeX source](paper/Central.tex) · [Lean classification](formalization/Classification.lean) · [Theta matroids series](https://github.com/AlanAkillove/theta-matroids)

**Research draft 2.1 · 29 December 2026 · Exact classification of exceptional coranks in Lean 4**

For $s$ internally disjoint paths between two vertices,
let $h_k$ count flats of corank $k$ in its graphic matroid. The draft
proves for $s=4$ that $h_k^2 \ge h_{k-1}h_{k+1}$ for every positive $k$ except
possibly two. Theorems 3 and 4 on pages 7–8 decide the sign at two and give the threshold for a path of length two. Theorem 5 on pages 8–10 treats every positive fourth length in the family $(n,n,n,d)$.

**Jianqiu Zheng**

School of Mathematics and Big Data, Chongqing University of Education, Chongqing, China

## Exact classification for any number of paths

**Theorem 13 (pages 19–21).** Fix $s\ge2$ and an integer $M\ge2s-2$.
Call a positive corank $j$ exceptional if $h_{j-1}h_{j+1}>M h_j^2$.
As the positive path lengths vary, the possible sets of exceptional
coranks are exactly the empty set, any singleton in $[2,s-2]$ and
any consecutive pair in that interval.

[Classification.lean](formalization/Classification.lean) proves both
directions for graphic flat counts. This includes excluding every
unintended exception in the constructions. Parallel direct edges are
allowed. The theorem concerns a fixed threshold and the graph may depend
on that threshold.

* At low coranks the counts are a sum of two products' coefficients.
  [TwoProducts.lean](formalization/TwoProducts.lean) proves their relative
  growth order. [FullSlope.lean](formalization/FullSlope.lean) counts ways
  to remove a label while keeping full support. Together these rule out
  separated exceptions in [UniformLinear.lean](formalization/UniformLinear.lean).
* At $j\ge s-1$ the weighted count in [LinearBound.lean](formalization/LinearBound.lean)
  gives $h_{j-1}h_{j+1}\le (2s-2)h_j^2$.
* [ExactPatterns.lean](formalization/ExactPatterns.lean) uses
  [MovingPaths.lean](formalization/MovingPaths.lean) and
  [PowerPaths.lean](formalization/PowerPaths.lean) for the constructions.
  For $r$ paths of lengths at least $m$ with total length at most
  $(2r-1)m$, plus any positive number of direct edges, only $r-1$ can
  be exceptional at level $M\ge2r$.

For five paths and level eight, the following examples realize all four sets.

| Path lengths | Exceptional coranks |
|---|---|
| $(1000,1000,1000,100,1)$ | None |
| $(1000,1001,1200,1,1)$ | 2 |
| $(1000,1000,1000,1000,1)$ | 3 |
| $(10^{10},10^{10},10^{10},10^7,1)$ | 2 and 3 |

The first row fails ordinary log-concavity at both 2 and 3.
Reproduce the table with exact integer arithmetic.

~~~sh
python checks/patterns.py
~~~

## Arbitrarily long runs of ordinary failures

For $r$ paths of length $2^r$ and one direct edge, **the number of
consecutive failures is unbounded** as $r$ grows. Theorem 14 (pages 22–24)
locates a maximal run above $s-2$ and proves that its length is
$2\log r/\log\tau+O(1)$ for a fixed $\tau>1$. The theorem also treats
a range of exponential growth rates. Theorem 15 proves that the worst ratio for $j\ge s-1$
grows **linearly** with $s$. Thus the least integer threshold above which
the entire classification holds at every level has order $\Theta(s)$.
Theorem 16 (page 25) reduces the threshold problem to high coranks.
Let $K_s$ be the supremum of $h_{j-1}h_{j+1}/h_j^2$ with $j\ge s-1$
and $h_j>0$ over all $s$-path graphs. For sufficiently large $s$ the
least integer threshold for the classification is $\lceil K_s\rceil$.
The low-corank separation bound alone needs only a level of order
$\sqrt{s}$. The optimal leading constant for the full threshold is open.

The direct edge splits cyclic complements into two families with different
local growth rates. [DirectPowers.lean](formalization/DirectPowers.lean)
proves their exact generating formula. [RunExample.lean](formalization/RunExample.lean)
proves the three strict inequalities at coranks 7, 8 and 9 for $r=8$.
Theorems 14–16 rely on paper arguments, as do the general growth exponent
formula and the fixed-ratio sign analysis. Theorem 13 is formalized in full.

| Long paths | Common length | Failures through corank $2r$ |
|---:|---:|---|
| 8 | $2^8$ | 7–9 |
| 20 | $2^{20}$ | 21–25 |
| 40 | $2^{40}$ | 45–50 |
| 64 | $2^{64}$ | 74–80 |

Reproduce a row with exact integer arithmetic, for example

~~~sh
python checks/runs.py 20
~~~

## The first failure for any fixed fourth length

For every positive integer $d$, let $T(d)$ be the **first** positive $n$
for which the flat counts of $\Theta(n,n,n,d)$ fail log-concavity.
[The threshold theorem](formalization/Threshold.lean) proves that the only
failure is at corank two and occurs precisely when $n\ge T(d)$.

Let $\rho=8.36802796608022\ldots$ be the positive root of
$3r^3-24r^2-9r-2=0$. For $d\ge 2$, Theorem 6 on page 11 gives

$$
T(d)-\lfloor\rho d\rfloor\in\{16,17\},
\qquad T(d+1)-T(d)\in\{8,9\}.
$$

The first three thresholds are 26, 33 and 41. Only $d=1$ has offset 18
and increment 7. Starting at any $d\ge2$, the number of nines in $m$
steps differs from $(\rho-8)m$ by less than two.
[Sharp.lean](formalization/Sharp.lean) and
[Frequencies.lean](formalization/Frequencies.lean) prove the integer bounds,
the phase test and the count estimate. The paper proves the limiting
frequencies of offsets 16 and 17, about 53.7825% and 46.2175%, respectively.
The latter density argument uses irrational rotation and the real crossing
expansion. These two analytic steps have not been formalized.

The proof writes $x=n-1$ and divides the gap by $x^8$ for $x>0$.
[The remainder](formalization/Scaled.lean) divided by $x^8$ decreases
weakly, while [the normalized cubic](formalization/Drift.lean) increases
strictly. [Lower](formalization/Lower.lean) and [upper](formalization/Upper.lean)
comparisons locate the crossing. Lean uses an [integer bracket](formalization/CubicFloor.lean)
for the algebraic slope. The estimate `slope_limit` quantifies convergence
without floating-point arithmetic.

[Bisection.lean](formalization/Bisection.lean) implements
`Paired.Band.Critical.computeThreshold`. The theorem `compute_correct` proves
that the algorithm returns $T(d)$ for every positive $d$, and
`executable_failure` connects its output directly to the graphic flat counts.
The Python script below uses the same integer bisection and at most two gap tests.

~~~sh
python checks/threshold.py 100
~~~

## Unequal growth rates

Theorem 7 on page 12 and [graphic_ray](formalization/Rays.lean) give
a unique first failing positive integer $x$ for the family
$\Theta(1+ix,1+jx,1+kx,d)$ whenever the positive integer speeds satisfy

$$
(ij+ik+jk)^2\le 4(i+j+k)ijk.
$$

This includes $(1,2,3)$. The condition is sufficient. [RayModel.lean](formalization/RayModel.lean) uses
Newton inequalities to isolate a nonnegative remainder, allowing a signed
coefficient at degree eight. The paper also derives the limiting slope
for these rays. That asymptotic calculation is not formalized.

~~~sh
python checks/threshold.py 100 --ray 1 2 3
~~~

### Without a speed restriction

Theorem 8 on page 13 proves a sharp upper bound of **three changes**
between success and failure along any such ray. Once failure returns
after a recovery, it persists. The [discrete proof](formalization/Moments.lean)
annihilates the three coefficients of unknown sign. [AllRays.lean](formalization/AllRays.lean)
applies the resulting inequality to the graphic gap without a balance hypothesis.

For speeds $(1,20,20)$ and $d=100$, the signs of the gap at
$x=1,5,50,400$ are $+,-,+,-$, respectively.
[Return.lean](formalization/Return.lean) verifies this counterexample to a
universal single threshold. [ExactReturn.lean](formalization/ExactReturn.lean)
uses six endpoint signs and the variation bound to prove that the entire
failure set consists of $2\le x\le17$ and $x\ge392$.
The command above limits bisection to the
sufficient condition in Theorem 7.

### A finite test for every ray

Theorem 9 on page 15 gives an exact test at any fourth length.
For $g(x)=144\Delta_2(x)/x^6$, the strictly rising integer steps form
one finite interval $[p,q)$ (use $p=q=1$ if empty).
Failure is permanent once it starts exactly when $g(p)\ge0$ or $g(q)<0$.
Otherwise it returns after a recovery. This gives three changes when
$g(1)\ge0$ and two if the first point already fails.
See [the chord argument](formalization/Chord.lean),
[the interval proof](formalization/Ascent.lean) and
[the classification](formalization/Phase.lean).

The [exact rational search](checks/phase.py) finds all failing intervals
by bisection. It is tested separately from the Lean proof of the criterion.

~~~sh
python checks/phase.py 1 20 20 100
~~~

[Heron.lean](formalization/Heron.lean) identifies the sufficient condition
of Theorem 7 with the triangle inequalities for the reciprocal square roots
of the speeds, using squared lengths. [Geometry.lean](formalization/Geometry.lean)
links the four-path homogeneous term to the same Heron expression and packages
the finite criterion as `classify`. Pages 14–15 also give paper arguments for
fixed-ratio dilation with five or more paths at corank two and the large-$d$
classification when the cubic has simple roots.

## Which lengths fail at two?

[Critical.failure_iff](formalization/SymmetricGap.lean) decides all four
positive lengths. Write $x,y,z,m$ for their elementary symmetric functions
in order, so $m=abcd$. There are explicit integer polynomials $A,B,C$
in $x,y,z$ with $A>0$ and

$$
576(h_2^2-h_1h_3)=Am^2-Bm+C.
$$

Failure occurs exactly when $(2Am-B)^2 < B^2-4AC$.
This is an interval for the product at fixed $x,y,z$. Changing one length
usually changes all four invariants. The test does not assume monotonicity
in a single path length.

[Critical.two_edge_failure](formalization/TwoEdge.lean) gives a sharp
threshold for $(n,n,n,2)$. All indices are log-concave through $n=32$.
From $n=33$ onwards, only corank two fails.

~~~sh
python checks/critical.py 32 32 32 2
python checks/critical.py 33 33 33 2
~~~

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

Run the following with Python 3.12 and Lean 4.31.0. The checker builds
all modules from source in a temporary directory using Lean's bundled
libraries. Set the environment variable LEAN to select a specific executable.
The checker compiles 110 modules and audits 236 dependency reports,
including the final theorem. It accepts only `propext`, `Classical.choice`
and `Quot.sound` in those reports.

~~~sh
cd formalization
python check.py
~~~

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

**How the six pairs fit.** A low endpoint contributes only on the
lowest degree of its class. If a class has size two, at most three
ordinary pairs can lose. When several size-four partners compete,
[special_share](formalization/Share.lean) sums the two inner copies and
the outer chain together, giving a one-sixth bound for each competing
pair. This is an alternative to the transfer in the paper. For the
same-direction correction a single copy of the second inner chain
suffices for the weaker one-forty-eighth bound used in Lean.
The [chain note](formalization/CHAINS.md) explains the singleton case.

The entry point uses $j$ directly. Intermediate lemmas often use $k=j-1$.

## One direct edge

[Two-page proof](paper/DirectEdge.pdf) · [TeX source](paper/DirectEdge.tex)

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

## Build the paper

~~~sh
cd paper
pdflatex -no-shell-escape -halt-on-error Central.tex
pdflatex -no-shell-escape -halt-on-error Central.tex
~~~

The draft has not been peer reviewed. OpenAI's GPT series of models
assisted with proof exploration, mathematical arguments, Lean formalization,
verification and manuscript preparation.

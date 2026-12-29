# Further results in the longer manuscript

[Four-path proof](paper/FourPaths.pdf) · [Full research draft 2.1](paper/Central.pdf) · [TeX](paper/Central.tex)

All theorem and page numbers below refer to the longer draft. The four-path
argument stands on its own. For ordinary log-concavity take the factor to
be one. A classification at larger factors answers a different question.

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

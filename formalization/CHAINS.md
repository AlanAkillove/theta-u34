# Why one short class suffices

The short-class case is proved in [Paired.short_class_gap](Layers.lean).
For the coefficient sequence defined in [Generating.lean](Generating.lean),
put $j=k+1$. If one class has at most one label, the theorem proves

$$
h_j^2-h_{j-1}h_{j+1}\ge 0 \qquad (j\ne 2).
$$

Every union with nonzero binomial weight inherits this size restriction.
It therefore suffices to prove the local statement for a union with an empty
class or a singleton. The arguments below work for arbitrary sizes of the
other classes.

## Testing a symmetric chain

In [Bands.lean](Bands.lean), a test assigns a signed integer to each pair
of exponents. The central test gives $+1$ at $(j,j)$ and $-1$ at
$(j-1,j+1)$ and vanishes elsewhere. The operation

$$
L_n f(x,y)=\sum_{i=0}^{n} f(x+i,y+n-i)
$$

sums a test along a translate of a chain. A test is good if every
$L_n f(x,x)$ is nonnegative. The central test has this property because
a chain through the negative point must also contain the positive point.
The identity proved by `join` peels off the outer chain in a product.

$$
L_{m+1} L_{n+1} f(x,y)= L_{m+n+2} f(x,y)
                         + L_m L_n f(x+1,y+1).
$$

In particular each chain operator preserves goodness.

## Adding labels

One label belongs to the first set, the second set or both. Thus the
operator for one label adds the three translates of a test by $(1,0)$,
$(0,1)$ and $(1,1)$. Iterating it counts labelled pairs. The predicate
`Ready` requires nonnegativity on chains starting at $(u,u)$ for
$u\ge 1$ and on the following paired chains at the edge.

$$
L_{n+1} f(0,0)+L_n f(1,1)\ge 0 .
$$

The one-label operator preserves these inequalities. Pairing the two
chains allows a missing endpoint in one to be supplied by the other.

When one class is empty, neither set can meet every class. Cyclicity
therefore excludes every occupancy equal to one. After excluding these
occupancies and subtracting the rank contribution in each occupied class,
the resulting test satisfies the paired inequalities. [Empty.lean](Empty.lean)
identifies the iterated operator with the actual local gap. Requiring both
sets to meet every class instead gives [Inside.lean](Inside.lean), with
an extra unit of nullity on both sides.

## A singleton and the exceptional index

A set containing the singleton label must meet all four classes if it is
cyclic. Hence two boundary sets cannot cover the union. For a mixed pair,
orient the interior set first. It has positive occupancy in every class
and the other side avoids occupancy one. Interchanging the two sides
accounts for the other orientation. [MixedOne.lean](MixedOne.lean) proves
this identity directly for the labelled counts.

The singleton itself acts as the identity in this orientation. Each
remaining class can introduce one shift in the second coordinate.
For zero, one or two shifts the two orientations together give a good
test. Three shifts leave the two exponents $(1,3)$ and $(3,1)$ before
any chain is applied. At the origin this contributes negatively only
for $j=2$. Any positive-length chain absorbs the defect, as proved by
`safe_of_pair` and `three_safe` in [Oriented.lean](Oriented.lean).
This explains precisely where the exclusion of index two enters this
argument. At index two, [twice_clean](AtTwo.lean) shows that any remaining
class of size other than three absorbs the defect. For three classes of
size three, [cut_three](AtTwo.lean) restricts each factor to its lowest
degree. Each contributes a multiplier of three and the residual test is
$-1$. [exceptional_value](Theorem.lean) also proves that the other two
phases vanish, giving the exact local difference $-27$.

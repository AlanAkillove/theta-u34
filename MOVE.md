# Matching labelled pairs in both directions

[Basic moves](formalization/LabelMove.lean) · [Complementary matching](formalization/Complement.lean) · [Seven-page proof](paper/FourPaths.pdf)

Fix a labelled union, order its four classes and order the labels in
each class. We seek a reversible map from cyclic pairs of nullities
$(k-1,k+1)$ to pairs of nullities $(k,k)$ on that same union.

**Complete when a class has size zero or one**, except at $k=2$ for
$(1,3,3,3)$ up to permutation. This gives a direct proof for the
one-edge family without fractional estimates. For unions with every
class of size at least two the map is partial. Section 5 of the paper
still proves the general inequality.

## Letters and brackets

Write L for a label only on the left, R for one only on the right,
and B for a common label. Vertical bars separate classes. A side is
full if it meets all four classes. A boundary side cannot have a
singleton. With left occupancies $x_i$, the left nullity is

$$
\sum_i (x_i-1)_+ + \mathbf 1_{\text{left full}}.
$$

Record the two fullness bits. In a nonempty class missing one side,
temporarily change the first letter to B. The encoded left occupancy
is now $1+(x_i-1)_+$. Decoding removes a boundary side from the first B
if it is the first letter and the only mark of that side in the class.

Within each class ignore B and cancel adjacent LR repeatedly. The free
letters read $R^r L^\ell$. A full side has minimum encoded occupancy
one. A boundary side has minimum two, lowered to one if the first letter
is B. Cap the free count on each side by the distance to its minimum,
keeping the marks nearest the junction of the two runs. An empty class
contributes nothing. Concatenate the resulting runs and cancel LR again.

A forward step flips the last free R. A backward step flips the first
free L. At a join with $s$ free L in the prefix and $t$ free R in the
suffix, the forward step uses the suffix if $s<t$. The inverse uses
it if $s\le t$. A flip in the suffix lowers $t$ by one, while a flip
in the prefix raises $s$ by one. Thus the inverse retraces the same
branch. The two distances to the local minima change in step with the
two counts. After decoding, a successful forward step looks like this.

~~~text
LL | RR | RR | RR       nullities (1,3)
BL | BR | BR | BR       encode
BL | BR | BR | BL       one flip
LL | RR | RR | LL       nullities (2,2)
~~~

## Why reversing the direction helps

Keep this forward rule when the two bits agree. For mixed pairs always
write the full side first while doing the bracket calculation.

* If the full side originally came second, use a **backward** step
  in these coordinates, then exchange the sides back. Such a step
  exists because the full side has one more unit of local excess and
  clipping cannot favour the boundary side. Keep the image if its
  boundary side remains a boundary side.
* If the full side came first, use the forward step whenever $r>0$.
  When $r=0$, the complementary move below gives an image with the
  **full side second**.

Why is there room? In full-first coordinates every backward image
has at least one free R. The complementary image has none. These
two ranges are disjoint, and the output itself identifies the rule.

## Recovering a cancelled pair

Suppose the full side came first and $r=0$. The right side has three
more units of local excess. Clipping can suppress at most one unit of
this difference in each class occupied on the right. Since that side
is boundary, it must meet exactly three classes and $\ell=0$ too.

**If any local marks survived**, take the last class with a nonempty
clipped run. Its run ends in R because a trailing L could never have
cancelled. Flip the last local R. Its earlier partner becomes free as
well. The new global counts are $(r,\ell)=(0,2)$. The last active
class stays active and all later runs stay empty. This identifies the
class for the inverse local step. Exchange the two sides to deliver
the image in the unused orientation.

~~~text
LL | LRRR | LRR | LRR       source (2,4)
LL | LRLR | LRR | LRR       local flip
RR | RLLR | RLL | RLL       delivered image (3,3)
~~~

**If every local run was empty**, each occupied right class must
attain the full one-unit loss. Its original occupancies are $(1,2)$.
Indeed the untrimmed right advantage forces a free R, so the right
side is at its minimum two. The class is a triple or the word RB.
The missing right class is a singleton. Replace the first RB by LL
and exchange sides. This time $(r,\ell)=(0,1)$ before exchange.
The first size-two class recovers the position. With no RB available
we have precisely the exceptional singleton and three triples at
$k=2$. The 27 choices have no balanced counterpart.

Thus a new obstruction can only occur when the step fills the last
missing class on a boundary side. A class of size one cannot support
a positive occupancy on that side while it is subject to the boundary
minimum. A class of size zero cannot be filled at all. This proves the
short-class assertion.

## What remains for long classes

In original coordinates a rejected nonexceptional source has a left
side meeting exactly three classes. Give it the first label in the
missing class, taking that label from the right. The new singleton
identifies the inverse. The left fullness bit adds one and the right
local excess drops by one. The right must still be cyclic, requiring
at least two labels initially in that class if full, three if boundary.

The only other test is whether the proposed image is already occupied.
Apply the inverse of the previous matching to the candidate, then
apply its forward rule once. Equality detects a collision. The check
never scans a list of sources or targets.

~~~text
LL | LL | LL | RRRRRR     becomes     LL | LL | LL | LRRRRR
~~~

For the following union of sizes $(2,2,6,6)$ the collision is real.

~~~text
LL | LL | RRRRRR | BLRLRL      unassigned source (5,7)
LL | LL | LRRRRR | BLRLRR      already assigned source (5,7)
LL | LL | LRRRRR | BLRLRL      common candidate (6,6)
~~~

A completion needs a different assignment for one of these sources.
The collision is a limitation of this move, not a failure of the
inequality.

## Lean verification

~~~sh
python formalization/check.py --move
~~~

The independent import closure has seven modules and 26 axiom reports.
It does not import the coefficient inequality. The input is a list of
four words in Paired.Part. Positions are the original labels. The source
hypothesis Fits uses the original cyclicity and nullity definitions.
Lean writes $j=k-1$.

| Entry point in Paired.Move | Statement |
|---|---|
| paired_spec | The complementary matching recovers the source or identifies the remaining support restriction. |
| short_injection | A complete injection for a union with an empty class or singleton outside the exception. |
| attempt_spec | Every image returned after the extra transfer has the prescribed nullities and a left inverse. |
| final_gap | Outside the exception, a rejected source has left support three, all four sizes at least two, and an unsafe or occupied candidate. |

Use **attempt** and **inverse** for the combined algorithm. The original
tryMove is only the first construction.

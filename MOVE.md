# Moving a label toward the centre

[Lean construction](formalization/LabelMove.lean) · [Full proof](PROOF.md)

**Partial injection.** Fix the four classes of a labelled union and order the
labels in each class once. The rule below sends a cyclic pair of nullities
$(k-1,k+1)$ to one of nullities $(k,k)$ or returns no image. Every assigned
image determines its source. The rule works on the entire source whenever
the union misses a class. On a full union the precise remaining problem
is described below. The seven-page proof still uses its boundary estimates.

## A move one can undo

Write L for an edge only on the left, R for one only on the right, and
B for an edge on both sides. Vertical bars separate the four classes.
For example, the following pair has nullities $(1,3)$.

~~~text
LL | RR | RR | RR
~~~

Transferring just one edge would leave forbidden singletons. Instead,
temporarily mark the first edge of each monochromatic class as common.

~~~text
BL | BR | BR | BR       encode
BL | BR | BR | BL       change the last free R to L
LL | RR | RR | LL       decode
~~~

The result has nullities $(2,2)$. To see why the inverse picks the same
edge, ignore B and cancel LR pairs, including those made adjacent by a
previous cancellation. The free letters before the flip are RR, and after
it they are RL. The last free R becomes the first free L.

## The general rule

Record two bits, one per side, saying whether that side meets all four
classes. Call such a side full. Other sides are boundary sides. Write
$x_i,y_i$ for the two original occupancies. Cyclicity permits a boundary
occupancy of zero or at least two. The left nullity is

$$
\sum_i (x_i-1)_+ + \mathbf 1_{\text{left full}},
$$

and likewise on the right. The code fixes these two bits during a move.

1. **Encode.** In each nonempty class missing a side change its first
   letter to B. The two encoded occupancies are now
   $1+(x_i-1)_+$ and $1+(y_i-1)_+$. To decode, if the first letter is B
   and it is the sole mark of a boundary side in that class, remove just
   that side from the first letter. This recovers a missing side uniquely.
2. **Pair within each class.** Ignore B and cancel LR. The free letters
   have the form $R^rL^\ell$. Each full side has minimum encoded occupancy
   one. A boundary side has minimum two unless the first letter is B,
   when its minimum is one. Cap each free count by the corresponding
   encoded occupancy minus its minimum. Keep the free letters nearest
   the junction of the R and L runs. An empty class contributes nothing.
3. **Pair across classes.** Concatenate the clipped runs and cancel LR
   again. Flip the last surviving R to L in the encoded word. Decode.
   Leave the source unassigned if no R survives or if a fullness bit changes.

At each join let $s$ count the free L on the left and $t$ the free R on
the right. The forward move descends to the right child exactly when
$s<t$. The inverse descends to that child exactly when $s\le t$.
Indeed a move in the right child decreases $t$ by one, while a move in
the left child increases $s$ by one. These tests therefore retrace
the same branch, including at equality. The inverse flips the first free L.
Clipping respects this argument because the lower bounds stay fixed and
the two distances to them change by one in opposite directions.

The result retains every label in its original class. Only one encoded
letter flips. Decoding may change the first label of the same class as
well. Each successful move raises the left nullity by one and lowers the
right by one. The inverse reads both bits from the target itself.

## Exactly where the proof still needs work

Let $p,q$ denote the original numbers of occupied classes. After all
cancellations let $r,\ell$ count free R and L. If $X,Y$ are the two sums
of local excesses, then

$$
r+X+\mathbf 1_{\{p=4,\ q<4\}}q\ \ge\ \ell+Y.
$$

Before clipping the difference of free counts equals the occupancy
difference. Clipping can lower the right advantage by at most one per
class, only when the right floor exceeds the left floor. This needs
a full left side, a boundary right side and a class occupied on the right.
Cancellation across classes preserves the difference.

For a source the nullities differ by two. Thus $r=0$ forces $p=4$,
$q=3$ and $\ell=0$. If $r>0$, only the left side can gain support,
and at most in one class. A flag change therefore requires $p=3$.
In particular neither obstruction is possible when the union misses a
class, when $p\le2$, or when both sides are full.

Two source words illustrate the remaining difficulties.

| Source | Nullities | Why it stops |
|---|---|---|
| LL / LL / LL / RRRRRR | $(3,5)$ | The tentative flip fills the last missing class on the left. The extra fullness bit changes its nullity again. |
| LL / LRRR / LRR / LRR | $(2,4)$ | The first class cancels the free R of the second class. Both remaining classes are at their floors on the right. |

Neither example has exceptional union shape. A completion must send
unassigned sources to distinct balanced words outside the image already
used, or revise the matching. The existing coefficient comparison cannot
by itself specify those moves.

## Verify independently

~~~sh
python formalization/check.py --move
~~~

The Lean entry point is Paired.Move.tryMove. The input is a list of four
words in Paired.Part. The source hypothesis Fits uses the original
cyclicity and nullity definitions. Lean writes the nullities as
$(j,j+2)$ and $(j+1,j+1)$ with $j=k-1$.

| Lean statement | Guarantee |
|---|---|
| tryMove_spec | Every returned image has the prescribed nullities and the inverse recovers the source. |
| injective | Distinct accepted sources have distinct images. |
| remaining | A rejected source has one of the two obstructions above. |
| covered | The stated complete subfamilies need no acceptance test. |

The independent build imports the labelled model only. It never invokes
the log-concavity theorem, a table of pairs or a search for an available target.

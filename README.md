# Four paths and one exceptional index

**Working draft · Computational evidence · Incomplete Lean 4 formalization**

Take four internally disjoint paths between two vertices, with positive lengths
$m_1,\ldots,m_4$. In the dual graphic matroid these lengths become the class
sizes of a parallel extension of $U_{3,4}$. Count cyclic sets by their nullity
to obtain $h_k$. The manuscript asks why the inequality
$h_k^2 \ge h_{k-1} h_{k+1}$ can fail only at $k=2$ among positive indices.

The proposed proof groups ordered pairs of cyclic sets by their union,
then stratifies by intersection size. It uses Schur coefficients and
compensation between adjacent terms to control the resulting boundary cases.
A complete description of the sign at index two is a separate question.

## Reproduce a finite calculation

Run from this directory with Python 3.12 and its standard library.

```sh
python checks/verify_extension_exact.py --max-a 6 --max-t 8 --max-n 4 --max-endpoint 12
```

The scan checks endpoint kernels and the extension step using exact arithmetic.
In this box the extension test finds 14 listed instances for the first kernel,
3 for the second and no negative Schur atoms for the third. Enlarging the box
cannot establish the unbounded claim.

## A test for the formalization

The Lean project is under revision and is excluded from this snapshot.
Four placeholders remain, including a statement contradicted by the following example.

**Known false intermediate statement.** In UnionBlock
the current proxy assigns a monomial of degree $\sum_i\tau_i$ to each profile.
Its local gap is one exactly at that degree, so the proposed weighted sum is
$\binom{\sum_i m_i}{k}$. At $(1,1,1,1)$ the true polynomial is $1+u$,
giving gap 1 at index 1 while the proxy gives 4. The manuscript uses a
bivariate enumerator of ordered pairs with prescribed union. Formalization
must represent those pairs before attempting this identity.

MainTheorem has three more
placeholders, for the general branch and two ranges of the separate diagonal
threshold. Its declarations allow zero sizes. The manuscript assumes positive
sizes. The bounded branch uses sizes below 4 and indices below 7 except 2.
Treat historical comments in the source as development notes. No general
machine-checked result is claimed.

AI tools assisted this research and repository preparation. The precise
division of work remains to be documented.

Run `python checks/proxy_counterexample.py` to reproduce the discrepancy in the current encoding.

[Theta matroids series](https://github.com/AlanAkillove/theta-matroids) · [Shared definitions and counting formula](https://github.com/AlanAkillove/theta-matroids/blob/main/MATHEMATICS.md)

## Counting both sets in a union

Run `python checks/union_pairs.py`. Fix a labelled union with $t_i$ elements in each class. Let $B_t(x,y)$ count ordered pairs of cyclic sets covering exactly that union by their two nullities. Grouping by union gives

$$
H_m(x)H_m(y)=\sum_{0\le t\le m}\left(\prod_i\binom{m_i}{t_i}\right)B_t(x,y).
$$

Subtract the coefficient at $(k-1,k+1)$ from the coefficient at $(k,k)$ to recover the gap. The script checks every coefficient for the 11 sorted positive tuples with entries at most three and sum at most nine. It detects cyclicity by deleting each selected element and checking rank. Restricted unions may have empty classes. Sign estimates and the Lean implementation remain open.

## A negative local coefficient

Run `python checks/profile_counts.py` to compare the labelled enumeration with a second algorithm. In a class of size $t$, choose $a$ labels for the first set and $s$ of those for the intersection. All remaining labels outside the first set belong to the second. This gives class sizes $a,t-a+s$ with multiplicity $\binom{t}{a}\binom{a}{s}$. The program tests cyclicity from the occupied classes and multiplies the four weights.

Both algorithms agree on all coefficients for the 35 sorted profiles with entries from zero through three. For $(1,3,3,3)$ the coefficients at $(2,2)$ and $(1,3)$ are 0 and 27. Their difference is **−27**. This is one union block. The graph's gap also includes contributions from smaller unions.

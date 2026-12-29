# One obstruction to log-concavity on four paths

[Read the seven-page proof](paper/FourPaths.pdf) · [TeX](paper/FourPaths.tex) · [Lean proof guide](PROOF.md) · [Series overview](https://github.com/AlanAkillove/theta-matroids)

Join two vertices by four internally disjoint paths with positive lengths
$a,b,c,d$. Let $h_k$ count the flats of corank $k$ in the graphic matroid.
These are the Whitney numbers of the second kind in reverse order.

**Only corank two can fail.** One comparison decides ordinary log-concavity
for the entire sequence, whatever the lengths.

$$
\text{All interior inequalities hold}\quad\Longleftrightarrow\quad h_2^2\ge h_1h_3.
$$

## Why 27?

In the dual matroid a flat complement is a cyclic set. Group ordered pairs
of cyclic sets by their exact labelled union. Within each union compare
the number of pairs with nullities $(k,k)$ and $(k-1,k+1)$.

Only one union shape gives a negative difference. Its four class sizes
are $(1,3,3,3)$ up to order. At total nullity four the two sets have to be
disjoint, both of rank three. The set containing the singleton must take
one label from each triple. Its partner takes the remaining pairs.

There are $3^3=27$ choices of type $(1,3)$ and none of type $(2,2)$.
Other unions can compensate for this loss. The sign of the total gap
still depends on the lengths.

## Read just the part you need

| Question | Paper | Lean |
|---|---|---|
| Why is the first failure at 26 for $(n,n,n,1)$? | [Direct edge, p. 2](paper/DirectEdge.pdf#page=2) | [unique_failure](formalization/DirectEdge.lean) |
| What changes for $(a,b,c,1)$? | [Two-page proof](paper/DirectEdge.pdf) | [obstruction](formalization/Obstruction.lean) |
| Why is there only one negative union shape? | [Four paths, pp. 1–6](paper/FourPaths.pdf) | [four_paths](formalization/Theorem.lean) |
| How do the counts correspond to graphic flats? | [Duality and proof guide](PROOF.md) | [graphic_identity](formalization/Graphic.lean) |
| Which four lengths give a failure? | [Three counts, p. 7](paper/FourPaths.pdf#page=7) | [failure_iff](formalization/SymmetricGap.lean) |

For a [direct matching of labelled pairs](MOVE.md), follow one label
through the proof and its inverse. This argument covers the direct-edge
family. The matching for four arbitrary lengths remains partial.

## Check the proof

With Python 3.12 and Lean 4.31.0, run this from the repository root.

~~~sh
python formalization/check.py --core
~~~

The core proof uses symmetric chains and comparisons within a fixed union.
It covers all positive lengths without a search over parameters. The
[reproduction guide](CHECKS.md) separates the full build and numerical tests.

## Further reading

The [longer draft](paper/Central.pdf) and [guide to extensions](EXTENSIONS.md)
cover changing lengths and larger numbers of paths. Those arguments are
independent of the reading path above. The four-path theorem concerns
ordinary log-concavity of flat counts.

**Jianqiu Zheng** · School of Mathematics and Big Data, Chongqing University of Education, Chongqing, China.
Research drafts, not peer reviewed. OpenAI's GPT series assisted with
proof development, Lean formalization, verification and writing.

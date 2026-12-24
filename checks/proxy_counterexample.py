"""Regression case for the monomial proxy in UnionBlock.lean."""
from itertools import product
from math import comb, prod

m = (1, 1, 1, 1)
k = 1
# U(3,4) has just the empty set and the full circuit as cyclic sets.
h = [1, 1, 0]
lhs = h[k] ** 2 - h[k - 1] * h[k + 1]
rhs = sum(prod(comb(a, b) for a, b in zip(m, t))
          for t in product(*(range(a + 1) for a in m)) if sum(t) == k)
print("cyclic gap", lhs, "monomial sum", rhs)
assert (lhs, rhs) == (1, 4)

"""Check the bivariate union identity on small labelled parallel classes."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, prod


def cyclic_sets(sizes):
    blocks = []
    offset = 0
    for m in sizes:
        blocks.append(((1 << m) - 1) << offset)
        offset += m

    def rank(s):
        return min(3, sum(bool(s & b) for b in blocks))

    for s in range(1 << offset):
        r = rank(s)
        if all(rank(s ^ (1 << i)) == r for i in range(offset) if s >> i & 1):
            yield s, s.bit_count() - r


def full_union(sizes):
    full = (1 << sum(sizes)) - 1
    sets = list(cyclic_sets(sizes))
    return Counter((i, j) for a, i in sets for b, j in sets if a | b == full)


def check(m):
    h = Counter(d for _, d in cyclic_sets(m))
    expected = Counter({(i, j): x*y for i, x in h.items() for j, y in h.items()})
    actual = Counter()
    for t in product(*(range(x+1) for x in m)):
        weight = prod(comb(x, y) for x, y in zip(m, t))
        for ij, n in full_union(t).items():
            actual[ij] += weight * n
    if actual != expected:
        raise AssertionError((m, expected - actual, actual - expected))
    return actual


if __name__ == "__main__":
    cases = list(combinations_with_replacement(range(1, 4), 4))
    for m in cases:
        if sum(m) <= 9:
            pairs = check(m)
            print(m, "gap at 1:", pairs[1, 1] - pairs[0, 2])

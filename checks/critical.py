"""Exact corank-two test. See formalization/SymmetricGap.lean."""
import argparse
from itertools import combinations, product
from math import comb, prod


def evaluate(lengths):
    if len(lengths) != 4 or min(lengths) < 1:
        raise ValueError("Expected four positive path lengths")
    x, y, z, m = (sum(prod(c) for c in combinations(lengths, j))
                  for j in range(1, 5))
    u = 12*x**2 - 12*x - 24*y
    v = 4*x**3 - 12*x**2 - 18*x*y + 8*x + 6*y**2 + 30*y + (30-12*x)*z
    w = (x**4 - 6*x**3 - 6*x**2*y + 11*x**2 + 2*x*y**2 + 28*x*y
         - 6*x - 6*y**2 - 30*y + 3*z**2 + (-4*x**2+33*x-5*y-51)*z)
    r, q = 12*x-36, 4*x**2-11*x-8*y+20
    A, B, C = r*r-24*q, 24*w+u*q-2*v*r, v*v-u*w
    disc = B*B - 4*A*C
    lhs = (2*A*m-B)**2
    scaled = u+24*m, v+r*m, w+q*m
    assert A > 0 and all(value % 24 == 0 for value in scaled)
    h1, h2, h3 = (value // 24 for value in scaled)
    gap = h2*h2-h1*h3
    assert lhs-disc == 2304*A*gap
    return (h1, h2, h3), gap, lhs, disc


def check():
    from profile_counts import defect
    # Independent cyclic-set counts. Nullity <= 3 requires at most six labels.
    examples = [(1, 1, 1, 1), (1, 2, 3, 5), (3, 4, 5, 6), (32, 32, 32, 2),
                (2, 33, 33, 33), (1, 25, 26, 26), (100, 99, 80, 3)]
    for lengths in examples:
        counts = [0]*4
        for occ in product(*(range(min(6, n)+1) for n in lengths)):
            if sum(occ) > 6:
                continue
            j = defect(occ)
            if j is not None and j <= 3:
                counts[j] += prod(comb(n, k) for n, k in zip(lengths, occ))
        assert evaluate(lengths)[0] == tuple(counts[1:]), lengths
    for d, start in [(1, 26), (2, 33)]:
        for n in (start-1, start):
            assert (evaluate((n, n, n, d))[1] < 0) == (n == start)
    print("Symmetric formula agrees with independent occupancy counts and both thresholds.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", type=int, nargs="*", metavar="N")
    args = parser.parse_args()
    if not args.lengths:
        check()
    elif len(args.lengths) != 4 or min(args.lengths) < 1:
        parser.error("Supply four positive path lengths or none for self-checks")
    else:
        counts, gap, lhs, disc = evaluate(args.lengths)
        print("h1, h2, h3 =", counts)
        print("Delta_2 =", gap)
        print("Squared distance =", lhs, "  Discriminant =", disc)
        print("Unique failure at corank two" if lhs < disc else "Log-concave at every corank")

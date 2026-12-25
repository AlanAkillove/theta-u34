"""Compute a fixed union block by occupancy, independently of bit masks."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, prod

from union_pairs import full_union


def choices(t):
    # Select the x members of X. All other labels must lie in Y.
    for x in range(t + 1):
        for shared in range(x + 1):
            yield x, t - x + shared, comb(t, x) * comb(x, shared)


def defect(s):
    support = sum(x > 0 for x in s)
    if support < 4 and 1 in s:
        return None
    return sum(s) - min(3, support)


def block(profile):
    result = Counter()
    for row in product(*(choices(t) for t in profile)):
        x, y, weights = zip(*row)
        i, j = defect(x), defect(y)
        if i is not None and j is not None:
            result[i, j] += prod(weights)
    return result


if __name__ == "__main__":
    profiles = list(combinations_with_replacement(range(4), 4))
    for profile in profiles:
        by_size = block(profile)
        by_label = full_union(profile)
        if by_size != by_label:
            raise AssertionError((profile, by_size - by_label, by_label - by_size))
    print(len(profiles), "profiles agree coefficient by coefficient")
    b = block((1, 3, 3, 3))
    if (b[2, 2], b[1, 3], b[3, 1]) != (0, 27, 27):
        raise AssertionError(b)
    print("Local gap at defect 2:", b[2, 2] - b[1, 3])

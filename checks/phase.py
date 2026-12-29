"""Exact failure intervals on any positive integer ray. No scan over lengths."""
import argparse
from fractions import Fraction
from critical import evaluate


def first(lo, hi, test):
    """First true point of a monotone predicate with a true upper endpoint."""
    while lo < hi:
        mid = (lo+hi)//2
        if test(mid):
            hi = mid
        else:
            lo = mid+1
    return lo


def search(lo, test):
    hi = lo
    while not test(hi):
        hi *= 2
    return first(lo, hi, test)


def intervals(i, j, k, d):
    if min(i, j, k, d) <= 0:
        raise ValueError("Speeds and fourth length must be positive integers")

    def value(x):
        return Fraction(evaluate((1+i*x, 1+j*x, 1+k*x, d))[1], x**6)

    def slope(x):
        return value(x+1)-value(x)

    # Third forward differences are negative, so slope has a single peak.
    peak = search(1, lambda x: slope(x+1) <= slope(x))
    if slope(peak) <= 0:
        p = q = 1
    else:
        p = first(1, peak, lambda x: slope(x) > 0)
        q = search(peak, lambda x: slope(x) <= 0)

    def bad(x):
        return value(x) < 0

    if not bad(p):
        return [(search(q, bad), None)]
    start = first(1, p, bad)
    if bad(q):
        return [(start, None)]
    end = first(p, q, lambda x: not bad(x))-1
    return [(start, end), (search(q, bad), None)]


def check():
    from threshold import first_failure
    assert intervals(1, 20, 20, 100) == [(2, 17), (392, None)]
    assert intervals(1, 100, 100, 100)[0][0] == 1
    assert intervals(1, 2, 3, 100) == [(548, None)]
    for d in (1, 2, 100, 10**12):
        assert intervals(1, 1, 1, d) == [(first_failure(d)-1, None)]
    print("Ray checks passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", nargs="*", type=int, metavar="N")
    args = parser.parse_args()
    if not args.lengths:
        check()
    elif len(args.lengths) != 4 or min(args.lengths) <= 0:
        parser.error("Supply positive integers i j k d")
    else:
        for a, b in intervals(*args.lengths):
            print(f"{a} <= x <= {b}" if b is not None else f"x >= {a}")

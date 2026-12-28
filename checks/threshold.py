"""First failure for Theta(n,n,n,d). Only integer arithmetic is used."""
import argparse

from critical import evaluate


def cubic(x, d):
    return 3*x**3 - 24*d*x**2 - 9*d**2*x - 2*d**3


def root_floor(d):
    """Return floor(rho*d) by bisection of a strictly increasing sign test."""
    if d < 1:
        raise ValueError("The fourth length must be positive")
    lo, hi = 8*d, 9*d
    while hi - lo > 1:
        x = (lo + hi) // 2
        if cubic(x, d) > 0:
            hi = x
        else:
            lo = x
    return lo


def first_failure(d):
    """Critical.locate_eq reduces the search to at most two gap comparisons."""
    k = root_floor(d)
    for n in (k + 16, k + 17):
        if evaluate((n, n, n, d))[1] < 0:
            return n
    return k + 18


def check():
    # Regression tests only. The proof of the bounds is in Threshold.lean.
    for d in (1, 2, 3, 4, 5, 10, 25, 100, 1000, 10**12, 10**40):
        k = root_floor(d)
        n = first_failure(d)
        assert cubic(k, d) <= 0 < cubic(k+1, d)
        assert evaluate((n-1, n-1, n-1, d))[1] >= 0
        assert evaluate((n, n, n, d))[1] < 0
        assert 6 <= first_failure(d+1)-n <= 11
        print(f"d={d}  floor={k}  first_failure={n}  offset={n-k}")
    assert [first_failure(d) for d in (1, 2, 3)] == [26, 33, 41]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, nargs="?", help="fixed positive fourth length")
    args = parser.parse_args()
    if args.d is None:
        check()
    elif args.d < 1:
        parser.error("The fourth length must be positive")
    else:
        n = first_failure(args.d)
        print(f"Log-concave through n={n-1}. Unique failure at corank 2 for n >= {n}.")

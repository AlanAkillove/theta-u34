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


def ray_failure(d, speeds):
    """Theorem 7 guarantees termination and the single change of sign."""
    i, j, k = speeds
    if min(d, i, j, k) < 1 or (i*j+i*k+j*k)**2 > 4*(i+j+k)*i*j*k:
        raise ValueError("Require positive lengths and (ij+ik+jk)^2 <= 4(i+j+k)ijk")

    def fails(x):
        return evaluate((1+i*x, 1+j*x, 1+k*x, d))[1] < 0

    lo, hi = 0, 1
    while not fails(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if fails(mid):
            hi = mid
        else:
            lo = mid
    return hi


def check():
    signs = [evaluate((1+x, 1+20*x, 1+20*x, 100))[1] for x in (1, 5, 50, 400)]
    assert all(v*s > 0 for v, s in zip(signs, (1, -1, 1, -1)))
    # Regression tests only. The proof of the bounds is in Threshold.lean.
    for d in (1, 2, 3, 4, 5, 10, 25, 100, 1000, 10**12, 10**40):
        k = root_floor(d)
        n = first_failure(d)
        assert cubic(k, d) <= 0 < cubic(k+1, d)
        assert evaluate((n-1, n-1, n-1, d))[1] >= 0
        assert evaluate((n, n, n, d))[1] < 0
        if d >= 2:
            assert 8 <= first_failure(d+1)-n <= 9
            assert n-k in (16, 17)
        assert ray_failure(d, (1, 1, 1)) == n-1
        t = ray_failure(d, (1, 2, 3))
        assert evaluate((1+t, 1+2*t, 1+3*t, d))[1] < 0
        assert t == 1 or evaluate((t, 2*t-1, 3*t-2, d))[1] >= 0
        print(f"d={d}  floor={k}  first_failure={n}  offset={n-k}")
    assert [first_failure(d) for d in (1, 2, 3)] == [26, 33, 41]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, nargs="?", help="fixed positive fourth length")
    parser.add_argument("--ray", type=int, nargs=3, metavar=("I", "J", "K"))
    args = parser.parse_args()
    if args.ray and args.d is None:
        parser.error("Specify the fixed fourth length d")
    if args.d is None:
        check()
    elif args.d < 1:
        parser.error("The fourth length must be positive")
    elif args.ray:
        try:
            t = ray_failure(args.d, args.ray)
        except ValueError as err:
            parser.error(str(err))
        lengths = tuple(1+i*t for i in args.ray) + (args.d,)
        print(f"First failure at x={t}, lengths {lengths}. Only corank 2 fails for x >= {t}.")
    else:
        n = first_failure(args.d)
        print(f"Log-concave through n={n-1}. Unique failure at corank 2 for n >= {n}.")

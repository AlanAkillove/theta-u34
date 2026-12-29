"""Exact tests of the two support contributions in Theorem 14."""
import argparse
from math import comb

from many_paths import counts, gap


def power(f, r):
    """Coefficients of g=f^r through the supplied degree via f g' = r f' g."""
    g = [f[0]**r]
    for k in range(1, len(f)):
        total = sum(((r+1)*i-k)*f[i]*g[k-i] for i in range(1, k+1))
        term, rem = divmod(total, k*f[0])
        assert rem == 0 and term >= 0
        g.append(term)
    return g


def direct(r, m, degree):
    f = [comb(m, i+1) for i in range(degree+1)]
    full = power(f, r)
    proper = power([1]+f[1:], r)
    return [a+b for a, b in zip(proper, [0]+full)]


def failures(r, m, through):
    h = direct(r, m, through+1)
    return [j for j in range(1, through+1) if gap(h, j) < 0]


def check():
    for r, m in [(2, 1), (3, 26), (8, 256), (9, 750), (13, 2**13)]:
        assert direct(r, m, 2*r+1) == counts([m]*r+[1], 2*r+1)
    assert set(range(7, 10)) <= set(failures(8, 256, 16))
    assert set(range(8, 11)) <= set(failures(9, 750, 18))
    for r, first, last in [(8, 7, 9), (20, 21, 25), (40, 45, 50), (64, 74, 80)]:
        assert failures(r, 2**r, 2*r) == list(range(first, last+1))
    print("Two support contributions and consecutive failures checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", type=int, nargs="?", help="number of long paths")
    parser.add_argument("--length", type=int, help="common length (default 2^r)")
    parser.add_argument("--through", type=int, help="last corank tested (default 2r)")
    args = parser.parse_args()
    if args.r is None and args.length is None and args.through is None:
        check()
    elif args.r is None or any(n is not None and n < 1
                               for n in (args.r, args.length, args.through)):
        parser.error("supply r and use positive integers")
    else:
        m = args.length or 2**args.r
        through = args.through or 2*args.r
        print(f"{args.r} paths of length {m} and one direct edge")
        print(f"Failures through corank {through}", failures(args.r, m, through))

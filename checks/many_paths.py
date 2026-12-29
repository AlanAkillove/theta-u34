"""Flat counts at bounded corank for an arbitrary number of theta paths."""
from math import comb
import argparse


def counts(lengths, k):
    """Three products encode full, nonsingleton, and full nonsingleton supports."""
    if len(lengths) < 2 or min(lengths) < 1 or k < 0:
        raise ValueError("Require at least two positive lengths and a nonnegative corank")

    def product(start, allow_empty):
        row = [1] + [0]*k
        for m in lengths:
            out = row.copy() if allow_empty else [0]*(k+1)
            for size in range(start, min(m, k+1)+1):
                weight = comb(m, size)
                for j in range(size-1, k+1):
                    out[j] += row[j-size+1]*weight
            row = out
        return row

    full = product(1, False)
    proper = product(2, True)
    overlap = product(2, False)
    return [proper[j]-overlap[j]+(full[j-1] if j else 0) for j in range(k+1)]


def gap(h, j):
    return h[j]*h[j]-h[j-1]*h[j+1]


def check():
    from critical import evaluate
    for lengths in [(1, 2, 3, 4), (1, 26, 26, 26), (7, 12, 31, 55)]:
        h = counts(lengths, 3)
        assert tuple(h[1:]) == evaluate(lengths)[0]
    assert counts([1]*7, 4) == [1, 1, 0, 0, 0]
    assert counts([2, 3], 4) == [1, 10, 10, 5, 1]
    h = counts([1000, 1000, 1000, 100, 1], 4)
    assert gap(h, 2) < 0 and gap(h, 3) < 0
    print("Support counts checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", type=int, nargs="*")
    parser.add_argument("--through", type=int, default=4)
    args = parser.parse_args()
    if not args.lengths:
        check()
    else:
        h = counts(args.lengths, args.through+1)
        for j in range(1, args.through+1):
            print(f"corank {j}: h={h[j]}, gap={gap(h, j)}")

"""The four five-path examples from Theorem 13, with exact comparisons."""
from fractions import Fraction

from many_paths import counts


def exceptional(lengths, level):
    """Theorem 13 restricts the search to 2 through s-2 at these levels."""
    s = len(lengths)
    if s < 2 or level < 2*s-2:
        raise ValueError("require s >= 2 and level >= 2s-2")
    h = counts(lengths, s-1)
    return [j for j in range(2, s-1) if h[j-1]*h[j+1] > level*h[j]**2]


def check():
    rows = [
        ([1000, 1000, 1000, 100, 1], [], (1079, 1883)),
        ([1000, 1001, 1200, 1, 1], [2], (26235, 17)),
        ([1000]*4+[1], [3], (666, 18185)),
        ([10**10]*3+[10**7, 1], [2, 3], (56074, 58848)),
    ]
    for lengths, expected, thousandths in rows:
        h = counts(lengths, 4)
        assert exceptional(lengths, 8) == expected
        assert tuple(round(Fraction(1000*h[j-1]*h[j+1], h[j]**2))
                     for j in (2, 3)) == thousandths
        assert counts(lengths+[1]*3, 12) == counts(lengths, 12)
        print(lengths, expected)
    assert exceptional([1, 1], 2) == []
    assert exceptional([1]*9, 16) == []


if __name__ == "__main__":
    check()

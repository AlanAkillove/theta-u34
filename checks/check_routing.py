"""Check each phase and row separately by assigning each ordered cover once."""
from collections import Counter
from itertools import product, permutations
from math import prod
from check_central import audit
from profile_counts import choices, defect


def route(t):
    result = Counter()
    for parts in product(*(choices(n) for n in t)):
        xs, ys, mult = zip(*parts)
        i, j = defect(xs), defect(ys)
        if i is None or j is None:
            continue
        missing_x = [r for r in range(4) if xs[r] == 0]
        missing_y = [r for r in range(4) if ys[r] == 0]
        q = [x+y-n for x,y,n in zip(xs,ys,t)]
        weight = prod(mult)
        if not missing_x and not missing_y:
            result[0,tuple(q),i,j] += 12*weight
        elif not missing_x or not missing_y:
            for r in (missing_x or missing_y)[1:]:
                q[r] = 1
            result[1,tuple(q),i,j] += 12*weight
        else:
            m = len(missing_x)*len(missing_y)
            for a,b in product(missing_x,missing_y):
                row = q.copy()
                for r in missing_x + missing_y:
                    row[r] = int(r not in (a,b))
                if m == 3:
                    result[2,tuple(1-x for x in row),i,j] += weight
                result[2,tuple(row),i,j] += (12//m - int(m==3))*weight
    return result


def check(t):
    expected = route(t)
    actual = Counter()
    for q in product(*(range(n+1) for n in t)):
        for phase,row in enumerate(audit(t,q,separate=True)):
            for i,value in enumerate(row):
                actual[phase,q,i,len(row)-1-i] = value
    if actual != expected:
        raise AssertionError((t,actual-expected,expected-actual))
    return prod(n+1 for n in t)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    cases = sorted({p for t in [(2,4,4,4),(2,2,2,6),(2,3,4,5),(3,3,3,3)]
                    for p in permutations(t)})
    print(len(cases), "ordered profiles,", sum(check(t) for t in cases), "rows")

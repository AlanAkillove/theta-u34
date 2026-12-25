"""Audit the row allocation independently of the Schur-chain proof.
Rows are lists indexed by the y-exponent. All shares use denominator 12.
No finite bound from this script is used in Central.tex.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from profile_counts import block
from union_pairs import full_union


def mul(*rows):
    a = [1]
    for b in rows:
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        a = c
    return a


def mono(a, b):
    return [0]*a + [1] + [0]*b


def sym(a):
    return [x+y for x,y in zip(a,a[::-1])]


def local(t,q,mode):
    # Count explicitly by left size and intersection, with missing
    # X inserted only in row 1 of a later mixed class.
    d = t+q-2
    a = [0]*(d+1)
    for x in range(1,t+1):
        y = t+q-x
        if not 1 <= y <= t:
            continue
        if mode in ("early","late","T") and x == 1:
            continue
        if mode == "T" and y == 1:
            continue
        a[x-1] = comb(t,x)*comb(x,q)
    if mode == "late" and q == 1:
        a[0] += 1
    if mode == "T":
        a = [2*v for v in a]
        if q == 1:
            a[0] += 1
            a[-1] += 1
    return a


def central(a):
    k = len(a)//2
    return a[k] - (a[k-1] if k else 0)


def audit(t,q,*,separate=False):
    ix = range(4)
    Z = [i for i in ix if q[i]==0]
    e = sum(t[i]==2 for i in Z)
    I = mul(mono(1,1), *(local(t[i],q[i],"I") for i in ix))
    M, B = [0]*len(I), [0]*len(I)

    def credit(target, term, scale):
        assert len(target)==len(term)
        for k,x in enumerate(term):
            target[k] += x*scale

    for i in Z:
        passive = [local(t[j],q[j],"early" if j<i else "late") for j in ix if j!=i]
        credit(M, sym(mul(mono(0,t[i]),*passive)), 12)
    for i,j in combinations(Z,2):
        passive = [local(t[k],q[k],"T") for k in ix if k not in (i,j)]
        credit(B, mul(sym(mono(t[i]-1,t[j]-1)),*passive), 3)
    if sorted(q)==[0,0,1,1]:
        i,j = [k for k in ix if q[k]==1]
        credit(B, mul(sym(mono(t[i]-1,t[j]-1)),sym(mono(0,sum(t[k]-1 for k in Z)))),1)
    if len(I)%2:
        x,y,z = map(central,(I,M,B))
        assert x>=0 and y>=-[8,6,0][min(e,2)]*x and z>=-(4 if e==0 else 6)*x,(t,q,x,y,z)
    if separate:
        return [12*x for x in I], M, B
    return [12*x+y+z for x,y,z in zip(I,M,B)]


def check(t):
    result = Counter()
    for q in product(*(range(m+1) for m in t)):
        row = audit(t,q)
        for i,v in enumerate(row):
            result[i,len(row)-1-i] += v
    target = Counter({ij:12*x for ij,x in block(t).items()})
    assert result==target,(t,result-target,target-result)
    return prod(m+1 for m in t)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    cases = list(combinations_with_replacement(range(2,6),4))
    cases.extend([(4,2,4,4),(2,2,2,6),(2,4,6,8),(3,5,7,9),(8,3,2,4)])
    print("rows reconstructed and bounded:",sum(check(t) for t in cases),flush=True)
    for t,q in [((2,6,2,2),(1,1,0,0)),((2,4,4,4),(0,0,0,0)),
                ((3,5,7,9),(0,0,0,0)),((19,32,17,6),(0,1,0,2)),
                ((2,10,2,6),(1,1,0,0))]:
        audit(t,q)
    for t in [(0,1,2,3),(0,2,2,3),(1,2,3,3),(1,3,3,3),(3,1,3,3),(1,1,2,4)]:
        b=full_union(t)
        assert b==block(t)
        for k in range(1,sum(t)+1):
            g=b[k,k]-b[k-1,k+1]
            if k==2 and sorted(t)==[1,3,3,3]:
                assert g==-27
            else:
                assert g>=0
    print("boundary cases passed")

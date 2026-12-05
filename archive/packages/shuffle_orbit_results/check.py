"""Cross-check each degree by labeled degree-sequence DP and replay the 13x13 construction."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial,prod
from regular7 import labeled_rows,MAPS

def independent_count(d):
    @lru_cache(None)
    def count(i,residual):
        if i==7:
            return int(all(x==0 for x in residual))
        total=0
        for subset in combinations(range(7),d):
            if any(residual[j]==0 for j in subset):
                continue
            new=list(residual)
            for j in subset: new[j]-=1
            total+=count(i+1,tuple(sorted(new)))
        return total
    return count(0,(d,)*7)

for d in range(1,4):
    families=labeled_rows(d)
    weight=sum(factorial(7)//prod(factorial(k) for k in Counter(c).values())
               for c in families)
    expected=independent_count(d)
    assert weight==expected
    classes=0
    while families:
        c=next(iter(families))
        transformed=[tuple(sorted(mp[x] for x in c)) for mp in MAPS]
        # The identity permutation occurs first. Check for a second actual symmetry.
        assert c in transformed[1:]
        orbit=set(transformed)
        assert orbit<=families
        families-=orbit
        classes+=1
    print('degree',d,'classes',classes,'labeled',expected)

N=13
D={0,1,3,9}
target={(r,c) for r in range(N) for c in range(N) if (r-c)%N in D}
def step(P,f,g):
    return {(f[r],c) for r,c in P}|{(r,g[c]) for r,c in P}
def word(r,c):
    delta=(r-c)%N
    d=min(D-{delta})
    h=((d-delta)*pow(15,-1,N))%N
    seed_cols={(r-u+15*h)%N for u in D}
    assert c in seed_cols and h
    x,y,z=sorted(seed_cols-{c})
    identity=list(range(N))
    g1=identity.copy()
    g1[c]=x
    g2=identity.copy()
    g2[c],g2[x]=y,z
    letters=[(identity,g1),(identity,g2)]
    for j in range(4):
        v=(1<<j)*h
        letters.append(([(i+v)%N for i in identity],[(i-v)%N for i in identity]))
    return letters
for r in range(N):
    for c in range(N):
        P={(r,c)}
        for f,g in word(r,c): P=step(P,f,g)
        assert P==target
assert 2**5<len(target)<=2**6
print('13x13: optimal distance 6 for all 169 starts; target size',len(target))

"""All regular 7 by 7 binary matrices modulo independent row/column renumbering."""
from collections import Counter
from itertools import combinations, permutations
from math import factorial

N=7
PERMS=list(permutations(range(N)))
MAPS=[[sum(1<<p[i] for i in range(N) if m>>i&1) for m in range(128)] for p in PERMS]

def labeled_rows(degree):
    choices=list(combinations(range(N),degree))
    # Rows arrive in a fixed order. Column order is immaterial.
    states={(0,)*N}
    for i in range(N):
        next_states=set()
        for cols in states:
            for choice in choices:
                new=list(cols)
                for j in choice:
                    new[j] |= 1<<i
                if all(c.bit_count()<=degree<=c.bit_count()+N-1-i for c in new):
                    next_states.add(tuple(sorted(new)))
        states=next_states
    return states

def inspect(d):
    remaining=labeled_rows(d)
    total=len(remaining)
    reps=Counter()
    rigid=[]
    while remaining:
        c=next(iter(remaining))
        orbit={tuple(sorted(mp[x] for x in c)) for mp in MAPS}
        assert orbit<=remaining
        remaining-=orbit
        stabilizer=factorial(N)//len(orbit)
        reps[stabilizer]+=1
        if stabilizer==1 and len(set(c))==N:
            rigid.append(c)
    print(d,total,sum(reps.values()),sorted(reps.items()),'rigid',rigid,flush=True)
    return rigid
if __name__=='__main__':
    for d in (1,2,3):
        inspect(d)

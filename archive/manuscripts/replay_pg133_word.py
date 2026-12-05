from pathlib import Path
import json
from itertools import product

folder = Path(__file__).resolve().parent
labels=[v for v in product(range(11),repeat=3) if next((x for x in v if x),0)==1]
A=((7,0,4),(10,3,9),(4,4,6))
def cross(x,y):
    return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
B=tuple(cross(A[(i+1)%3],A[(i+2)%3]) for i in range(3))
def orbit(matrix):
    v=labels[0]
    result=[]
    for _ in range(133):
        result.append(v)
        raw=[sum(a*b for a,b in zip(row,v))%11 for row in matrix]
        inv=pow(next(x for x in raw if x),-1,11)
        v=tuple(x*inv%11 for x in raw)
    assert v==labels[0] and len(set(result))==133
    return result

points,lines=orbit(A),orbit(B)
seed=[(1,108),(1,82),(1,62),(82,111),(82,12),(3,60),(0,80),(0,21),
      (0,129),(0,50),(67,0),(0,66),(0,119),(1,120)]
representatives={}
for r,c in seed:
    representatives.setdefault(r,c)
rep_rows=[0]+sorted(set(representatives)-{0})
rep_cols=[0]+sorted(set(representatives.values())-{0})
# Letters use sparse function overrides, with identity elsewhere.
word=[]
matching={0:0}
for r,c in zip(rep_rows[1:],rep_cols[1:]):
    old=matching[0]
    word.append(({0:r},{old:c}))
    matching[0]=c
    matching[r]=old
inv={c:r for r,c in representatives.items()}
word.append(({r:inv[c] for r,c in matching.items()},
             {c:representatives[r] for r,c in matching.items()}))
for r,c in seed:
    if c!=representatives[r]:
        word.append(({}, {representatives[r]:c}))
state={(0,0)}
def apply(step):
    global state
    f,g=step
    state={(f.get(r,r),c) for r,c in state}|{(r,g.get(c,c)) for r,c in state}
for step in word:
    apply(step)
assert state==set(seed)
for _ in range(131):
    state={((r+1)%133,c) for r,c in state}|{(r,(c-1)%133) for r,c in state}
lex={v:i for i,v in enumerate(labels)}
actual={(lex[points[r]],lex[lines[c]]) for r,c in state}
bitmap=(folder/'PG11_133.txt').read_text().splitlines()
expected={(r,c) for r,row in enumerate(bitmap) for c,b in enumerate(row) if b=='1'}
assert actual==expected
print('exact match:',len(actual),'cells;',len(word)+131,'letters')
print('prefix',word)
print('powers',[(j,points[j%133],lines[j%133]) for j in (7,19,133)])

from sparse import construct,replay,projections
from itertools import product
from random import Random

def test(t):
    if not t:return 0
    rows,cols=projections(t)
    for start in product(rows,cols):
        w=construct(t,start)
        if replay(w,start)!=t:raise ValueError((t,start,w))
    return len(rows)*len(cols)
patterns=[(),(0,),(1,),(2,),(0,1),(0,2),(1,2)]
cases=0
for cols in product(patterns,repeat=4):
    cases+=test({(r,c) for c,R in enumerate(cols) for r in R})
rng=Random(16247)
larger=0
for k in range(80):
    m=rng.randrange(7,16);n=rng.randrange(7,20)
    T={(r,c) for c in range(n) for r in rng.sample(range(m),rng.choice([1,2,2,2]))}
    larger+=test(T)
# Anchors on a cycle with branching, plus unrestricted dense columns.
dense={(r,c) for c,R in enumerate([[0,1],[1,2],[0,2],[2,3],[3,4],[3,5],[5,6],list(range(7)),[1,2,3,4,6]]) for r in R}
print('exhaustive 3x4 legal starts',cases,'random larger legal starts',larger,'dense example starts',test(dense))

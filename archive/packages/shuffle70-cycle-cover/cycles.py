"""Exact obstructions for all permutation extensions of disjoint prescribed row cycles."""
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def proof(K,cycles):
    rows=[x for c in cycles for x in c]
    succ=[x for c in cycles for x in c[1:]+c[:1]]
    prev=[x for c in cycles for x in c[-1:]+c[:-1]]
    assert len(rows)==len(set(rows))
    def pack(indices):
        return [sum(int(K[i,j])<<z for z,i in enumerate(indices)) for j in range(K.shape[1])]
    R,F,B=map(pack,(rows,prev,succ))
    # A missing column cannot be supplied by any single outgoing neighbor.
    if any(r&~f==0 for r in R for f in F):return False
    n=len(R);allow=np.ones((n,n,n),dtype=bool)
    for sh in range(0,len(rows),64):
        a,b,c=[np.array([(v>>sh)&((1<<64)-1) for v in data],dtype=np.uint64) for data in (R,B,F)]
        allow&=(a[:,None,None]&~(b[None,:,None]|c[None,None,:]))==0
    edges=np.ones((n,n),bool)
    while True:
        win=allow&edges.T[:,:,None]&edges[:,None,:]
        new=win.any(1)&win.any(2).T
        if (maximum_bipartite_matching(csr_matrix(new))<0).any():return True
        if np.array_equal(new,edges):return False
        edges=new

def main():
    from random import Random
    import json
    home=Path(__file__).resolve().parent
    K=np.array([[int(c) for c in l] for l in (home/'candidate70.txt').read_text().splitlines()])
    rng=Random(731);best=None
    for trial in range(24):
        p=list(range(70));rng.shuffle(p)
        cycles=[p[i:i+2] for i in range(0,70,2)]
        for c in cycles[:]:
            rest=[a for a in cycles if a!=c]
            if proof(K,rest):cycles=rest
        if proof(K,cycles) and (best is None or len(cycles)<len(best)):best=cycles
    assert best and proof(K,best)
    print(best,2*len(best),flush=True)
    (home/'cycles.json').write_text(json.dumps(best))
if __name__=='__main__':main()

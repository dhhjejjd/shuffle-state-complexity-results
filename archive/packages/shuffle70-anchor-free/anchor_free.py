"""Column-window obstruction for an entire Hamming ball of row functions."""
from pathlib import Path
from math import gcd
import numpy as np
import sys

def bounds(K,perm):
    cols=[sum(int(K[i,j])<<i for i in range(70)) for j in range(70)]
    # forward[k] = sigma(C_k), backward[b] = sigma^{-1}(C_b).
    forward=[sum(int(K[i,j])<<int(perm[i]) for i in range(70)) for j in range(70)]
    backward=[sum(int(K[perm[i],j])<<i for i in range(70)) for j in range(70)]
    gap=min((c&~v).bit_count() for c in cols for v in forward)
    def parts(seq,shift):
        return np.array([(x>>shift)&((1<<64)-1) for x in seq],dtype=np.uint64)
    w=0
    for shift in (0,64):
        w=w+np.bitwise_count(parts(cols,shift)[:,None,None]&
              ~(parts(backward,shift)[None,:,None]|parts(forward,shift)[None,None,:]))
    good=[]
    for d in range(min(4,gap)):
        allowed=w<=2*d
        arcs=np.ones((70,70),dtype=bool)
        while True:
            # Triple indexed center, preceding label, following label.
            choices=allowed & arcs.T[:,:,None] & arcs[:,None,:]
            new=choices.any(1)&choices.any(2).T
            if np.any(~new.any(1)) or np.any(~new.any(0)):break
            if np.array_equal(new,arcs):
                # Hall via augmenting paths in the surviving bipartite graph.
                from scipy.sparse.csgraph import maximum_bipartite_matching
                from scipy.sparse import csr_matrix
                if np.all(maximum_bipartite_matching(csr_matrix(new))>=0):return good
                break
            arcs=new
        good.append(d)
    return good

if __name__=='__main__':
    K=np.array([[int(c) for c in s] for s in Path(sys.argv[1]).read_text().splitlines()])
    units=[1] if len(sys.argv)<3 else [u for u in range(70) if gcd(u,70)==1]
    for ax,M in enumerate((K,K.T)):
        for u in units:
            for v in range(70):
                if (u,v)==(1,0):continue
                ds=bounds(M,(u*np.arange(70)+v)%70)
                print(ax,u,v,max(ds,default=-1),flush=True)

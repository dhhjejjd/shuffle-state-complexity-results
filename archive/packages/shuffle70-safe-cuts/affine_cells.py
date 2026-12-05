"""One-cell mismatch certificates against affine reference permutations, labels mod 70."""
from math import gcd
from pathlib import Path
import sys
import numpy as np

def disjoint_holes(K,X,H):
    ids=np.arange(len(K));bits=1<<np.arange(len(H))
    s=bits@K[X];t=bits@K[H];types=np.arange(2**len(H))
    sc=K@(s[:,None]==types).astype(int)
    tc=K@(t[:,None]==types).astype(int)
    bad_next=(tc[:,s]==0).astype(np.int16)
    bad_prev=(sc[:,t]==0).astype(np.int16)
    holes=np.zeros((len(K),len(K),len(K)),bool)
    for i in ids[~np.isin(ids,H+X)]:
        cols=np.flatnonzero(K[i])
        holes[i]=(bad_next[:,cols]@bad_prev[:,cols].T)>0
    return holes

if __name__=='__main__':
    K=np.array([[int(c) for c in l] for l in Path(sys.argv[1]).read_text().splitlines()])
    ids=np.arange(70)
    affine=np.array([(u*ids+v)%70 for u in range(70) if gcd(u,70)==1 for v in range(70)])
    prev=np.argsort(affine,axis=1)
    mins=[[],[]]
    for l in Path(sys.argv[2]).read_text().splitlines():
        ax,*v=map(int,l.split());k=len(v)//2
        holes=disjoint_holes(K.T if ax else K,v[:k],v[k:])
        counts=holes[ids,prev,affine].sum(1)
        mins[ax].append(int(counts.min()))
    for a,z in enumerate(mins):
        print(a,len(affine),'minimum residual rows with a forced cell',min(z), 'minimum Hamming distance',(min(z)+1)//2)

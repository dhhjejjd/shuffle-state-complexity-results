"""Affine distance from residual deficits, allowing arbitrary column functions."""
from pathlib import Path
from math import gcd
import numpy as np

def number(mask):
    return sum(1<<int(j) for j in np.flatnonzero(mask))

def limbs(values):
    return [np.array([(v>>b)&((1<<64)-1) for v in values],dtype=np.uint64) for b in (0,64)]

def budget(K,X,H,pred,succ):
    bits=1<<np.arange(5);s=bits@K[X];t=bits@K[H];k=np.arange(32)
    assert sum(s==0)==sum(t==0)
    sc=K@(s[:,None]==k).astype(int);tc=K@(t[:,None]==k).astype(int)
    A=limbs([number((s!=0)&(row[s]==0)) for row in tc])
    D=limbs([number((t==0)|(row[t]==0)) for row in sc]);R=limbs(list(map(number,K)))
    counts=np.zeros(len(pred),dtype=int)
    for i in sorted(set(range(70))-set(H+X)):
        a=pred[:,i];d=succ[:,i]
        needs=sum(np.bitwise_count(x[a]&y[d]&r[i]) for x,y,r in zip(A,D,R))
        counts+=needs>sc[d,0]
    return int(counts.min())

if __name__=='__main__':
    p=Path(__file__).resolve().parent
    K=np.array([[int(c) for c in z] for z in (p/'candidate70.txt').read_text().splitlines()])
    rec=[list(map(int,z.split())) for z in (p/'five-anchors.txt').read_text().splitlines()]
    succ=np.array([(u*np.arange(70)+v)%70 for u in range(70) if gcd(u,70)==1 for v in range(70)])
    pred=np.argsort(succ,axis=1);q=[[],[]]
    for ax,*v in rec:q[ax].append(budget(K.T if ax else K,v[:5],v[5:],pred,succ))
    print('minimum over anchors and affine permutations',*[min(a) for a in q])

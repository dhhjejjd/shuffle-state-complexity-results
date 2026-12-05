"""Integer union bound for Shuffle certificates, no target or letter enumeration."""
from math import comb
import sys
import numpy as np

B = 48
Q = 1 << B

def up_dyadic(a, exponent):
    if exponent <= B:
        return min(Q, a << (B-exponent))
    return min(Q, ((a-1) >> (exponent-B)) + 1) if a else 0

def function_counts(n):
    # A[k,h] refers to one specified allowed-to-move k-set.
    exact = []
    weighted = []
    for k in range(n+1):
        row = [1]
        for _ in range(k):
            row = [(row[r]*(n-k+r) if r<len(row) else 0) +
                   (row[r-1]*(k-r+1) if r else 0) for r in range(len(row)+1)]
        a = [row[k-h] - sum(comb(k,j)*exact[j][h] for j in range(h,k))
             for h in range(k+1)]
        assert min(a)>=0
        exact.append(a)
        weighted.append([comb(n,k)*v for v in a]+[0]*(n-k))
    assert sum(map(sum,weighted))==n**n
    return weighted

def bound(n,b,F):
    k = np.arange(n+1,dtype=np.int64)
    fixed = (n-k[:,None])*(n-k[None,:])
    # ceil(log2(count)); sentinel for an empty class.
    logs = np.array([[int(v-1).bit_length() if v else -1000000 for v in row]
                     for row in F],dtype=np.int64).T.copy()
    c = [comb(n,i) for i in range(n+1)]
    row_prob = (Q*sum(c[:b+1])) >> n
    lower = Q
    for _ in range(2*n):
        lower = lower*row_prob >> B
    truncated=sum(c[w] << w for w in range(b+1))
    gain=(n+b)-(truncated-1).bit_length()
    bad = up_dyadic(2*n*(n+1),n)
    for h in range(n):
        descriptions=c[h]
        for j in range(h):
            old=min(j,n-h)
            descriptions*= (old << gain)+(n-h-old)
        for t in range(h+1):
            rect = up_dyadic(c[h]*c[t],h*t)
            orient = 1 if h==t else 2
            if rect <= 1:
                bad += orient*rect
                continue
            partial = np.array([up_dyadic(descriptions*F[l][t],h*(n-b+gain))
                                for l in range(n+1)],dtype=np.int64)
            partial_sum = int(partial.sum())
            if partial_sum <= 1:
                bad += orient*min(partial_sum,rect)
                continue
            centers=np.maximum(0,max(0,n-4*h)*max(0,n-4*t)-fixed)
            exps=(logs[h,:,None]+logs[t,None,:] - h*(n-b)
                  -t*max(0,n-b-2*h) - (19*centers//128))
            if h==t==0:
                exps[0,0]=-1000000
            rounded = np.left_shift(np.int64(1),np.clip(B+exps,0,B))
            full=np.minimum(Q,rounded.sum(axis=0))
            bad += orient*min(rect,int(np.minimum(full,partial).sum()))
    return lower,bad

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        F=function_counts(n)
        for b in range(round(.575*n),round(.65*n)+1):
            a,z=bound(n,b,F)
            if a>z:
                print(n,b,a,z,'OK',flush=True)
                break
        else:
            print(n,'no bound',flush=True)


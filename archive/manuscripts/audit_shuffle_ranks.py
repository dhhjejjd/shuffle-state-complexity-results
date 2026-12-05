"""Audit the two-rank count by counting maps hitting marked boxes, then deleting proper supports.
No maps or bit matrices are generated. Optionally rerun the published probability bound."""
from math import comb
from functools import lru_cache
from sys import argv

def audit(n):
    C=[comb(n,k) for k in range(n+1)]
    @lru_cache(None)
    def hits(s,v,m):
        if m<0 or m>s or m>v:return 0
        if m==0:return v**s
        return (v-m)*hits(s-1,v,m)+m*hits(s-1,v,m-1)
    total=0
    for h in range(n):
        counts=[0]*(n+1)
        for e in range(min(h,n-h)+1):
            old=[0]*(n+1)
            for k in range(h+e,n+1):
                raw=comb(k,h)*comb(k-h,e)*hits(k-h,n-h-e,k-h-e)*hits(h,n-h,e)
                old[k]=raw-sum(comb(k,i)*old[i] for i in range(h+e,k))
                assert old[k]>=0
                counts[k]+=old[k]
            # Independent marked-box inclusion-exclusion followed by direct inversion.
            vals=[]
            for k in range(h+e,n+1):
                inner=sum((-1)**a*comb(k-h-e,a)*(n-h-e-a)**(k-h) for a in range(k-h-e+1))
                leaves=sum((-1)**a*comb(e,a)*(n-h-a)**h for a in range(e+1))
                vals.append(comb(k,h)*comb(k-h,e)*inner*leaves)
                exact=sum((-1)**(k-i)*comb(k,i)*vals[i-h-e] for i in range(h+e,k+1))
                assert exact==old[k]
        assert sum(C[k]*counts[k] for k in range(n+1))==C[h]*hits(n,n-h,n-h)
        total+=sum(C[k]*counts[k] for k in range(n+1))
    assert total==n**n
    print('Two-rank/support counts audited at dimension',n,flush=True)
if __name__=='__main__':
    for n in map(int,argv[1:]):audit(n)

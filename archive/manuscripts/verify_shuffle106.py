"""Second arithmetic audit for the critical dimension, using a different count of maps
and a weighted set-partition recurrence for the parent assignments."""
from math import comb, perm
from shuffle_rank_bound import function_counts


def audit(n=106,b=61):
    counts=function_counts(n)
    C=[comb(n,j) for j in range(n+1)]
    mass=sum(C[:b+1])
    bits=48
    unit=2**bits
    def ceildiv(a,b):
        return (a+b-1)//b
    def bound(a,b):
        return min(unit,ceildiv(unit*a,2**b))
    T=[ceildiv(sum(C[w]*2**(r*w) for w in range(b+1))*256**(r+1),
               2**(n+r*b)) for r in range(n+1)]
    # D[j][d] is the sum over partitions of j labeled leaves into d nonempty blocks.
    D=[[1]]+[[0]*(j+1) for j in range(1,n+1)]
    for j in range(1,n+1):
        for d in range(1,j+1):
            D[j][d]=sum(comb(j-1,r-1)*T[r]*D[j-r][d-1] for r in range(1,j-d+2))
    bad=bound(2*n*(n+1),n)
    for h in range(n):
        centers=n-h
        parents=C[h]*sum(perm(centers,d)*D[h][d]*T[0]**(centers-d)
                         for d in range(min(h,centers)+1))
        for t in range(h+1):
            rectangle=bound(C[h]*C[t]*mass**(n-t),h*t+n*(n-t))
            if rectangle<=1:
                # It is possible for the other bound to vanish. Rounding upward is safe.
                bad+=(1+(h!=t))*rectangle
                continue
            accumulated=0
            for l in range(t,n+1):
                if not counts[l][t]:continue
                grouped=bound(parents*counts[l][t],8*n+h*(n-b))
                if grouped<=1:
                    accumulated+=grouped
                else:
                    parts=0
                    for k in range(h,n+1):
                        if k+l==0 or not counts[k][h]:continue
                        m=max(0,max(0,n-4*h)*max(0,n-4*t)-(n-k)*(n-l))
                        g1=max(0,n-l-t)*bool(k)
                        g2=max(0,n-k-h)*bool(l)
                        stripe=sum(g*(128 if moved==2 and defect==0 else 53)
                                   for g,moved,defect in ((g1,k,h),(g2,l,t)))//128
                        e=max(stripe,19*m//128+h*(n-b)+t*max(0,n-b-2*h))
                        parts+=bound(counts[k][h]*counts[l][t],e)
                        if parts>=grouped:break
                    accumulated+=min(parts,grouped)
                if accumulated>=rectangle:break
            bad+=(1+(h!=t))*min(accumulated,rectangle)
    low=unit*mass**(2*n)//(2**(2*n*n))
    print(n,b,low,bad,low-bad)
    assert low>bad

if __name__=='__main__':
    audit()


"""Integer class-sum certificate for a single N,b. Uses only the Python standard library."""
from math import comb
from sys import argv

def certify(n,b):
    assert n>=8 and 8<=b<=n
    choose = [comb(n,i) for i in range(n+1)]
    F=[[0]*(n+1) for _ in range(n+1)]
    for h in range(n):
        raw={}
        for k in range(h,n+1):
            raw[k]=comb(k,h)*sum((-1)**j*comb(k-h,j)*(n-h-j)**k
                                  for j in range(k-h+1))
            F[h][k]=choose[k]*sum((-1)**(k-i)*comb(k,i)*raw[i] for i in range(h,k+1))
        assert min(F[h])>=0
    assert sum(map(sum,F))==n**n
    scale=1<<48
    def upper(a,p):
        if p<=48:
            return min(scale,a<<(48-p))
        return min(scale,-((-a)>>(p-48)))
    p=sum(choose[:b+1])
    lower=(scale*p**(2*n))>>(2*n*n)
    bad=upper(2*n*(n+1),n)
    # Coefficients of the scaled truncated moments (8 bits per leaf).
    # Each center has an additional eight fixed-point fractional bits.
    moments=[-((-256*p)>>n)]+[-((-sum(choose[w] << (r*w) for w in range(b+1))) >> (n+b*r-8*r-8))
                 if n+b*r>=8*r+8 else 0 for r in range(1,n+1)]
    powers=[1]+[0]*n
    parents=[0]*(n+1)
    for size in range(1,n+1):
        powers=[sum(comb(j,r)*moments[r]*powers[j-r] for r in range(j+1))
                for j in range(n-size+1)]
        parents[n-size]=choose[n-size]*powers[n-size]
    one=sum(comb(n-1,w) for w in range(b))
    row_weight=sum(choose[w]*one**w*(p-one)**(n-w) for w in range(b+1))
    row_cap=-((-(row_weight<<24))//(p**n))
    powers_outside=[p**(n-t) for t in range(n)]
    for h in range(n):
        parent=parents[h]
        for t in range(h+1):
            rect=upper(choose[h]*choose[t]*powers_outside[t]*row_cap**(n-h),h*t+n*(n-t)+24*(n-h))
            subtotal=0
            for l,vcount in enumerate(F[t]):
                if not vcount or subtotal>=rect:continue
                compressed=upper(parent*vcount,h*(n-b)+8*n)
                if compressed<=1:
                    subtotal+=compressed
                    continue
                cost=h*(n-b)+t*max(n-b-2*h,0)
                total=0
                for k,ucount in enumerate(F[h]):
                    if not ucount or k+l==0:continue
                    m=max(0,max(n-3*h,0)*max(n-3*t,0)-(n-k)*(n-l))
                    # Tests on support(u) x clean columns, and its disjoint transpose.
                    first=max(0,n-l-t) if k else 0
                    second=max(0,n-k-h) if l else 0
                    strong=(first if k==2 and h==0 else 0)+(second if l==2 and t==0 else 0)
                    stripe=strong+53*(first+second-strong)//128
                    tests=19*m
                    for rows,cols,r_extra,c_extra in [
                        (n-2*h,n-2*t,h,t),(n-3*h,n-2*t,0,t),(n-2*h,n-3*t,h,0)]:
                        if min(rows,cols)<=0:continue
                        q=rows*cols-min(rows,n-k)*min(cols,n-l)
                        extra=r_extra*cols+c_extra*rows
                        tests=max(tests,19*q-10*extra,14*q-5*extra,8*q-2*extra)
                    total+=upper(ucount*vcount,max(cost+tests//128,stripe))
                    if total>=compressed:break
                subtotal+=min(total,compressed)
            bad+=(1 if h==t else 2)*min(subtotal,rect)
    print(n,b,lower,bad,lower-bad,flush=True)
    return lower>bad

if __name__=='__main__':
    if not certify(*map(int,argv[1:] or ['82','48'])):
        raise SystemExit(1)









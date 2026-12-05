"""Integer probability bounds for iid Bernoulli(a/d) cells; no matrix enumeration."""
from math import comb
from functools import lru_cache
from sys import argv
from fractions import Fraction

PREC = 152
S = 1 << PREC
L = 2048

def up(x,y):
    return (x+y-1)//y

def scaled(num,bits):
    if bits<=PREC:
        return min(S,num<<(PREC-bits))
    return min(S,up(num,1<<(bits-PREC)))

def units(x,y,root=1):
    # floor(-L log2(x/y)/root); all comparisons are integers.
    p,q=x**L,y**L
    v=q.bit_length()-p.bit_length()
    return (v-(p<<v>q))//root

@lru_cache(None)
def remainder(r):
    # Upper dyadic (24 bits) for 2**(-r/L) by integer bisection.
    lo,hi=0,1<<24
    lim=1<<(24*L-r)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**L>=lim: hi=m
        else: lo=m
    return hi

def scaled_cost(x,c):
    k,r=divmod(c,L)
    return scaled(x*remainder(r),k+24)

def certify(n,b,a=1,d=2):
    z=d-a
    assert 0<a<d and 8<=b<n
    C=[comb(n,i) for i in range(n+1)]
    @lru_cache(None)
    def hits(m,v,q):
        if q<0 or q>min(m,v):return 0
        if q==0:return v**m
        return (v-q)*hits(m-1,v,q)+q*hits(m-1,v,q-1)
    F=[[0]*(n+1) for _ in range(n)]
    for h in range(n):
        old=[]
        for k in range(n+1):
            raw=comb(k,h)*hits(k,n-h,k-h) if k>=h else 0
            old.append(raw-sum(comb(k,i)*old[i] for i in range(k)))
            F[h][k]=C[k]*old[-1]
    assert sum(map(sum,F))==n**n
    mass=[C[w]*a**w*z**(n-w) for w in range(b+1)]
    den=d**n
    B=sum(mass)
    lower=S*B**(2*n)//den**(2*n)
    bad=up(S*2*n*(z**n+n*a*z**(n-1))*B**(n-1),den**n)
    @lru_cache(None)
    def parent_weights(pairs):
        # Merge pairs in a balanced rank relaxation; count by input and image weight.
        joint = [[0]*(b+1) for _ in range(b+1)]
        for both in range(pairs+1):
            for one in range(pairs-both+1):
                paired=2*both+one
                choices=comb(pairs,both)*comb(pairs-both,one)*2**one
                for singles in range(min(b-paired,n-2*pairs)+1):
                    w=paired+singles
                    joint[w][w-both]+=choices*comb(n-2*pairs,singles)
        img=[sum(joint[w][i]*a**w*z**(n-w) for w in range(b+1)) for i in range(b+1)]
        assert sum(img)==B
        T=[up((1<<(16*(r+1)))*sum(img[i]*z**(r*(b-i))*d**(r*i) for i in range(b+1)),den*d**(r*b)) for r in range(n+1)]
        # Partitions of labeled leaves into unlabelled nonempty center classes.
        D=[[1]]+[[0]*(m+1) for m in range(1,n+1)]
        for m in range(1,n+1):
            for k in range(1,m+1):
                D[m][k]=sum(comb(m-1,r-1)*T[r]*D[m-r][k-1]
                            for r in range(1,m-k+2))
        from math import perm
        parents=[C[h]*sum(perm(n-h,k)*D[h][k]*T[0]**(n-h-k)
                 for k in range(min(h,n-h)+1)) for h in range(n+1)]
        return parents
    hit=sum(w*mass[w] for w in range(b+1))//n
    assert hit*n==sum(w*mass[w] for w in range(b+1))
    cap=up(S*sum(C[w]*hit**w*(B-hit)**(n-w) for w in range(b+1)),B**n)
    pcap=up(S*B,den)
    zero=units(z,d)
    swap=units(d*d-2*a*z,d*d)
    loss=min(Fraction(a*z,d*d),Fraction(2*a*z*z,d**3))
    clean=units(loss.denominator-loss.numerator,loss.denominator)
    c=[units(d**(4+e)-(2*a*d-a*a)*z**(2+e),d**(4+e),2) for e in range(5)]
    # Supporting affine minorants of the convex exact cost, from successive integers.
    # Use floor on intercept, ceil on magnitude of slope.
    lines=[(c[i]+i*(c[i]-c[i+1]+1),c[i]-c[i+1]+1,i) for i in range(4)]
    # Safer integral line valid for every integer e: verify all e before it turns nonpositive.
    lines=[(min(c[j]+s*j for j in range(5)),s) for _,s,_ in lines]
    lines=[(min(A,5*s),s) for A,s in lines]
    def binmass(length,cut):
        return sum(comb(length,w)*a**w*z**(length-w) for w in range(min(cut,length)+1))

    @lru_cache(None)
    def weightcap(length):
        return up(S*binmass(length,b),d**length)

    @lru_cache(None)
    def outside_row(t):
        return up(S*sum(comb(n-t,w)*hit**w*(B-hit)**(n-t-w) for w in range(min(n-t,b)+1)),B**(n-t))

    @lru_cache(None)
    def untouched(rows,cols):
        if rows==0 or cols==0:return S
        # Keep every column cap, then intersect the row caps by negative association.
        total=binmass(rows,b)
        one=0 if rows==0 else a*binmass(rows-1,b-1)
        rc=sum(comb(cols,w)*one**w*(total-one)**(cols-w) for w in range(min(cols,b)+1))
        return up(S*total**cols*up(S*rc,total**cols)**rows,d**(rows*cols)*S**rows)

    block_cost=[0]+[units(d**(r+1)-a*z**r,d**(r+1)) for r in range(1,n+1)]
    def forced_block(h,e,j):
        if not e or not j:return 0
        q,r=divmod(h,e)
        return j*((e-r)*block_cost[q]+(r*block_cost[q+1] if r else 0))

    @lru_cache(None)
    def smooth(r,s,x,y):
        ar,br=divmod(x,r)
        ac,bc=divmod(y,s)
        return sum(m*n0*(c[i+j] if i+j<len(c) else 0)
                   for i,m in ((ar,r-br),(ar+1,br))
                   for j,n0 in ((ac,s-bc),(ac+1,bc)))

    @lru_cache(None)
    def two_ranks(h,e):
        old=[0]*(n+1)
        for k in range(h+e,n+1):
            raw=comb(k,h)*comb(k-h,e)*hits(k-h,n-h-e,k-h-e)*hits(h,n-h,e)
            old[k]=raw-sum(comb(k,i)*old[i] for i in range(h+e,k))
        return [C[k]*old[k] for k in range(n+1)]

    @lru_cache(None)
    def levels(h,k):
        if h==0:return [(0,F[0][k])]
        # Keep upper bins exactly. Pool the rest at the largest remaining defect.
        first=max(1,h-7)
        bins=[(e,two_ranks(h,e)[k]) for e in range(first,h+1)]
        bins.append((first-1,F[h][k]-sum(x for _,x in bins)))
        assert all(x>=0 for _,x in bins)
        return [(e,x) for e,x in bins if x]

    for h in range(n):
        for t in range(h+1):
            rect_num=C[h]*C[t]*pcap**(n-t)*weightcap(n-h)**t*cap**(n-h)*outside_row(t)**h
            rect=min(S,up(rect_num*z**(h*t),S**(2*n-1)*d**(h*t)))
            subtotal=0
            for l,v in enumerate(F[t]):
                if not v or subtotal>=rect:continue
                comp=scaled_cost(parent_weights(min(t,10,n//2))[h]*v,16*n*L+h*(n-b)*zero)
                if comp<=1:
                    subtotal+=comp
                    continue
                fixed=zero*(h*(n-b)+t*max(0,n-b-2*h))
                parts=0
                for k,u in enumerate(F[h]):
                    if not u or k+l==0:continue
                    stripe=(max(0,n-l-t)*(swap if k==2 and h==0 else clean) if k else 0)+(max(0,n-k-h)*(swap if l==2 and t==0 else clean) if l else 0)
                    r0=max(0,n-k-h)
                    c0=max(0,n-l-t)
                    stripcap=untouched(n-min(4,k+h),n-min(4,l+t))
                    stripe_upper=scaled_cost(u*v*stripcap,PREC*L+stripe)
                    cap_rect=untouched(r0,c0)
                    def term(e,j,maps,additional=0):
                        test=0
                        for r,s,x,y in [(n-h-e,n-t-j,h,t),(n-2*h-e,n-t-j,0,t),(n-h-e,n-2*t-j,h,0),(n-2*h-e,n-2*t-j,0,0)]:
                            if min(r,s)<=0:continue
                            active=r*s-min(r,n-k)*min(s,n-l)
                            extra=x*s+y*r
                            test=max(test,smooth(r,s,x,y)-(c[0]+1)*(r*s-active),max(A*active-delta*extra for A,delta in lines))
                        return scaled_cost(maps*cap_rect,PREC*L+fixed+test+additional)
                    tight=min(stripe_upper,term(h,t,u*v))
                    if tight>max(1,lower>>24) and h+t>0:
                        refined=sum(term(e,j,nu*nv,forced_block(h,e if e>=max(1,h-7) else 0,j if j>=max(1,t-7) else 0)) for e,nu in levels(h,k) for j,nv in levels(t,l))
                        tight=min(tight,refined)
                    parts+=tight
                    if parts>=comp:break
                subtotal+=min(parts,comp)
            bad+=(1+(h!=t))*min(subtotal,rect)
    print(n,b,a,d,lower,bad,lower-bad,flush=True)
    return lower,bad

if __name__=='__main__':
    certify(*map(int,argv[1:]))

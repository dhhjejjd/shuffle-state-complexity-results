import json,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
raw=(root/'candidate70.txt').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='320ace80bac7b35f668dba074990dde8b0b2e96250a55c3168bd6eee18190ddd'
K=raw.decode().splitlines()
p,w,ps=json.loads((root/'certificate.json').read_text())
assert len(set(p))==len(p) and all(0<=i<70 for i in p)
N=range(70)
def mask(rows):return [sum((K[i][j]=='1')<<h for h,i in enumerate(rows)) for j in N]
U,V=mask(p[1:]),mask(p[:-1])
assert all(u&~v for u in U for v in V)
mid,pr,nx=map(mask,(p[1:-1],p[:-2],p[2:]))
T={(b,j,k) for j in N for b in N for k in N if (b==j)==(j==k) and not mid[j]&~(pr[k]|nx[b])}
while True:
    E={(b,j) for b,j,k in T}&{(j,k) for b,j,k in T}
    R={(b,j,k) for b,j,k in T if (b,j) in E and (j,k) in E}
    if R==T:break
    T=R
match={}
def aug(b,seen):
    for j in N:
        if (b,j) in E and j not in seen:
            seen.add(j)
            if j not in match or aug(match[j],seen):match[j]=b;return True
    return False
assert all(aug(b,set()) for b in N)
P={(b,j):v for b,j,v in ps}
assert all(type(z)==int for z in w+[v for _,_,v in ps]) and len(w)==70
assert all(w[j]<=P[j,k]-P[b,j] for b,j,k in T) and sum(w)>0
print(len(p)-1,len(E),len(T),len(match),sum(w))
cycles,x,D=json.loads((root/'fractional.json').read_text())
assert cycles==[p+sorted(set(N)-set(p))]
c=cycles[0];f=dict(zip(c,c[1:]+c[:1]));inv={j:i for i,j in f.items()}
assert len(x)==70 and all(len(r)==70 and sum(r)==D and all(type(v)==int and v>=0 for v in r) for r in x)
total=[]
for i in N:
    for j in N:
        if K[i][j]=='1':
            arcs={(j,k) for k in N if K[inv[i]][k]=='1'}|{(b,j) for b in N if K[f[i]][b]=='1'}
            total.append(sum(x[a][b] for a,b in arcs))
assert len(total)==2310 and min(total)==1070959 and D==1000000
print('fractional cover',len(total),min(total),D)

from itertools import combinations
from collections import Counter
bits=[1<<i for i in range(6)]
pairs=[a|b for a,b in combinations(bits,2)]
tris=[a|b|c for a,b,c in combinations(bits,3)]
def cyclic(P):
 par=list(range(6))
 def root(i):
  while par[i]!=i:i=par[i]
  return i
 for e in P:
  a,b=[root(i) for i in range(6) if e&bits[i]]
  if a==b:return True
  par[a]=b
 return False
def screen(C,P,T):
 if any(sum(not (x&b) for x in T)>=5 for b in bits):return 'five'
 used=set(P)
 for x,y in combinations(C,2):
  key=x^y
  if x.bit_count()==y.bit_count() and key.bit_count()==2:
   if key in used:return 'swap'
   used.add(key)
 for x,y,z in combinations(C,3):
  if (x|y)==(x|z)==(y|z) and x&y and y&z and z&x:return 'intersection'
 for s in bits:
  if cyclic([x^s for x in T if x&s]):return 'cone'
 return None
for h,qs,ps in [(0,[0],range(2,6)),(1,[15],range(1,4))]:
 stats=Counter()
 for Q in qs:
  for p in ps:
   for P in combinations([x for x in pairs if not Q or x&Q!=x],p):
    if cyclic(P):continue
    D=[x for x in tris if all(x&e!=e for e in P) and (not Q or x&Q!=x)]
    for T in combinations(D,9-p-h):
     check=screen(P+T+((Q,) if Q else ()),P,T)
     if not check: raise ValueError((P,T,Q))
     stats[check]+=1
 print(h,sum(stats.values()),stats)

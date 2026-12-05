from pathlib import Path
import hashlib,json,math
home=Path(__file__).resolve().parent
raw=(home/'candidate70.txt').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='320ace80bac7b35f668dba074990dde8b0b2e96250a55c3168bd6eee18190ddd'
K=raw.decode().splitlines();N=range(70)
center,D,order=json.loads((home/'box.json').read_text())
assert sorted(order)==list(N) and len(D)==70
assert all(D[a]>>b&1 for a,b in zip(order,order[1:]+order[:1]))
assert all(0<v<1<<70 for v in D)
def join(xs):
    t=0
    for x in xs:t|=x
    return t
R=[sum((c=='1')<<j for j,c in enumerate(r)) for r in K]
I=[join(R[a] for a in N if D[a]>>i&1) for i in N]
O=[join(R[d] for d in N if D[i]>>d&1) for i in N]
assert all(any(K[i][j]=='1' and not(I[i]>>k&1) for i in N) for j in N for k in N)
assert all(any(K[i][center]=='1' and not(I[i]>>k&1) and not(O[i]>>b&1) for i in N) for b in N for k in N)
print('center, size, singleton domains:',center,math.prod(v.bit_count() for v in D),[i for i in N if D[i].bit_count()==1])
data='\n'.join('def '+n+' : Array Nat := #['+','.join(map(str,v))+']' for n,v in [('dom',D),('rows',R),('inc',I),('out',O)])+'\ndef center : L := '+str(center)
source=(home/'box-template.txt').read_text(encoding='utf-8-sig').replace('-- DATA',data)
import sys
if '--generate' in sys.argv:(home/'DomainBox.lean').write_text(source,encoding='utf8')
else:assert (home/'DomainBox.lean').read_text(encoding='utf8')==source

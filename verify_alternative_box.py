from pathlib import Path
import hashlib, json, math
P = Path(__file__).resolve().parent
def require(ok):
    if not ok:
        raise ValueError("the supplied finite certificate failed its independent check")
target = (P/'candidate70.txt').read_bytes()
require(hashlib.sha256(target).hexdigest() == '320ace80bac7b35f668dba074990dde8b0b2e96250a55c3168bd6eee18190ddd')
matrix = target.decode().splitlines()
N = range(70)
p,D,_ = json.loads((P/'box.json').read_text())
c,E,order = json.loads((P/'alternative-box.json').read_text())
require(c == p == 45 and len(D)==len(E)==70)
rows = [{j for j in N if matrix[i][j]=='1'} for i in N]
targets = [{j for j in N if (E[i]>>j)&1} for i in N]
inc = [set().union(*(rows[a] for a in N if i in targets[a])) for i in N]
out = [set().union(*(rows[d] for d in targets[i])) for i in N]
require(sorted(order)==list(N))
require(all(b in targets[a] for a,b in zip(order,order[1:]+order[:1])))
require(all(targets))
require(all(any(j in rows[i] and k not in inc[i] for i in N) for j in N for k in N))
require(all(any(c in rows[i] and k not in inc[i] and b not in out[i] for i in N) for b in N for k in N))
old=math.prod(x.bit_count() for x in D)
new=math.prod(x.bit_count() for x in E)
shared=math.prod((x&y).bit_count() for x,y in zip(D,E))
print("old",old,"new",new,"shared",shared,"new only",new-shared,"union",old+new-shared)
print("minimum row size",min(map(len,targets)), "changed rows",sum(x!=y for x,y in zip(D,E)))
def bits(S): return sum(1<<i for i in S)
data = '\n'.join('def '+n+' : Array Nat := #['+','.join(map(str,v))+']'
        for n,v in [('dom',E),('rows',list(map(bits,rows))),('inc',list(map(bits,inc))),('out',list(map(bits,out)))])
data += '\ndef center : L := '+str(c)
source = (P/'box-template.txt').read_text().replace('DomainBox','ExtendedDomainBox').replace('-- DATA',data)
import sys
p = P/'ExtendedDomainBox.lean'
if '--generate' in sys.argv: p.write_text(source)
else: require(p.read_text() == source)

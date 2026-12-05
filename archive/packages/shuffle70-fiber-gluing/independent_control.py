"""A separate adversarial control, not candidate70. All block claims are checked by substitution."""
from hashlib import sha256
from pathlib import Path
F=(2,4,3,2,3)
G=(1,0,1,0,2)
blocks2=((3,5,12,18,24),(3,6,9,24,20),(3,6,12,24,17),(5,6,24,10,17),
         (6,3,17,24,12),(6,3,20,24,9),(6,5,17,10,24))
blocks3=((7,7,25,26,28),(7,7,28,26,25))
def direct_image(pre,f,g):
    return {(f[i],j) for i,j in pre}|{(i,g[j]) for i,j in pre}
def block(library,a,b):
    digest=sha256(f"fiber-control-{a}-{b}".encode()).digest()
    return library[int.from_bytes(digest,'big')%len(library)]
def make():
    K=set();P=set()
    for a in range(14):
        for b in range(14):
            lib=blocks3 if (b-a)%14<5 else blocks2
            rows=block(lib,a,b)
            k={(i,j) for i in range(5) for j in range(5) if rows[i]>>j&1}
            p={(i,j) for i in range(5) for j in range(5) if (F[i],j) in k and (i,G[j]) in k}
            assert direct_image(p,F,G)==k
            K.update((5*a+i,5*b+j) for i,j in k);P.update((5*a+i,5*b+j) for i,j in p)
    f=[5*(i//5)+F[i%5] for i in range(70)]
    g=[5*(j//5)+G[j%5] for j in range(70)]
    assert direct_image(P,f,g)==K
    R=[{j for j in range(70) if (i,j) in K} for i in range(70)]
    C=[{i for i in range(70) if (i,j) in K} for j in range(70)]
    assert all(len(s)==33 for s in R+C)
    counts=[len({tuple(sorted(len(x&y) for y in axis)) for x in axis}) for axis in (R,C)]
    assert counts==[70,70]
    print('different row/column Gram signatures:',*counts)
    print('overlap before / after:',len(R[f[0]]&R[f[1]]),len(R[0]&R[1]))
    assert len(R[f[0]]&R[f[1]])<len(R[0]&R[1])
    owner={}
    def match(i,seen):
        for j in sorted(R[i]-R[(i+1)%70]):
            if j in seen:continue
            seen.add(j)
            if j not in owner or match(owner[j],seen):
                owner[j]=i;return True
        return False
    assert all(match(i,set()) for i in range(70))
    # Old column j is relabeled owner[j]. Conjugate G by the same bijection.
    final={(i,owner[j]) for i,j in K};pre={(i,owner[j]) for i,j in P}
    perm_g={owner[j]:owner[g[j]] for j in range(70)}
    assert direct_image(pre,f,perm_g)==final
    assert all((i,i) in final and ((i+1)%70,i) not in final for i in range(70))
    return R,C
if __name__=='__main__':
    make()

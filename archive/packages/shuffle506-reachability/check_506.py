"""Recheck the published target, the 579-letter word and the four root certificates.
Optional: python check_506.py --root ROW COLUMN [--save-word new.json]
Only the Python standard library is needed.
"""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
N = 506

def require(p, explanation):
    if not p:
        raise ValueError(explanation)

def target():
    lines = (HERE / "target.txt").read_text("ascii").splitlines()
    require(len(lines) == N and all(len(r) == N and set(r) <= {"0", "1"} for r in lines),
            "Invalid bitmap")
    actual = {(i,j) for i,r in enumerate(lines) for j,b in enumerate(r) if b == "1"}
    edges = {(i,j) for i in range(6) for j in range(6)}
    for i in range(500):
        r = 6+i
        edges.update([(r,r), (r,6+(i-1)%500)])
        if i==0: a=5
        elif i%2: a=0 if i<=497 else None
        elif i<=242: a=1
        elif i<=356: a=2
        elif i<=406: a=3
        elif i<=424: a=4
        else: a=None
        if a is not None:
            edges.update([(r,a),(a,r)])
    require(edges == actual, "Bitmap differs from the cycle-and-anchors construction")
    return actual

def mapping(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs) and
            all(type(x) is int and 0<=x<N for p in pairs for x in p),
            "Invalid override or repeated domain")
    return d

def move(S,f,g):
    return {(f.get(i,i),j) for i,j in S} | {(i,g.get(j,j)) for i,j in S}

def run(word, root):
    state = {root}
    for f,g in word:
        state = move(state,mapping(f),mapping(g))
    return state

def safe(K,f,g):
    byrow = [set() for _ in range(N)]
    for i,j in K:
        byrow[i].add(j)
    return {(i,j) for i in range(N) for j in byrow[f.get(i,i)] if g.get(j,j) in byrow[i]}

def local_cert(K,name):
    d=json.loads((HERE/name).read_text())
    f,g=mapping(d["row"]),mapping(d["column"])
    S=(K-set(map(tuple,d["remove"]))) | set(map(tuple,d["add"]))
    require(move(S,f,g)==K,"Local last-letter certificate failed")
    return len(S)

def peel(K,ops,root=None):
    rows,cols=[set() for _ in range(N)],[set() for _ in range(N)]
    for i,j in K:
        rows[i].add(j)
        cols[j].add(i)
    names=[list(range(N)),list(range(N))]
    reverse_steps=[]
    for side,i,a in ops:
        require(side in (0,1) and 0<=i<N and 0<=a<N and i!=a, "Bad reduction label")
        axis,other=(rows,cols) if side==0 else (cols,rows)
        require(bool(axis[i]) and axis[i]<=axis[a],"Copy hypothesis violated")
        if root is not None and axis[i]==axis[a] and names[side][a]==root[side]:
            names[side][i],names[side][a]=names[side][a],names[side][i]
        w=[[],[]]
        w[side]=[(names[side][i],names[side][a])]
        reverse_steps.append(w)
        axis[a].difference_update(axis[i])
        for j in axis[i]:
            other[j].remove(a)
    require(all(len(z)<=1 for z in rows+cols),"Residual set is not a matching")
    match={names[0][i]:names[1][j] for i,S in enumerate(rows) for j in S}
    if root is not None:
        require(root[0] in match and root[1] in match.values(),"Root lost in reduction")
    return match,reverse_steps

def matching_word(match,root):
    r0,c0=root
    rlabels=[r0]+sorted(match.keys()-{r0})
    clabels=[c0]+sorted(set(match.values())-{c0})
    cur={r0:c0};word=[]
    while len(cur)<len(match):
        size=len(cur)
        old=list(sorted(cur.items()))[:min(size,len(match)-size)]
        f=[];g=[]
        for i,(r,c) in enumerate(old):
            nr,nc=rlabels[size+i],clabels[size+i]
            f.append([r,nr]);g.append([c,nc])
            cur[r]=nc;cur[nr]=c
        word.append([f,g])
    dest={c:r for r,c in match.items()}
    word.append([[[r,dest[c]] for r,c in cur.items() if r!=dest[c]],
                 [[c,match[r]] for r,c in cur.items() if c!=match[r]]])
    return word

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root",nargs=2,type=int)
    parser.add_argument("--save-word",type=Path)
    args=parser.parse_args()
    K=target()
    word=json.loads((HERE/"word.json").read_text())
    require(run(word,(0,0))==K,"Forward word has wrong output")
    print("Fixed-root word:",len(word),"letters,",len(K),"cells")
    for file in ["small-last.json","rank-one-last.json"]:
        print(file,"predecessor:",local_cert(K,file),"cells")
    root=tuple(args.root) if args.root is not None else None
    require(root is None or all(0<=a<N for a in root),"Root is out of range")
    uncovered={(i,j) for i in range(N) for j in range(N)}
    specific=None
    for num,d in enumerate(json.loads((HERE/"initial-support.json").read_text()),1):
        f,g=mapping(d["f"]),mapping(d["g"])
        A=safe(K,f,g)
        require(move(A,f,g)==K,"Family member has an incorrect final image")
        R,C={i for i,j in A},{j for i,j in A}
        M,_=peel(A,d["peel"])
        uncovered={(i,j) for i,j in uncovered if i not in R or j not in C}
        print("Family",num,":",len(A),"predecessor cells,",len(M),"matched pairs;",
              len(uncovered),"roots still uncovered")
        if root and specific is None and root[0] in R and root[1] in C:
            M,steps=peel(A,d["peel"],root)
            specific=matching_word(M,root)+steps[::-1]+[[d["f"],d["g"]]]
            require(run(specific,root)==K,"Generated root-specific word is incorrect")
    require(not uncovered,"Family does not cover all roots")
    if root:
        require(specific is not None,"No word for root")
        print("Verified root-specific word:",root,len(specific),"letters")
    if args.save_word is not None:
        require(specific is not None,"--save-word needs --root")
        with args.save_word.open("x",encoding="utf-8") as fp:
            json.dump(specific,fp,separators=(",",":"))
            fp.write("\n")

if __name__=="__main__":
    main()

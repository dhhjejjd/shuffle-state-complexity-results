"""Exact fold search: enumerate fold maps, decide the predecessor by SAT."""
import ctypes as ct
import json
import os
from pathlib import Path
from itertools import combinations
import sys

def library():
    lib = ct.CDLL(os.environ['Z3_LIBRARY'])
    for name, args, result in [
        ('Z3_mk_config',[],ct.c_void_p),('Z3_mk_context',[ct.c_void_p],ct.c_void_p),
        ('Z3_del_context',[ct.c_void_p],None),('Z3_del_config',[ct.c_void_p],None),
        ('Z3_eval_smtlib2_string',[ct.c_void_p,ct.c_char_p],ct.c_char_p)]:
        fn=getattr(lib,name)
        fn.argtypes=args
        fn.restype=result
    return lib

def solve(C,a,b,lib):
    n=len(C)
    rows=range(6)
    cols=range(n)
    f=[b if i==a else i for i in rows]
    if sum(c>>a&1 for c in C)>sum(c>>b&1 for c in C):
        return
    cnf=[]
    def array(op,terms):
        terms=list(terms)
        return '('+op+' '+' '.join(terms)+')' if terms else 'false'
    def require(expr):
        cnf.append('(assert '+expr+')')
    def symbol(name):
        cnf.append('(declare-const '+name+' Bool)')
        return name
    G=[[symbol(f'g{j}_{k}') for k in cols] for j in cols]
    S={(i,j):symbol(f'p{i}_{j}') for j in cols for i in rows if C[j]>>f[i]&1}
    for j in cols:
        require(array('or',G[j]))
        require(array('(_ at-most 1)',G[j]))
        require(array('or',(v for (i,k),v in S.items() if k==j)))
    for i in rows:
        require(array('or',(v for (r,k),v in S.items() if r==i)))
    for (i,j),p in S.items():
        require('(=> '+p+' '+array('or',(G[j][k] for k in cols if C[k]>>i&1))+')')
    for j in cols:
        for i in rows:
            if C[j]>>i&1:
                sources=[v for (r,k),v in S.items() if k==j and f[r]==i]
                sources += ['(and '+S[i,k]+' '+G[k][j]+')' for k in cols if (i,k) in S]
                require(array('or',sources))
    bound=sum(c.bit_count() for c in C)-1
    require(array(f'(_ at-most {bound})',S.values()))
    cfg=lib.Z3_mk_config()
    ctx=lib.Z3_mk_context(cfg)
    try:
        def run(cmd):
            return lib.Z3_eval_smtlib2_string(ctx,cmd.encode()).decode().strip()
        ans=run('\n'.join(cnf+['(check-sat)']))
        if ans=='unsat': return
        if ans!='sat': raise RuntimeError(ans)
        variables=list(S.values())+sum(G,[])
        import re
        true=set(re.findall(r'\((\w+) true\)',run('(get-value ('+' '.join(variables)+'))')))
        P=[sum(1<<i for i in rows if S.get((i,j)) in true) for j in cols]
        g=[next(k for k in cols if G[j][k] in true) for j in cols]
        return dict(C=C,S=P,f=f,g=g)
    finally:
        lib.Z3_del_context(ctx)
        lib.Z3_del_config(cfg)

if __name__=='__main__':
    lib=library()
    records=[json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
    targets=[r['C'] for r in records if len(set(r['f']))==6]
    with open(sys.argv[2],'w') as out:
        for index,C in enumerate(targets):
            found=None
            for a in range(6):
                for b in range(6):
                    if a!=b:
                        found=solve(C,a,b,lib)
                        if found: break
                if found: break
            out.write(json.dumps(found or dict(C=C,unsat=True))+'\n')
            out.flush()
            print(index+1,bool(found),flush=True)

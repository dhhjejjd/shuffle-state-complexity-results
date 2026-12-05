"""Small direct automaton checks, plus optional fault injection into the compiled verifier."""
from collections import deque
from itertools import product
from pathlib import Path
from uuid import uuid4
import subprocess,sys

def step(state,f,g):
    return {(f[i],j) for i,j in state}|{(i,g[j]) for i,j in state}

def check_model(m,n):
    # Test the two-letter distinguisher on every singleton; the transition preserves unions.
    for i,j in product(range(m),range(n)):
        first=([int(r==i) for r in range(m)],[(j+1)%n]*n)
        second=([0]*m,[int(c==j) for c in range(n)])
        for r,c in product(range(m),range(n)):
            end=step(step({(r,c)},*first),*second)
            if ((1,1) in end)!=((i,j)==(r,c)):raise ValueError('distinguisher failed')
    inclusion=2**(m*n)-2**((m-1)*n)-2**(m*(n-1))+2**((m-1)*(n-1))
    closed=2**(m*n-1)+(2**(m-1)-1)*(2**(n-1)-1)*2**((m-1)*(n-1))
    if inclusion!=closed:raise ValueError('upper-bound arithmetic')
    print(m,n,'legal states',closed,'singleton tests',(m*n)**2)

def bfs():
    functions=list(product(range(3),repeat=3))
    words=[(f,g) for f in functions for g in functions]
    start=frozenset({(0,0)})
    seen={start};todo=deque([start])
    while todo:
        s=todo.popleft()
        for f,g in words:
            t=frozenset(step(s,f,g))
            if t not in seen:seen.add(t);todo.append(t)
    legal={frozenset((i,j) for i,j in product(range(3),repeat=2) if mask>>(3*i+j)&1)
           for mask in range(512) if mask&7 and mask&73}
    if seen!=legal:raise ValueError('direct BFS disagrees')
    print('3x3 direct BFS matches all',len(seen),'states')

def inject(exe):
    source=(Path(__file__).parent/'predecessors.bin').read_bytes()
    record=source[-33:]
    if record[:2]!=bytes([8,7]):raise ValueError('wrong final record')
    nondecreasing=bytearray(record);nondecreasing[10:18]=record[2:10]
    wrong=bytearray(record);wrong[18:26]=bytes(8)
    prefix=source[:-33]
    filename=Path(__file__).parent/('fault-'+uuid4().hex+'.bin')
    try:
        for label,data in [('wrong image',prefix+wrong),('nondecreasing',prefix+nondecreasing),
                           ('duplicate orbit',source+record),('missing orbit',prefix)]:
            filename.write_bytes(data)
            result=subprocess.run([exe,str(filename)],capture_output=True,text=True)
            if result.returncode==0 or 'REJECT:' not in result.stderr:raise ValueError(label)
            print(label,result.stderr.strip(),flush=True)
    finally:
        filename.unlink(missing_ok=True)

if __name__=='__main__':
    bfs()
    for dims in [(7,7),(7,8),(8,7)]:check_model(*dims)
    C=[3,5,9,18,20,36,72,96];S=[2,1,8,16,5,1,64,32]
    def decode(cols):
        return {(i,j) for j,v in enumerate(cols) for i in range(7) if v>>i&1}
    if step(decode(S),[2,1,2,3,4,5,6],[3,2,6,4,1,0,7,5])!=decode(C):
        raise ValueError('explicit example')
    if len(sys.argv)>1:inject(str(Path(sys.argv[1]).resolve()))

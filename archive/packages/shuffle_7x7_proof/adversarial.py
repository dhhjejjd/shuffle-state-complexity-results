"""Exhaustively replay the old sparse algorithm on 4x4 and test certificate rejection."""
from itertools import combinations,product
from pathlib import Path
import json
from sparse_previous import construct,replay,projections
from check import check_step,elementary

def expect_rejection(T,P,f,g):
    try:check_step(T,P,f,g)
    except ValueError:return
    raise ValueError('invalid witness was accepted')

def main():
    root=Path(__file__).parent
    record=next(json.loads(line) for line in (root/'predecessors.jsonl').open()
                if len(json.loads(line)[0])==7)
    T,P,f,g=record
    check_step(T,P,f,g)
    expect_rejection(T,T,f,g)
    expect_rejection(T,[0]+P[1:],f,g)
    expect_rejection(T,P,list(range(7)),list(range(7)))
    if elementary(T,7) is not None:raise ValueError('bad missing-certificate test case')
    options=[c for k in range(3) for c in combinations(range(4),k)]
    trials=0
    for cols in product(options,repeat=4):
        T={(i,j) for j,col in enumerate(cols) for i in col}
        rows,columns=projections(T)
        for start in product(rows,columns):
            if replay(construct(T,start),start)!=T:raise ValueError((T,start))
            trials+=1
    print('sparse 4x4 replay, target/start pairs:',trials)
    print('nondecreasing, missing support and incorrect image all rejected')
if __name__=='__main__':main()

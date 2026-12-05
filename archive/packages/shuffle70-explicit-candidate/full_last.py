"""One-way Tseitin encoding. Positive f/g/p variables describe labels and cells."""
from itertools import combinations, product
from pathlib import Path
from sys import argv

def clauses(t):
    n=len(t)
    f=lambda i,a:1+n*i+a
    g=lambda j,b:1+n*n+n*j+b
    p=lambda i,j:1+2*n*n+n*i+j
    for fn in [f,g]:
        for x in range(n):
            row=[fn(x,y) for y in range(n)]
            yield row
            for a,b in combinations(row,2):
                yield [-a,-b]
    yield [-f(i,i) for i in range(n)]+[-g(i,i) for i in range(n)]
    var=3*n*n
    for i,j in product(range(n),repeat=2):
        if not t[i][j]:
            for x in range(n):
                yield [-f(x,i),-p(x,j)]
                yield [-g(x,j),-p(i,x)]
        else:
            hits=[]
            for x in range(n):
                for a,b in [(f(x,i),p(x,j)),(g(x,j),p(i,x))]:
                    var+=1
                    yield [-var,a]
                    yield [-var,b]
                    hits.append(var)
            yield hits
if __name__=='__main__':
    data=Path(__file__).with_name('candidate70.txt').read_text().splitlines()
    t=[[b=='1' for b in row] for row in data]
    n=len(t)
    ones=sum(map(sum,t))
    variables=3*n*n+2*n*ones
    num=2*n*(1+n*(n-1)//2)+1+2*n*(n*n-ones)+(4*n+1)*ones
    with Path(argv[1]).open('x',encoding='ascii',newline='\n') as out:
        out.write(f'p cnf {variables} {num}\n')
        got=0
        for c in clauses(t):
            out.write(' '.join(map(str,c))+' 0\n')
            got+=1
        assert got==num
    print(variables,num)

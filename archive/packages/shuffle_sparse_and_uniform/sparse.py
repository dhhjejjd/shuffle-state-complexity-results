"""Construct shuffle words. Letters are sparse row/column maps, identity elsewhere."""
from collections import defaultdict

def projections(T):
    return {r for r,c in T},{c for r,c in T}

def components(T):
    byrow=defaultdict(set)
    bycol=defaultdict(set)
    for r,c in T:
        byrow[r].add(c)
        bycol[c].add(r)
    unseen=set(byrow)
    while unseen:
        todo=[min(unseen)]
        part=set()
        while todo:
            r=todo.pop()
            if r not in unseen:
                continue
            unseen.remove(r)
            for c in byrow[r]:
                part.add((r,c))
                todo.extend(unseen & bycol[c])
        yield part

def plant(parts,start):
    """Produce one seed in each block, including when the initial axes disagree."""
    r,c=start
    projections_list=[projections(t) for t in parts]
    a=next(i for i,(rows,cols) in enumerate(projections_list) if r in rows)
    b=next(i for i,(rows,cols) in enumerate(projections_list) if c in cols)
    seeds=[(min(rows),min(cols)) for rows,cols in projections_list]
    word=[]
    if a==b:
        seeds[a]=(r,c)
    else:
        seeds[a]=(r,seeds[a][1])
        seeds[b]=(seeds[b][0],c)
        word.append(({r:seeds[b][0]},{c:seeds[a][1]}))
    x,y=seeds[a]
    for i,(s,d) in enumerate(seeds):
        if i in (a,b):
            continue
        letter=({x:s,s:x},{y:d,d:y})
        word.extend([letter,letter])
    return word,seeds

def star_forest(T,start):
    rows,cols=projections(T)
    parts=[{(s,c) for s,c in T if s==r} for r in sorted(rows)]
    word,seeds=plant(parts,start)
    for part,(r,c) in zip(parts,seeds):
        for s,d in sorted(part):
            if d!=c:
                word.append(({}, {c:d}))
    return word

def representatives(cols):
    owner={}
    def add(r,seen):
        for c,R in cols.items():
            if r not in R or len(R)>2 or c in seen:
                continue
            seen.add(c)
            if c not in owner or add(owner[c],seen):
                owner[c]=r
                return True
        return False
    for r in sorted(set().union(*cols.values())):
        if not add(r,set()):
            return None
    return {r:c for c,r in owner.items()}

def construct(T,start):
    T=set(T)
    rows,columns=projections(T)
    if start[0] not in rows or start[1] not in columns:
        raise ValueError('illegal target for initial axes')
    parts=list(components(T))
    if len(parts)>1:
        word,seeds=plant(parts,start)
        for part,seed in zip(parts,seeds):
            word.extend(construct(part,seed))
        return word
    cols={c:{i for i,j in T if j==c} for c in sorted(columns)}
    anchor=representatives(cols)
    if anchor is None:
        if any(len(R)>2 for R in cols.values()):
            raise ValueError('no short-column matching; outside the construction')
        # The connected multigraph is a tree. Separate one leaf and its edge.
        if len(columns)==1:
            r,c=start
            return [({r:s},{}) for s in sorted(rows-{r})]
        leaf=next(r for r in sorted(rows) if sum(r in R for R in cols.values())==1)
        edge=next(c for c,R in cols.items() if leaf in R)
        parent,=cols[edge]-{leaf}
        rest={(i,j) for i,j in T if j!=edge}
        word,seeds=plant([{(leaf,edge)},rest],start)
        word.extend(construct(rest,seeds[1]))
        word.append(({leaf:parent},{}))
        return word
    owner={c:r for r,c in anchor.items()}
    source={c:owner[c] if c in owner else min(R) for c,R in cols.items()}
    word=star_forest({(r,c) for c,r in source.items()},start)
    for c,R in cols.items():
        if c not in owner:
            for r in sorted(R-{source[c]}):
                word.append(({}, {anchor[r]:c}))
    # v needs one extra row p in column anchor[v]. Finish children first.
    pending={r:next(iter(cols[c]-{r})) for r,c in anchor.items() if len(cols[c])==2}
    while pending:
        leaves=sorted(set(pending)-set(pending.values()))
        if not leaves:
            word.append(({}, {anchor[p]:anchor[v] for v,p in pending.items()}))
            break
        for v in leaves:
            p=pending.pop(v)
            word.append(({}, {anchor[p]:anchor[v]}))
    return word

def replay(word,start):
    cells={start}
    for f,g in word:
        cells={(f.get(r,r),c) for r,c in cells}|{(r,g.get(c,c)) for r,c in cells}
    return cells

from regular7 import *
for d in range(1,4):
    states=labeled_rows(d);hist=Counter()
    while states:
        c=next(iter(states));orbit=set();st=[]
        for p,mp in zip(PERMS,MAPS):
            v=tuple(sorted(mp[x] for x in c));orbit.add(v)
            if v==c:st.append(p)
        states-=orbit
        k=len({min(p[i] for p in st) for i in range(7)})
        hist[k]+=1
    print(d,sorted(hist.items()))

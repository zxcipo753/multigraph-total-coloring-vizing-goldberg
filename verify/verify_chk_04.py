"""Internal matchings and conversion to a balanced bipartite palette problem."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
def check(ok,msg):
    if not ok: raise ValueError(msg)
def ex(m):
    # Two K_m with disjoint color classes of size m/2, then thin and
    # reserve edges. Delete a small number of internal and cross pairs.
    def pair(x,y):
        return (x,y) if x<y else (y,x)
    def left(u):
        return u<m
    def factor(p,s):
        a=list(range(s*m,(s+1)*m))
        return [(a[p],a[-1])]+[(a[(p-i)%(m-1)],a[(p+i)%(m-1)])
                              for i in range(1,m//2)]
    q=2*m-1
    edges={pair(x,y) for x in range(2*m) for y in range(x+1,2*m)}
    pal=[set(range(q)) for x in range(2*m)]
    diff=Counter()
    for i,(u,v,c) in enumerate([(1,2,0),(3,4,m),(m+1,m+2,2),(m+3,m+4,m+1),
                                (0,m,3),(5,m+5,m+2)]):
        edges.remove(pair(u,v))
        pal[u].remove(c)
        pal[v].remove(c)
        diff[c]=int(left(u))-int(not left(v))
    allmatch=[set() for _ in range(q)]
    use=[set() for i in range(2*m)]
    def put(e,c):
        x,y=e=pair(*e)
        check(e in edges and c in pal[x] and c in pal[y],'prescribed pair')
        check(c not in use[x]|use[y],'repeated incidence')
        edges.remove(e)
        allmatch[c].add(e)
        use[x].add(c)
        use[y].add(c)
    def take(e,c):
        x,y=e
        edges.add(e)
        allmatch[c].remove(e)
        use[x].remove(c)
        use[y].remove(c)
    reserve=range(m-1,q)
    for c in range(m-1):
        for s in range(2):
            aa=[e for e in factor(c,s) if pair(*e) in edges and all(c in pal[x] for x in e)]
            # reserve several internal edges nearly uniformly across vertices
            shift=0
            aa=aa[shift:]+aa[:shift]
            for e in aa[:m//2-4-diff[c]*(1-s)]:
                put(e,c)
    def eligible(e,c):
        return all(c in pal[z]-use[z] for z in e)
    for c in reserve:
        if diff[c]:
            a=next(e for e in sorted(edges) if left(e[0])==left(e[1])==(diff[c]<0)
                   and eligible(e,c))
            put(a,c)
    def assign(a,b):
        co=min((c for c in reserve if eligible(a,c) and eligible(b,c)),
               key=lambda c:(len(allmatch[c]),c))
        put(a,co)
        put(b,co)
    A=sorted(e for e in edges if left(e[1]))
    B=sorted(e for e in edges if not left(e[0]))
    check(len(A)==len(B),'unbalanced internal leftovers')
    for a,b in zip(A,B): assign(a,b)
    extra=Counter()
    steps=0
    for c in range(m-1):
        aa=[x for x in range(m) if c in pal[x]-use[x]]
        bb=[y for y in range(m,2*m) if c in pal[y]-use[y]]
        check(len(aa)==len(bb),'unequal holes')
        for a,b in zip(aa,bb):
            lo=sorted((e for e in allmatch[c] if left(e[1])),
                      key=lambda e:(sum(extra[z] for z in e),e))
            hi=sorted((e for e in allmatch[c] if not left(e[0])),
                      key=lambda e:(sum(extra[z] for z in e),e))
            x,y,u,v=next((x,y,u,v) for x,y in lo if (x,b) in edges
                         for u,v in hi if (a,u) in edges and (y,v) in edges)
            take((x,y),c)
            take((u,v),c)
            for e in [(x,b),(a,u),(y,v)]:
                put(e,c)
            assign((x,y),(u,v))
            extra.update([x,y,u,v])
            steps+=1
    check(all(left(x) and not left(y) for x,y in edges),'internal residue')
    holes=[a-b for a,b in zip(pal,use)]
    for i in range(2*m):
        check(holes[i].issubset(reserve) and len(holes[i])==sum(i in e for e in edges),
              'unbalanced row')
    for c in reserve:
        check(sum(c in holes[i] for i in range(m))==sum(c in holes[i] for i in range(m,2*m)),
              'unbalanced color')
    return m,steps,len(edges),max(extra.values())
if __name__=='__main__':
    print("PASS ordinary reductions", [ex(m) for m in (64,84,100)])

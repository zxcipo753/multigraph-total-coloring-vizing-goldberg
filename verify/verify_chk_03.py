"""Build exact triangle decompositions after deleting low-degree balanced leaves."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from verify_chk_02 import elem, swaps, verify, need
from collections import Counter, defaultdict

def edges(triple):
    return tuple((i,triple[i],triple[(i+1)%3]) for i in range(3))

def contain(edge,n):
    h,u,v=edge
    if h==0:
        return u,v,elem(u,v,n)
    (i,x),(j,y)=u,v
    if h==1:
        return (i^j,(x-(-1)**(i^j)*y)%n),u,v
    return v,(j^i,(y+(-1)**j*x)%n),u

def chain(k):
    a = list(range(k+1))
    for j in range(k,0,-1):
        a.append(k+j)
        if j!=1:
            a.append(j-1)
    return a

def triangles(triples):
    data=Counter(e for tri in triples for e in edges(tri))
    need(all(v==1 for v in data.values()),'triangles not disjoint')
    return set(data)

def cycles(rem):
    out=defaultdict(list)
    for i,a,b in sorted(rem):
        out[i,a].append(((i+1)%3,b))
    while out:
        v=min(out)
        path=[]
        seen={}
        while v not in seen:
            seen[v]=len(path)
            path.append(v)
            v=out[v][-1]
        p=path[seen[v]:]
        for w in p:
            out[w].pop()
            if not out[w]:
                del out[w]
        a=next(i for i,v in enumerate(p) if v[0]==0)
        yield [v[1] for v in p[a:]+p[:a]]

def build(n,holes):
    pts=[(i,x) for i in range(2) for x in range(n)]
    chosen={contain(e,n) for e in holes}
    remain=triangles(chosen)-holes
    conserved=list(chosen)
    pre=[]
    final=[]
    for p in cycles(remain):
        k=len(p)//3
        need(k>=1 and len(p)==3*k,'unbalanced')
        a=chain(k)
        lab={}
        # Distinct auxiliaries for this short finite test.
        for i,z in enumerate(a):
            if z in lab:
                continue
            border=[]
            for j in range(len(a)):
                if a[j]==z:
                    border.extend([(1,p[j]),(-1,p[(j+1)%len(a)])])
                    for h in (-1,1):
                        w=a[(j+h)%len(a)]
                        if w in lab:
                            border.append((h,lab[w]))
                    need((i-j)%3==0,'chain phase')
            for x in pts:
                if x in p or x in lab.values():
                    continue
                b=[contain(((i+2)%3,x,y) if h==1 else ((i+1)%3,y,x),n)
                   for h,y in border]
                if len(set(b))==len(b) and not chosen.intersection(b):
                    lab[z]=x
                    chosen.update(b)
                    break
            else:
                raise ValueError('auxiliary assignment')
        z=[lab[w] for w in a]
        for i,x in enumerate(p):
            u=[x,z[i-1],z[i]]
            v=[x,p[(i+1)%len(p)],z[i]]
            pre.append(tuple(u[-i%3:]+u[:-i%3]))
            final.append(tuple(v[-i%3:]+v[:-i%3]))
        for j in range(1,k+1):
            u=[lab[j-1],lab[j],lab[k+j]]
            i=(j+1)%3
            final.append(tuple(u[-i%3:]+u[:-i%3]))
    need(triangles(pre).isdisjoint(remain),'pre uses leave')
    need(triangles(pre)|remain==triangles(final),'bad transformer')
    for t in pre:
        must={contain(e,n) for e in edges(t)}
        for x in range(n):
            b,a=swaps(n,*t,x)
            if verify(b,a) and chosen.intersection(b)==must:
                chosen.update(b)
                conserved.extend(w for w in a if w!=t)
                break
        else:
            raise ValueError("swap failure")
    # conserved contains the original damaged triangles and the undiscarded
    # output of each intercalate. The original damaged triangles are omitted.
    a=set(holes)
    for tri in final+conserved[len({contain(e,n) for e in holes}):]:
        need(not a.intersection(edges(tri)),'overlap')
        a.update(edges(tri))
    need(a==triangles(chosen),'repair edge accounting')
    return len(holes),len(remain),len(pre),len(chosen)
def main():
    result=[]
    for k in (1,2,3,6,9,15):
        n=401
        p=[(i%2,(11*i+3)%n) for i in range(3*k)]
        h={(i%3,u,p[(i+1)%len(p)]) for i,u in enumerate(p)}
        result.append(build(n,h))
    for k in range(1,200):
        a=chain(k)
        e=Counter(zip(a,a[1:]+a[:1]))
        f=Counter((x,y) for j in range(1,k+1) for x,y in
                  ((j-1,j),(j,j+k),(j+k,j-1)))
        need(e==f and len(e)==3*k and max(Counter(a).values())<=2,'cactus')
    print("PASS holes, uncovered edges, trades, touched triples",result)
if __name__=='__main__':
    main()

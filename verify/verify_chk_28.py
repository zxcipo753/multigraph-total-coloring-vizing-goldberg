"""End-to-end finite certificates from two transfers and five-edge changes.
The regular inputs have odd order and contain 4-cycles. The list assignment
uses small-instance augmentations, not a simulation of the asymptotic lemma.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import defaultdict,Counter
from random import Random
from itertools import combinations
from hashlib import sha256

def need(ok,label):
    if not ok:raise AssertionError(label)

def edge(x,y):
    need(x!=y,'loop')
    return (x,y) if x<y else (y,x)

def check_total(n,d,E,color,vertex):
    need(set(vertex)==set(range(n)) and set(color)==E,'coverage')
    used=[{vertex[v]} for v in range(n)]
    for (u,v),c in color.items():
        need(0<=u<v<n and 0<=c<d+2 and vertex[u]!=vertex[v],'graph or vertex')
        need(c not in used[u] and c not in used[v],'incidences')
        used[u].add(c);used[v].add(c)
    need(all(len(x)==d+1 and min(x)>=0 and max(x)<d+2 for x in used),'degree')
    need(len(E)>d*(n//2),'Class 2')
    w=Counter()
    N=[set() for i in range(n)]
    for x,y in E:N[x].add(y);N[y].add(x)
    for L in N:w.update(combinations(sorted(L),2))
    c4=sum(t*(t-1)//2 for t in w.values())//2
    need(c4>0,'cycle condition')
    code=repr((n,d,sorted(color.items()),sorted(vertex.items())))
    return c4,sha256(code.encode('ascii')).hexdigest()

def generate(d,seed):
    rng=Random(seed)
    n=24*d+1;V=set(range(n));old=set(range(d))
    I=rng.sample(range(n),d)
    colors={}
    for i,v in enumerate(I):
        for t in range(1,(n+1)//2):
            e=edge((v-t)%n,(v+t)%n)
            need(e not in colors,'factor')
            colors[e]=i
    order=I[:]
    for _ in range(1000):
        rng.shuffle(order)
        blanks=[edge(x,y) for x,y in zip(order[::2],order[1::2])]
        if not set(blanks)&colors.keys():break
    else:raise ArithmeticError('input')
    low=blanks.pop();exceptional=blanks.pop();F=set(blanks)
    colors.update({e:None for e in F|{low,exceptional}})
    graph=set(colors)
    N=[set() for _ in V]
    for u,v in colors:N[u].add(v);N[v].add(u)
    def maps():
        M=[{} for x in V]
        D=set()
        for (u,v),c in colors.items():
            if c is None:D.update((u,v));continue
            need(c not in M[u] and c not in M[v],'proper state')
            M[u][c]=v;M[v][c]=u
        return M,D
    def transfer(e,second):
        x,y=e
        M,D=maps()
        a,=old-set(M[x]);b,=old-set(M[y])
        need(a!=b and colors[e] is None,'input hole')
        primary={x for f in F for x in f}
        def make(z,U,P,C,j,avoid):
            if j not in M[P]:return None
            w,t=M[U][j],M[P][j]
            if w in D or t in D:return None
            r=M[t][C]
            if {w,t,r}&avoid or r in D and not (second and r in primary):return None
            seg=[(z,U,k,C),(U,P,C,j),(U,w,j,None),(P,t,j,C),(t,r,C,j if r==w else None)]
            return {w,t,r},seg,r if r in primary else None
        pool=sorted((set(M[x])&set(M[y]))-{a,b})
        best=None;top=-1
        for k in pool:
            u,v=M[x][k],M[y][k]
            if u in D or v in D:continue
            p,q=M[u][a],M[v][b]
            if {p,q}&D:continue
            initial={x,y,u,v,p,q}
            for j in sorted(old-{a,b,k}):
                left=make(x,u,p,a,j,initial)
                if left is None:continue
                for l in sorted(old-{a,b,k,j}):
                    right=make(y,v,q,b,l,initial|left[0])
                    if right is None:continue
                    marks={w for w in (left[2],right[2]) if w is not None}
                    pins={w:next(iter(old-set(M[w]))) for w in marks}
                    if any(v in N[u] and pins[u]==pins[v] for u,v in combinations(marks,2)):continue
                    if len(marks)>top:
                        best=[(x,y,None,k)]+left[1]+right[1],pins
                        top=len(marks)
        need(best is not None and (not second or top>0),('valid transfer',d,second))
        patch,pins=best
        result=set()
        for r,s,h,j in patch:
            f=edge(r,s)
            need(colors[f]==h,'old support')
            colors[f]=j
            if j is None:result.add(f)
        need(len(set(z for e in result for z in e))==2*len(result),'matching')
        after,D2=maps()
        need(all(i not in after[x] for x,i in pins.items()),'marked end')
        return result,pins
    first,_=transfer(low,False);F|=first
    B,vertex=transfer(exceptional,True)
    M,X=maps()
    need(X==set(z for e in F|B for z in e),'sites')
    need(set(vertex)==set(z for e in F for z in e)&set(z for e in B for z in e),'double ends')
    double=len(vertex)
    # Disjoint long paths create surplus pins.
    singles=len(X)-double
    quota=singles+n//28
    available=V-X
    outgoing={};arrival={}
    def arc(v,w):
        need(v not in outgoing and w not in arrival,'arc collision')
        outgoing[v]=w;arrival[w]=v
    paths=0
    for _ in range(500000):
        if paths>=quota:break
        root=rng.randrange(n)
        if root not in available:continue
        i,j,k=rng.sample(range(d),3)
        p=[root]
        for c in (i,j,i,k,i):
            w=M[p[-1]][c]
            if w not in available or w in p:break
            p.append(w)
        if len(p)!=6 or p[-1] in N[root]:continue
        pins={root:i,p[1]:j,p[3]:k,p[5]:i}
        if any(vertex.get(z)==name for x,name in pins.items() for z in N[x]):continue
        for t in (0,2,4):
            arc(p[t+1],p[t]);colors[edge(p[t+1],p[t])]=None
        for t in (1,3):colors[edge(p[t],p[t+1])]=i
        vertex.update(pins)
        available-=set(p);paths+=1
    need(paths==quota,'long packing')
    forced=len(outgoing)
    fixed=set(vertex)
    rows=sorted(V-fixed)
    head=V-X-set(arrival)
    options={}
    for x in rows:
        options[x]=[(w,i) for i,w in M[x].items() if w in head and colors[edge(x,w)]==i
                    and all(vertex.get(z)!=i for z in N[x])]
    def cycle(x,y):
        while y in outgoing:
            y=outgoing[y]
        return y==x
    stats=Counter()
    def place(x,seen,depth):
        stats['search']+=1
        if stats['search']>200000 or depth>=60:return False
        opts=options[x][:]
        rng.shuffle(opts)
        opts.sort(key=lambda e:e[0] in arrival)
        for w,c in opts:
            z=arrival.get(w)
            if w in seen or (z is not None and z in fixed):continue
            if any(v!=z and vertex.get(v)==c for v in N[x]):continue
            if z is not None:
                oldc=vertex.pop(z);del outgoing[z];del arrival[w]
            if not cycle(x,w):
                arc(x,w);vertex[x]=c
                if z is None or place(z,seen|{w},depth+1):
                    stats['depth']=max(depth,stats['depth']);return True
                del vertex[x];del outgoing[x];del arrival[w]
            if z is not None:arc(z,w);vertex[z]=oldc
        return False
    rng.shuffle(rows)
    rows.sort(key=lambda x:len(options[x]))
    for x in rows:need(place(x,set(),0),('send',x,len(options[x])))
    for x in rows:
        w=outgoing[x]
        need(colors[edge(x,w)]==vertex[x],'sending unchanged edge')
        colors[edge(x,w)]=None
    fresh=[set() for x in V]
    for (u,v),c in colors.items():
        if c is None:fresh[u].add(v);fresh[v].add(u)
    need(max(map(len,fresh))<=2,'union degree')
    lengths=[]
    for v in range(n):
        if len(fresh[v])!=1:continue
        u=v;t=0
        while fresh[u]:
            w=fresh[u].pop();fresh[w].remove(u)
            colors[edge(u,w)]=d+(t%2)
            u=w;t+=1
        lengths.append(t)
    need(not any(fresh),'cycles')
    need(sum(lengths)==len(F)+len(B)+forced+len(rows),'star budget')
    c4,flag=check_total(n,d,graph,colors,vertex)
    return n,d,len(graph),c4,len(F),len(B),double,paths,len(lengths),max(lengths),stats['depth'],flag

if __name__=='__main__':
    for d in (16,22,28,36):
        print('n d edges C4 F B double long fresh-paths longest search-depth sha256',*generate(d,201+d))

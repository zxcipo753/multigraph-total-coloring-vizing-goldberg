"""Stress test the ordinary-to-bipartite palette reduction off complete graphs.
Includes odd order, nonzero signed demands and both 3 and 5 cross steps.
Checks the exact input to the bipartite palette lemma.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter,defaultdict
from random import Random

def need(v,m):
    if not v:raise ArithmeticError(m)
def e(x,y):
    if x==y:raise ValueError('loop')
    return (x,y) if x<y else (y,x)

def test(m,r,odd,seed):
    rng=Random(seed)
    q=2*r;main=list(range(r+1));reserve=set(range(r+1,q));t=6
    shores=[list(range(m)),list(range(m,2*m))]
    def factor(s,i):
        V=shores[s]
        return {e(V[i],V[-1])}|{e(V[(i-a)%(m-1)],V[(i+a)%(m-1)]) for a in range(1,m//2)}
    start=[[factor(s,c) for c in range(r)]+[set()] for s in (0,1)]
    shifts=rng.sample(range(m),r)
    cross={(x,m+(x+a)%m) for x in range(m) for a in shifts}
    internal=set().union(*(A for F in start for A in F))
    host=internal|cross
    pal=[set(range(q)) for _ in range(2*m+odd)]
    def remove(f,c):
        a,b=f;host.remove(f);pal[a].remove(c);pal[b].remove(c)
    for s in (0,1):
        for j,c in enumerate((s,r+4+s)):
            f=min(start[s][j]);start[s][j].remove(f)
            internal.remove(f);remove(f,c)
    for j in range(4):
        f=next(f for f in sorted(cross) if f[0]>=20+j and f[1]>=m+20+j)
        remove(f,10+j);cross.remove(f)
    if odd:
        # Remove a color at the two ends of a cross edge. The new vertex
        # restores it at the first end. Erasing that star must invert this.
        patch={};hit=Counter()
        for c in range(q):
            s=c%2
            x=next(z for z in shores[s] if (z,2*m) not in patch and c in pal[z])
            f=min((e(x,y) for y in shores[1-s] if e(x,y) in cross and c in pal[y]),
                  key=lambda g:(hit[g[1-s]],g))
            hit.update(f)
            remove(f,c);cross.remove(f)
            patch[e(x,2*m)]=c
            pal[x].add(c);host.add(e(x,2*m))
        need(len(patch)==q,'odd star')
    def check_input():
        counts=Counter(x for f in host for x in f)
        need(all(len(S)==counts[x] for x,S in enumerate(pal)),'degree')
        need(all(sum(c in S for S in pal)%2==0 for c in range(q)),'even')
    check_input()
    if odd:
        for f,c in patch.items():
            need(all(c in pal[x] for x in f),'allowed removal')
            remove(f,c)
        check_input();pal.pop()
    # Make the internal matchings equitable by alternating-component swaps.
    swaps=0
    for F in start:
        while True:
            a=max(main,key=lambda c:len(F[c]));b=min(main,key=lambda c:len(F[c]))
            if len(F[a])<=len(F[b])+1:break
            graph=defaultdict(set)
            for f in F[a]|F[b]:
                for v in f:graph[v].add(f)
            did=False
            for root in sorted(graph):
                if len(graph[root])!=1 or not graph[root]&F[a]:continue
                todo=[root];seen={root};L=set()
                while todo:
                    x=todo.pop()
                    for f in graph[x]:
                        L.add(f)
                        z=f[0]+f[1]-x
                        if z not in seen:seen.add(z);todo.append(z)
                if len(L&F[a])>len(L&F[b]):
                    F[a]^=L;F[b]^=L;swaps+=1;did=True;break
            need(did,'equitable switch')
        rng.shuffle(F)
    def diff(i):
        return (sum(i in pal[x] for x in shores[0])-sum(i in pal[x] for x in shores[1]))//2
    k=[diff(i) for i in range(q)]
    need(k[0] and k[1] and k[r+4] and k[r+5],'both difference corrections')
    use=[set() for x in pal];color={};load=Counter()
    def allowed(f,c):return all(c in pal[x] and c not in use[x] for x in f)
    def put(f,c):
        need(f in host and f not in color and allowed(f,c),'edge support')
        color[f]=c;load[c]+=1
        for x in f:use[x].add(c)
    def clear(f,c):
        need(color.pop(f)==c,'displaced')
        load[c]-=1
        for x in f:use[x].remove(c)
    for s in (0,1):
        for c in main:
            L=[f for f in sorted(start[s][c]) if allowed(f,c)]
            target=m//2-t+(k[c] if s==0 else 0)
            need(len(L)>=target,'trimming allowance')
            for f in rng.sample(L,target):put(f,c)
    left=[set(f for f in internal if f not in color and f[0]//m==s) for s in (0,1)]
    for c in sorted(reserve):
        s=int(k[c]<0)
        for _ in range(abs(k[c])):
            f=next(f for f in sorted(left[s]) if allowed(f,c));put(f,c);left[s].remove(f)
    def both(f,h):
        a,b=f;x,y=h
        ok=(reserve&pal[a]&pal[b]&pal[x]&pal[y])-use[a]-use[b]-use[x]-use[y]
        need(ok,'paired reserve assignment')
        c=min(ok,key=lambda i:(load[i],i));put(f,c);put(h,c)
    need(len(left[0])==len(left[1]),'leftover difference')
    for f,h in zip(*[sorted(L) for L in left]):both(f,h)
    N=[set() for x in pal]
    for a,b in cross:N[a].add(b);N[b].add(a)
    aux=Counter();paths=Counter()
    def augment(a,b,c,M,j):
        # Build a simple alternating path with j cross steps.
        def dfs(x,path,t):
            if t==1:return path+[b] if b in N[x] else []
            opts=[z for z in N[x] if z in M and z not in path and M[z] not in path]
            rng.shuffle(opts)
            opts.sort(key=lambda z:aux[z]+aux[M[z]])
            for z in opts[:12]:
                out=dfs(M[z],path+[z,M[z]],t-1)
                if out:return out
            return []
        path=dfs(a,[a],j)
        need(len(path)==2*j and len(set(path))==len(path),'simple alternating path')
        old=[e(x,y) for x,y in zip(path[1::2],path[2::2])]
        for f in old:
            clear(f,c)
            for x in f:del M[x];aux[x]+=1
        for x,y in zip(path[::2],path[1::2]):
            N[x].remove(y);N[y].remove(x);put(e(x,y),c)
        for f,h in zip(old[::2],old[1::2]):both(f,h)
        paths[j]+=1
    for c in main:
        M={}
        for f in list(start[0][c]|start[1][c]):
            if color.get(f)==c:
                a,b=f;M[a]=b;M[b]=a
        A,B=([v for v in L if c in pal[v] and c not in use[v]] for L in shores)
        need(len(A)==len(B),'pairing outstanding vertices')
        for idx,(a,b) in enumerate(zip(A,B)):augment(a,b,c,M,5 if idx%7==0 else 3)
    rem=host-set(color);missing=[P-U for P,U in zip(pal,use)]
    need(rem<=cross and all(f in color for f in internal),'internal completion')
    need(all(len(L)==len(N[v]) and L<=reserve for v,L in enumerate(missing)),'residual rows')
    for c in reserve:
        need(sum(c in missing[v] for v in shores[0])==sum(c in missing[v] for v in shores[1]),'residual column')
    need(len(paths)==2,'variety')
    return 2*m+odd,q,swaps,dict(paths),len(rem),max(aux.values()),max(load[c] for c in reserve)
if __name__=='__main__':
    for j,(m,r) in enumerate(((192,120),(256,135),(320,160))):
        print('order, names, equitable switches, paths, residue, max auxiliaries, max reserve',
              test(m,r,j%2,319+j))

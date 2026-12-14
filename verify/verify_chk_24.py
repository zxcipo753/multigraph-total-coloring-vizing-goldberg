"""Check a partially retained Latin reserve and forced old paths with real omissions.
This is a finite stress test. The reserve is intentionally much denser than
in the asymptotic argument so long paths can be tested at small orders.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product,combinations
from collections import Counter
from random import Random

def require(a,m):
    if not a:raise ValueError(m)

def cell(a,b,m):
    i,x=divmod(a,m);j,y=divmod(b,m)
    return a,b,(i^j)*m+(-1)**i*(y-x)%m
def at(v,s,m):
    t,a=v;i,x=divmod(a,m);k,z=divmod(s,m)
    if t==0:return cell(a,(i^k)*m+(x+(-1)**i*z)%m,m)
    j=i^k
    return cell(j*m+(x-(-1)**j*z)%m,a,m)

def trade(T,m,z):
    r,c,s=T;i,a=divmod(r,m);j,b=divmod(c,m);k,t=divmod(s,m)
    s0=cell(r,c,m)[2]
    c0=at((0,r),s,m)[1];r0=at((1,c),s,m)[0]
    c1=(1^i^k)*m+z
    r1=at((1,c1),s0,m)[0]
    r2=(1^i)*m+(c0+z-a)%m
    c3=(1^j)*m+(r0+r1-b)%m
    if len({r,r0,r1,r2})<4 or len({c,c0,c1,c3})<4:return None,None
    io=[(r,r2,c0,c1),(r0,r1,c,c3)]
    before=[cell(r,c,m),cell(r1,c1,m)]
    for e,f,g,h in io:before.extend(cell(x,y,m) for x,y in product((e,f),(g,h)))
    new={(x,y):v for x,y,v in before}
    for e,f,g,h in io+[(r,r1,c,c1)]:
        require(new[e,g]==new[f,h] and new[f,g]==new[e,h],'rectangle')
        for x in (e,f):new[x,g],new[x,h]=new[x,h],new[x,g]
    after={(x,y,v) for (x,y),v in new.items()}
    require(T in after,'not inserted')
    return set(before),after
def pairs(triples):
    return Counter(a for x,y,c in triples for a in [(0,x,y),(1,x,c),(2,y,c)])


def experiment(m,seed):
    rng=Random(seed)
    N=2*m;q=N-2
    X,Y,Z=[rng.sample(range(N),l) for l in (q,q-1,q)]
    host={(x,y):Z[(i+j)%q] for i,x in enumerate(X) for j,y in enumerate(Y) if (i-j)%q not in (0,1)}
    shores=[[(0,x) for x in X],[(1,y) for y in Y]]
    vertices=shores[0]+shores[1]
    pal={v:{c for t,c in host.items() if t[v[0]]==v[1]} for v in vertices}
    for v in vertices:
        require(len(pal[v])==sum(t[v[0]]==v[1] for t in host),'host')
    # At most two nonneighbors on the other side. Each K_2,2 has enough
    # completions by picking the two new rows and then two new columns.
    require((q-6)*(q-7)*(q-11)*(q-12)>q**4//3,'completion count')
    reserve=set()
    for x,y in host:
        t=cell(x,y,m)
        if t[2] in pal[0,x]&pal[1,y] and rng.randrange(100)<89:reserve.add(t)
    supported={v:{s for s in Z if at(v,s,m) in reserve} for v in vertices}
    mask={v:sum(1<<c for c in C) for v,C in supported.items()}
    min_c=min(bin(mask[v]&mask[u]&mask[w]).count("1")-2 for v,u,w in combinations(vertices,3))
    # Subtracting two pays for at most two opposite-shore pairs of rows.
    min_x=min(sum(c in supported[x] and i in supported[x] for x in shores[0])
              for c,i in combinations(Z,2))
    require(min(min_x,min_c)>0,'common support')
    def request(u,v,i):
        (t,x),(s,y)=sorted((u,v))
        require((t,s)==(0,1),'shore order')
        e=cell(x,y,m);a=at((0,x),i,m);b=at((1,y),i,m)
        if e[2]==i or e not in reserve or a not in reserve or b not in reserve:return None
        if (b[0],a[1]) not in host:return None
        require(len({e,a,b})==3,'private cells')
        return (x,y,i),{e,a,b}
    valid={}
    def moves(t):
        if t not in valid:
            valid[t]=[]
            for z in range(m):
                P,Q=trade(t,m,z)
                if P and P<=reserve:valid[t].append((P,Q))
        return valid[t]
    def realize(path,names,used):
        before=set();after=set();old=set()
        for a,b,c in zip(path,path[1:],names):
            t,req=request(a,b,c)
            done=False
            for P,Q in rng.sample(moves(t),len(moves(t))):
                if not P or not P<=reserve or P&used!=req or P&before:continue
                require(pairs(P)==pairs(Q),'ten cells')
                before.update(P);after.update(Q);old.add(t);done=True;break
            if not done:return False
        require(len(before)==10*len(names) and old<=after,'whole path')
        C=pairs(reserve)
        out=(reserve-before)|after
        require(pairs(out)==C,'all supported pairs after insertions')
        out-=old
        for a,b,c in zip(path,path[1:],names):
            x,y,_=request(a,b,c)[0]
            out.add((x,y,next(iter(set(names)-{c}))))
        # At the two path ends compare formal pair multiplicities, which
        # are to be corrected by the other paths of a cycle.
        for v,c in ((path[0],names[0]),(path[-1],names[-1])):
            C[1+v[0],v[1],c]-=1
            C[1+v[0],v[1],next(iter(set(names)-{c}))]+=1
        require({k:v for k,v in C.items() if v}==dict(pairs(out)),'terminal effects')
        return True
    def witness(a,b,names):
        ends={at(a,names[0],m),at(b,names[-1],m)}
        require(len(ends)==2 and ends<=reserve,'end pairs')
        path=[a]
        trial=[0]
        def dfs(i,used,budget):
            if budget<1:return False
            origin=trial[0]
            if i==len(names):
                require(len(used)==3*len(names),'cell count')
                return realize(path,names,used)
            cur=path[-1]
            st=shores[1-cur[0]]
            for u in ([b] if i+1==len(names) else rng.sample(st,len(st))):
                if u in path or (u==b and i+1!=len(names)):continue
                trial[0]+=1
                if trial[0]-origin>budget:return False
                test=request(cur,u,names[i])
                if not test:continue
                T,req=test
                if req&used:continue
                if req&ends!=({at(a,names[0],m)} if not i else {at(b,names[-1],m)} if i+1==len(names) else set()):continue
                if not any(not P&used for P,Q in moves(T)):continue
                path.append(u)
                if dfs(i+1,used|req,min(budget,1000)):return True
                path.pop()
            return False
        for attempt in range(50):
            if dfs(0,set(),1000):return True,trial[0]
        counts=[]
        for u,sym in zip((a,b),(names[0],names[-1])):
            B=[request(u,y,sym) for y in shores[1-u[0]]]
            C=[len(moves(item[0])) for item in B if item]
            counts.append((len(C),sum(x>0 for x in C)))
        return False,counts
    samples=0;steps=0;absent_other=0
    if m==31:
        for a,b,i,c in [((1,15),(0,56),23,61),((1,23),(0,48),50,30)]:
            ok,t=witness(a,b,[i,c,i,c,i,c,i])
            require(ok,('earlier search',a,b,i,c,t))
            print('recovered previous search',a,b,i,c,t)
    for j in (7,8):
        for side in range(2):
            for k in range(12):
                a=rng.choice(shores[side])
                b=rng.choice([b for b in shores[side^(j&1)] if b!=a])
                cand=[(u,v) for u in sorted(supported[a]) for v in sorted(supported[b])
                      if (u==v)==(j%2==1) and at(a,u,m)!=at(b,v,m)]
                i,last=rng.choice(cand)
                c=last if j%2==0 else rng.choice(sorted(set(Z)-{i}))
                if k%3==0:
                    if j%2==1:
                        c=rng.choice(sorted(set(Z)-pal[a]))
                    else:
                        alt=[(i,c) for i,c in cand if i not in pal[b] or c not in pal[a]]
                        if alt:i,c=rng.choice(alt)
                absent_other+=int(c not in pal[a] or (c if j%2 else i) not in pal[b])
                ok,t=witness(a,b,[i if h%2==0 else c for h in range(j)])
                require(ok,('no path',j,k,a,b,i,c,t))
                samples+=1;steps+=t
    require(absent_other>0,'asymmetric terminal support')
    return len(reserve),min_x,min_c,samples,steps,absent_other

if __name__=='__main__':
    for m in (31,36,47):
        print('Latin order',2*m,'kept, X, color, paths, attempts, missing other',experiment(m,1020+m))

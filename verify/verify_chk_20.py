"""Exact checks of routing circulations and a complete sparse repair inside a Latin reserve."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product
from collections import Counter
from random import Random
from fractions import Fraction as F

def require(a,m):
    if not a:raise ValueError(m)

def faces(n):
    ends=list(range(n))
    if n==2:return [tuple(ends)]
    out=[];flag=True
    while len(ends)>3:
        if flag:
            out.append((ends[-1],ends[0],ends[1]));ends.pop(0)
        else:
            out.append((ends[-2],ends[-1],ends[0]));ends.pop()
        flag=not flag
    return out+[tuple(ends)]

def plan(n,bits):
    A={(i,(i+1)%n):(bits>>i&1,i) for i in range(n)}
    chords={}
    freq=Counter()
    def row(x,y):
        if (x,y) in A:return A[x,y]
        b=tuple(sorted((x,y)))
        if b not in chords:
            chords[b]=(0,n+len(chords))
            freq.update(b)
        return chords[b]
    E=[]
    for f in faces(n):
        H=[]
        for i,v in enumerate(f):
            w=f[(i+1)%len(f)]
            H.append((v,w,row(v,w)))
        require(len({y for a,b,y in H})==len(H),'row repeated')
        E.append(H)
    require(max(freq.values(),default=0)<=2,'incidences')
    return E

def signs(n,bits):
    base=Counter();out=Counter()
    for x in range(n):
        r=(bits>>x&1,x)
        s=1-2*r[0]
        base[r,x]+=s;base[r,(x+1)%n]-=s
    for h,H in enumerate(plan(n,bits)):
        c=n+h+1
        for t,(v,w,r) in enumerate(H):
            s=H[t-1][2]
            word=[c,v,c,v,c,v]
            if r[0]:word=word[1:5]
            else:word=word[:4]
            if r[0]!=s[0]:word=word+[word[0]]
            require((word[-1]==v)==(s[0]==0),'parity')
            for a,b in ((r,word[0]),(s,word[-1])):
                out[a,b]-=1
                out[a,c if b==v else v]+=1
    require(all(out[x]==base[x] for x in out.keys()|base.keys()),'sign flow')
    return sum(abs(k) for k in out.values())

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

def repair(h,m,seed):
    rng=Random(seed)
    def pick():return rng.randrange(2*m)
    # h uncovered XY pairs, h gains on each shore, one directed circuit.
    x=rng.sample(range(2*m),h);y=rng.sample(range(2*m),h)
    col=rng.sample(range(2*m),2*h)
    holes=Counter();blocked=set();reserved=set();old=set();new=set()
    for t in range(h):
        i=col[2*t];j=col[2*t+1]
        holes.update([(0,x[t],y[t]),(1,x[t],i),(2,y[t],col[(2*t+2)%(2*h)])])
        blocked.update([cell(x[t],y[t],m),at((0,x[t]),i,m),at((1,y[t]),col[(2*t+2)%(2*h)],m)])
        new.add((x[t],y[t],j))
    def request(V):
        cells={at(v,c,m) for v,c in V}
        require(len(cells)==len(V) and not cells&(reserved|blocked),'pre-reservation')
        reserved.update(cells)
    F=plan(2*h,sum(2**(2*t+1) for t in range(h)))
    row={(i%2,i):((0,x[i//2]) if i%2==0 else (1,y[i//2])) for i in range(2*h)}
    def identify(v):
        if v not in row:row[v]=(0,pick())
        return row[v]
    hub=rng.sample(sorted(set(range(2*m))-set(col)),len(F))
    entries=[]
    for q,H in enumerate(F):
        c=hub[q]
        for a,(u,v,r0) in enumerate(H):
            r=identify(r0);s=identify(H[a-1][2]);i=col[u]
            word=[i,c,i,c,i] if r[0] else [c,i,c,i,c]
            if s[0]==r[0]:word.pop()
            request([(r,word[0]),(s,word[-1])])
            entries.append((r,s,i,c,word))
    for r,s,i,c,word in entries:
        for _ in range(1000):
            P=[r]+[(r[0]^(b%2),pick()) for b in range(1,len(word))]+[s]
            if len(set(P))!=len(P):continue
            req=set()
            V=[];E=[]
            for a,b,k in zip(P,P[1:],word):
                u,v=sorted((a,b));R=u[1];C=v[1]
                req.update([cell(R,C,m),at(u,k,m),at(v,k,m)])
                V.append((R,C,k));E.append((R,C,c if k==i else i))
            if len(req)!=3*len(word) or req&blocked:continue
            if req&reserved!={at(r,word[0],m),at(s,word[-1],m)}:continue
            old.update(V);new.update(E);reserved.update(req)
            break
        else:raise ValueError('path')
    require(len(reserved)==3*len(old),'private')
    marked=reserved|blocked
    base=set();end=set()
    for T in sorted(old):
        for _ in range(1000):
            P,Q=trade(T,m,pick()%m)
            if not P or P&base or P&blocked or len(P&reserved)!=3:continue
            require(pairs(P)==pairs(Q),'trade pairs')
            base.update(P);end.update(Q)
            break
        else:raise ValueError('trade')
    require(old<=end and len(base)==10*len(old),'occupancy')
    end-=old
    require(not end&new,'unplanned overlap')
    end|=new
    target=pairs(base)+holes
    require(target==pairs(end) and max(target.values())==1,'exact cover')
    return h,len(F),len(old),len(end),len(target)

if __name__=='__main__':
    count=0
    for n in range(2,13):
        for mask in range(1<<n):
            require(signs(n,mask)==2*n,'wrong size')
            count+=1
    for n in range(13,260):signs(n,(2**n-1)//3)
    print('PASS circulation layouts and longer tests',count,247)
    print('PASS integrated repairs',[repair(h,65536,79+h) for h in (1,2,3,7,14,19)])

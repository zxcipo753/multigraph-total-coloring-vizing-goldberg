"""Exact finite checks for Lemmas 13 and 16. Stay probabilities use integers."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
from graph_checks import check, require

rng = Random(848320)


def involutions(rest, perm):
    if not rest:
        yield tuple(perm)
        return
    x, *others = rest
    yield from involutions(others, perm)
    for i,y in enumerate(others):
        perm[y],perm[x] = x,y
        yield from involutions(others[:i]+others[i+1:], perm)
        perm[x],perm[y] = x,y


def regular(p,shifts):
    n = 2*p
    d = len(shifts)
    E, names = [], []
    T = [[None]*n for _ in range(d)]
    for i,s in enumerate(shifts):
        for x in range(p):
            y = p+(x+s)%p
            E.append((x,y))
            names.append(i)
            T[i][y],T[i][x] = x,y
    at = check(n,E,names,d)
    require(all(len(a)==d for a in at))
    N = [[a[x] for a in T] for x in range(n)]
    return N,T


def conductance():
    count = 0
    strict = 0
    for p,shifts in [(3,[0,1,1]),(3,[1,1,2,2]),(4,[0,0,1,2])]:
        N,_ = regular(p,shifts)
        n = len(N)
        for T in involutions(list(range(n)),list(range(n))):
            for mask in range(1,1<<n):
                A = {x for x in range(n) if mask>>x&1}
                B = {T[x] for x in A}
                U = A|B
                leave = sum(T[y] not in A for x in A for y in N[x])
                incoming = sum(T[y] in A for x in range(n) if x not in A for y in N[x])
                cut = sum(y not in U for x in U for y in N[x])
                require(incoming==leave==sum(y not in A for x in B for y in N[x]))
                require(cut<=2*leave)
                strict += cut==2*leave and cut>0
                count += 1
    require(strict)
    return count,strict


def walk_energy():
    hits = ident = kernels = 0
    maxt = 0
    for shifts in ([0,1,1], [0,1,1,2,2], [0,1,1,1,6,8,9], [0,1,2,2,7,7,11,11]):
        d = len(shifts)
        # The first two shifts form a Hamilton cycle. Its boundary of every
        # nonempty set of size <=8d is at least two, so theta=1/(4*d*d)
        # is certified without enumerating all 2^(8d+2) subsets.
        p = 4*d+1
        N,matchings = regular(p,shifts)
        n = len(N)
        theta_inv = 4*d*d
        require(n>8*d)
        Ts = matchings+[list(range(n))]
        for _ in range(8):
            T = list(range(n))
            order = list(range(n))
            rng.shuffle(order)
            for a,b in zip(order[::3],order[1::3]):
                T[a],T[b] = b,a
            Ts.append(T)
        for T in Ts:
            kernels += 1
            require(all(T[T[x]]==x for x in range(n)))
            P = [[T[y] for y in row] for row in N]
            require(Counter(y for row in P for y in row)==Counter({x:d for x in range(n)}))
            for root in rng.sample(range(n),8):
                mass = [P[root].count(x) for x in range(n)]
                den = d
                for j in range(2000):
                    norm = sum(m*m for m in mass)
                    # A posteriori early crossing. All further steps decrease
                    # the norm, and Lemma 13 prescribes >2000 lazy steps.
                    if 16*d*norm<=9*den**2:
                        require(4*sum(sorted(mass,reverse=True)[:d])<=3*den)
                        maxt=max(maxt,j)
                        hits += 1
                        break
                    Y = [max(4*d*m-den,0) for m in mass]
                    require(sum(y>0 for y in Y)<=4*d)
                    q = sum((mass[x]-mass[y])**2 for x,row in enumerate(P) for y in row)
                    coarea = sum(abs(Y[x]**2-Y[y]**2) for x,row in enumerate(P) for y in row)
                    sy = sum(y*y for y in Y)
                    require(coarea*theta_inv>=d*sy)
                    require(4*theta_inv**2*q*(4*d)**2>=d*sy)
                    nextmass = [d*m for m in mass]
                    for row,m in zip(P,mass):
                        for y in row:
                            nextmass[y] += m
                    newden = 2*d*den
                    newnorm = sum(x*x for x in nextmass)
                    require(sum(nextmass)==newden and newnorm<=(2*d)**2*norm)
                    a = 16*theta_inv**2
                    require(a*(2*d*newnorm-newden**2)<=
                            (a-1)*(2*d)**2*(2*d*norm-den**2))
                    mass,den = nextmass,newden
                    ident += 1
                else:
                    require(False,"early norm test")
    return kernels,hits,ident,maxt


def walks(p,shifts,L,blocked,extra=False):
    N,T = regular(p,shifts)
    n,d = len(N),len(T)
    M = max(max(Counter(row).values()) for row in N)
    J = [set(row) for row in N]
    if extra:
        for x in range(p):
            y=p+(x+3)%p
            J[x].add(y)
            J[y].add(x)
    require(M>=2 and max(map(len,J))<=d)
    # Unit = s/(2^(L+1)*d^(L+2)).
    den = 2**(L+1)*d**(L+2)
    free = sorted(set(range(n))-blocked)
    stop, surplus, last = Counter(),Counter(),Counter()
    heads,pins = Counter(),Counter()
    short,raw,counts = Counter(),Counter(),Counter()
    t=2*L+4
    for ell in range(1,L+2):
        unit = comb(L,ell-1)*d**(L+1-ell)
        for x in free:
            bad = 0
            for labels in product(range(d),repeat=ell+1):
                i,*joins=labels
                word=[i]
                for j in joins:
                    word.extend([j,i])
                path=[x]
                for c in word:
                    path.append(T[c][path[-1]])
                    if path[-1] in blocked:
                        break
                if path[-1] in blocked:
                    stop[x]+=unit
                    last[path[-2]]+=unit
                    counts['stopped']+=1
                    counts['immediate']+=len(path)==2
                    for z,w,a in zip(path[:-2],path[1:-1],word):
                        short[z,a]+=unit
                        short[w,a]-=unit
                        raw[z,a]+=unit
                        raw[w,a]+=unit
                    continue
                if len(set(path))!=len(path) or len(set(labels))!=len(labels):
                    bad+=1
                    counts['repeated']+=1
                    continue
                if path[-1] in J[x]:
                    counts['chord']+=1
                    continue
                counts['long']+=1
                counts['beyond_five']+=ell>2
                surplus[x]+=2*unit
                pins[x]+=2*unit
                named={x:i}
                for z,w,c in zip(path[1::2],path[::2],joins+[i]):
                    named[z]=c
                    pins[z]+=2*unit
                    heads[w]+=2*unit
                    short[z,i]-=2*unit
                    raw[z,i]+=2*unit
                new=[i if h%2 else d for h in range(len(word))]
                for h,v in enumerate(path):
                    rows=set(range(d))
                    s=slice(max(0,h-1),h+1)
                    for c in word[s]:
                        rows.remove(c)
                    for c in new[s]:
                        require(c not in rows)
                        rows.add(c)
                    if v in named:
                        require(named[v] not in rows and
                                all(named.get(w)!=named[v] for w in J[v]))
            require(bad<=ell*(2*M*(ell+2)+(ell+1))*d**ell)
    for (x,a),v in short.items():
        y=T[a][x]
        require(x not in blocked and y not in blocked)
        pins[x]+=v
        heads[y]+=v
    require(max(raw.values(),default=0)*d<=20*t*den)
    for x in free:
        require(pins[x]==surplus[x]+stop[x]-last[x])
        require(heads[x]==last[x]-stop[x])
        require(2*d*last[x]<=t*den*sum(y in blocked for y in N[x]))
    return counts


def margins():
    n=0
    for t,exponent in product((6,17,117,1025,10**8,10**17),(1,5,17,75)):
        delta=F(1,16**exponent)
        P=10**4*t*t
        r=delta**2/(10**12*P*P)
        s=delta*r*r/(1000*P)
        g=s/1000
        A=1+P*r
        H=1-2*r+(1+delta/4)*r*r
        C=1-2*r+(1+delta/8)*r*r
        require(t*(3*r+100*t*s)<P*r/2 and A*(1-A*P*r/2)>1)
        require(A*A-1<3*P*r and P*r**3/s==delta/10**9)
        require(1-2*r+P*s+A*A*(r+P*s)**2<C-4*g)
        require(1-2*r+P*s+A*A*(r+P*s)**2<=1-2*r+r*r+2*P*s+4*P*r**3)
        K=H-g/2
        require((1-g/10)*K>C and (1-g/4)*K>H-g)
        for y in (F(i,12) for i in range(13)):
            R=1-(1+y)*r-P*s+(y+(y*y-1+delta)/2)*r*r-P*r*s-(3*A*r)**3/6
            D=s/8-A*A*(r+P*s)*(y*r+P*s)+y*(r-P*s)**2-A**3*(r+P*s)**3/2
            require(R>H+4*g and D>4*g and D>=s/8-12*P*r**3)
            n+=1
    return n


if __name__=='__main__':
    print('margins',margins(),'cut identities, tight',conductance(),flush=True)
    print('kernels, roots, steps, max steps',walk_energy(),flush=True)
    counts=Counter()
    for p,shifts,L in [(11,[0,1,1,2],4),(13,[0,2,2,4,9],3),(17,[0,0,2,1,5,10,10],2)]:
        for U in (set(),{0},{0,2,p,p+5}):
            counts+=walks(p,shifts,L,U,bool(U))
    require(min(counts[k] for k in ['beyond_five','stopped','immediate','chord','long'])>0)
    print('walk outcomes',dict(counts))

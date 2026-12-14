"""Exact finite local laws used in the selection, switching and interval estimates."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
from fractions import Fraction as R
from itertools import permutations,combinations,product
from math import factorial

def need(a,s):
    if not a:raise ArithmeticError(s)
def masks(n):
    return [frozenset(i for i in range(n) if (z>>i)&1) for z in range(1<<n)]
def permute():
    count=0
    for n in range(2,7):
        V=list(range(n))
        for a,b in product(V,repeat=2):
            freq=Counter()
            for old in permutations(V):
                q=list(old);i=q.index(b);q[i],q[a]=q[a],q[i]
                need(all(q[x]==y for x,y in enumerate(old) if x!=a and y!=b),'destroyed pair')
                need(q[a]==b,'forced assignment')
                freq[tuple(q)]+=1;count+=1
            need(len(freq)==factorial(n-1) and set(freq.values())=={n},'conditional law')
    for j in range(198,400):
        need(2*(1<<(j//2))>=j+204,'extra exponent')
    return count

def interval(f,v,m):
    # A good layout at one target. Live neighbors can adapt to the
    # exposed history. Each proposes at most one label.
    V=frozenset(range(f))
    H=Counter({V:R(1)});level=R(f)
    pairs=0
    for j in range(m):
        need(level>1,'parameters')
        z=(1-1/level)**v;out=Counter()
        for live,mu in H.items():
            if not mu:continue
            layout=[{i for i in V if (i+2*j+len(live))%3!=k} for k in range(3)] if v==2 else [V]
            ps=[{i:1/max(level,R(len(group))) for i in group} for group in layout]
            for i in live:
                need(sum(i in L for L in layout)<=v,'sample cap')
            avoid={i:R(1) for i in live}
            choices=[]
            for trial in ps:
                choices.append(list(trial.items())+[(None,1-sum(trial.values()))])
                for i in live:avoid[i]*=1-trial.get(i,0)
            th={i:z/avoid[i] for i in live}
            need(all(0<=p<=1 for p in th.values()),'valid thinning')
            law=Counter()
            for sample in product(*choices):
                q=R(1);remain=set(live)
                for val,p in sample:remain.discard(val);q*=p
                if q:law[frozenset(remain)]+=q
            for remain,q in law.items():
                L=sorted(remain)
                for bits in product((False,True),repeat=len(L)):
                    S=frozenset(i for i,b in zip(L,bits) if b)
                    p=mu*q
                    for i in L:p*=th[i] if i in S else 1-th[i]
                    out[S]+=p
        H=out;level*=z
        need(sum(H.values())==1,'mass')
        def survival(A):return sum(p for x,p in H.items() if A<=x)
        for i in V:need(survival({i})==level/f,'one-name survival')
        for i,k in combinations(V,2):
            need(survival({i,k})<=(level/f)**2,'two-name survival');pairs+=1
        var=sum(p*(len(x)-level)**2 for x,p in H.items())
        need(var<=f,'variance')
        for i in V:
            q=sum(p/max(level,R(len(x))) for x,p in H.items() if i in x)
            need(q<=R(1,f),'proposal marginal')
    return len(H),pairs

def images(n):
    # Two alternating partial matchings on a path. Delete arbitrary edges.
    # The first layer loses its incident entries before the fair swaps.
    E=[(i,i+1) for i in range(n-1)]
    Y=masks(n);k=0
    for cuts in masks(n-1):
        parts=[];run=[]
        for i in range(n):
            if i in cuts or i==n-1:
                if run:parts.append(run)
                run=[]
            else:run.append(i)
        entries=[]
        for decisions in product((0,1),repeat=len(parts)):
            T=[{},{}]
            for b,A in zip(decisions,parts):
                for i in A:
                    a,c=E[i]
                    t=(i%2)^b
                    need(a not in T[t] and c not in T[t],'matching')
                    T[t][a]=c;T[t][c]=a
            entries.append(T)
        for test in Y:
            D={i for i in range(n) if i%3==1 or i-1 in cuts or i in cuts}
            hit=[(sum(x in test and y in D for x,y in t[0].items()),
                  sum(x not in t[0] for x in test)) for t in entries]
            hit0=sum((x in test and y in D)+(y in test and x in D) for i,(x,y) in enumerate(E) if i not in cuts)
            missing0=2*len(test)-sum(len(set(f)&test) for i,f in enumerate(E) if i not in cuts)
            need(2*sum(h for h,m in hit)==len(entries)*hit0,'image mean')
            need(2*sum(m for h,m in hit)==len(entries)*missing0,'absence mean')
            k+=1
    return k

def image_composition():
    # An incoming test enlarged in the preceding step of (K3).
    # On every regular circulant, image tests exactly reproduce the composition.
    checks=0
    for n in range(6,11):
        for h in range(2,n):
            for d in (h,n):
                for S in masks(n):
                    H=[{(i+s)%n for s in range(h)} for i in range(n)]
                    T=set(range(d))
                    a=sum(len(H[i]&S) for i in T)
                    b=sum(len({(i+s)%n for i in T}&S) for s in range(h))
                    need(a==b,'image count')
                    checks+=1
    return checks
if __name__=='__main__':
    print('forcing',permute())
    print('interval states and covariance tests',[interval(*args) for args in [(5,1,3),(6,2,2),(7,2,3)]])
    print('cuts, image and absence tests',sum(images(n) for n in range(3,9)),image_composition())

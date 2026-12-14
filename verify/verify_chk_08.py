"""Test separated constraint/seed neighborhoods, scalar and bucket rules."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from fractions import Fraction as Q
from itertools import product,permutations
def require(ok,msg):
    if not ok: raise ValueError(msg)

def groups(d,k):
    # class-one seed: union of bipartite shift matchings
    n=d+k
    M=[[(i+j)%n+n for j in range(d)] for i in range(n)]+[
       [(i-j)%n for j in range(d)] for i in range(n)]
    H=[set() for _ in range(2*n)]
    for x in range(2*n):
        for y in range(x+1,2*n):
            if (x+y)%5==2 or (x-y)%7==0:
                H[x].add(y)
                H[y].add(x)
    require(max(map(len,H))<=d,'constraint degree')
    triples=short=pairs=good=0
    for x in range(2*n):
        for a in range(d):
            w=M[x][a]
            F={(z,M[z][a]) for z in H[x]}
            L={(z,w) for z in M[w]}
            require(not L&F,'common short')
            def compatible(s,t):
                return (not set(s)&set(t) and
                        (t[0] not in H[s[0]] or M[t[0]].index(t[1])!=a))
            cross=sum(compatible(s,t) for s in F for t in L)
            FF=sum(compatible(s,t) for s in F for t in F)
            vol=sum(len(H[y]&H[x]) for y in H[x])
            require(cross>=d*len(F)-5*d and
                    FF>=len(F)**2-vol-2*d,'cross count')
            short+=len(F)
            pairs+=FF+cross
            base={M[y][a] for y in M[w]}
            target={M[y][a] for y in H[x]}
            inc=sum(len(set(M[y])&target) for y in base)
            bad=0
            for b,c in product(range(d),repeat=2):
                p=[x,w]
                for e in [b,a,c,a]: p.append(M[p[-1]][e])
                bad+=int(p[5] in H[x])
                if len({a,b,c})<3 or len(set(p))<6:continue
                triples+=1
                good+=p[5] not in H[x]
                after=[-1,a,-1,a,-1]
                labels={1:b,3:c,5:a}
                if p[5] not in H[p[0]]: labels[0]=a
                for h,z in labels.items():
                    available=set(M[p[h]].index(y) for y in M[p[h]] if y not in
                                  (p[max(0,h-1)],p[min(5,h+1)]))
                    for j in range(max(0,h-1),min(5,h+1)):
                        available.add(after[j])
                    require(z not in available,'pin absent')
                    for t,v in labels.items():
                        require(z!=v or p[t] not in H[p[h]],'pin clash')
            require(bad==inc,'incidence mismatch')
    return d,short,pairs,triples,good

def params(u):
    D=u**48*Q(1,16)
    r=D**2*Q(1,10**8)
    s=D*r*r*Q(1,1000)
    g=D*s*Q(1,10)
    A=1+100*r
    H=1-2*r+(1+D*Q(1,4))*r*r
    C=1-2*r+(1+D*Q(1,8))*r*r
    for k in range(41):
        y=Q(k,40)
        lo=1-r*(1+y)-7*s+(y+(y*y-1+D)*Q(1,2))*r*r-(2*A*r)**3*Q(1,6)
        gap=D*s-A*A*(r+4*s)*(y*r+4*s)+y*r*r-A**3*r**3*Q(1,2)
        require(lo>H+g and gap>4*g,'pin probability')
    require(1-2*r+A*A*r*r<C-2*g,'competitor bound')
    require(A*(1-50*A*r)>1,'isolated')
    rho=g*Q(1,10)
    lam=1-g*Q(1,4)
    m0=(1-lam)*rho*Q(1,4)
    eta=m0*u**20
    K=H-g*Q(1,2)
    require((1-rho)*K>C and lam*K>H-g,'stages')
    require(12*eta<m0*Q(1,4) and 1000*eta<u**10*m0,'reserve')
    return len(str(u.denominator)),D.denominator.bit_length(),eta.denominator.bit_length()
def main():
    print("PASS separated tests",[groups(d,k) for d,k in ((6,2),(8,4),(10,2))])
    print("PASS scalar scales",[params(Q(1,10**k)) for k in (2,3,4,8)])
if __name__=='__main__':main()

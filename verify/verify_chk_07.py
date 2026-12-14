"""Column parity, bipartite hole equations and the complement matching bound."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product,combinations
from functools import lru_cache

def need(a,m):
    if not a: raise ValueError(m)
def match(adj):
    @lru_cache(None)
    def f(mask):
        if not mask:return 0
        v=(mask&-mask).bit_length()-1
        z=mask^(1<<v)
        return max([f(z)]+[1+f(z^(1<<w)) for w in adj[v] if (z>>w)&1])
    return f((1<<len(adj))-1)

def main():
    ncl=nbip=ng=0
    for q in range(4,11):
        for n in range(q-q//3,q+q//3+1):
            for s in range(q+1):
                if s%2: continue
                p=max(n-q,0)
                used=min(n,q)
                for pairs in combinations(range(used),p):
                    single=set(range(used))-set(pairs)
                    odd=set(range(s))^single
                    need(len(odd)<=n and (len(odd)-n)%2==0,'odd supports')
                    target=[int(c in odd)+2*int(c<(n-len(odd))//2) for c in range(q)]
                    need(sum(target)==n and max(target)<=3,'deletion list')
                    ncl+=1
    for r in product(range(-2,3),repeat=4):
        if sum(r)%2: continue
        A=[max(x,0) for x in r]
        B=[max(-x,0) for x in r]
        for av,bv in product(range(8,15),repeat=2):
            if sum(r)!=2*(av-bv): continue
            for z in range(4):
                h=[int((i-z)%4<(sum(A)+sum(B))//2) for i in range(4)]
                U=[av-sum(A),0,0,0]
                V=[0,0,bv-sum(B),0]
                da=[v+j for v,j in zip(V,h)]
                db=[u+j for u,j in zip(U,h)]
                need(sum(da)==av and sum(db)==bv,'hole count')
                need(all(r[i]==A[i]+U[i]+da[i]-B[i]-V[i]-db[i] for i in range(4)),
                     'unequal supports')
                nbip+=1
    for n in range(1,7):
        pairs=list(combinations(range(n),2))
        for k in range(1<<len(pairs)):
            adj=[[] for _ in range(n)]
            for j,(a,b) in enumerate(pairs):
                if (k>>j)&1:
                    adj[a].append(b)
                    adj[b].append(a)
            need(match(adj)>=min(n//2,min(map(len,adj))),'complement matching')
            ng+=1
    print('PASS clique parity, bipartite slots, complement graphs',ncl,nbip,ng)
if __name__=='__main__': main()

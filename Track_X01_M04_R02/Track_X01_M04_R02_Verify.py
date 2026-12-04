"""Exact supplemental checks; no graph range beyond Claude's previous n<=6.
No computational assumption enters the proof."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random

def check(n, edges):
    A=[set() for _ in range(n)]
    for x,y in edges:A[x].add(y);A[y].add(x)
    d=list(map(len,A))
    assert min(d)>=1
    seen={0};stack=[0]
    while stack:
        for u in A[stack.pop()]-seen:seen.add(u);stack.append(u)
    assert len(seen)==n
    assert all(any(y in A[x] for x,y in combinations(t,2)) for a in A for t in combinations(a,3))
    R=sum((Q(1,max(d[x],d[y])) for x,y in edges),Q(0))
    assert R>Q(2*n,9)
    if n<=3:return R/n
    L={v for v in range(n) if d[v]==1}; S={next(iter(A[v])) for v in L}; K=set(range(n))-L; O=K-S
    assert len(L)==len(S) and S<=K
    N={v:(A[v]&K)|{v} for v in K}
    b={v:len(N[v]) for v in K};w={v:Q(1,b[v]) for v in K}
    assert all(b[v]==d[v] for v in S) and all(b[v]==d[v]+1 for v in O)
    p={v:sum((w[x] for x in N[v]),Q(0)) for v in K}
    D={v:sum((w[x]**2 for x in N[v]),Q(0)) for v in K}
    E={v:sum((w[x]*w[y] for x,y in combinations(N[v],2) if y in A[x]),Q(0)) for v in K}
    assert sum(p.values())==len(K) and sum(D.values())==sum(w.values())
    q=sum((w[x] for x in S),Q(0));charge=sum(E.values())+q
    assert R>=charge and (L or R>charge)
    for v in S:
        assert E[v]==p[v]**2/2-D[v]/2==Q(2,3)*p[v]-Q(2,9)-D[v]/2+(p[v]-Q(2,3))**2/2
    for v in O:
        rhs=(p[v]+w[v])**2/4-w[v]**2/2-D[v]/2
        assert E[v]>=rhs==Q(2,3)*(p[v]+w[v])-Q(4,9)-w[v]**2/2-D[v]/2+(p[v]+w[v]-Q(4,3))**2/4
    lower=Q(2*n,9)+sum((w[v]/2+(p[v]-Q(2,3))**2/2 for v in S),Q(0))+sum((w[v]*(1-3*w[v])/6+(p[v]+w[v]-Q(4,3))**2/4 for v in O),Q(0))
    assert charge>=lower>=Q(2*n,9)
    return R/n

def labelled_small():
    count=0; worst=Q(1)
    for n in range(2,7):
        pairs=list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            E=[e for i,e in enumerate(pairs) if mask>>i&1]
            A=[set() for _ in range(n)]
            for x,y in E:A[x].add(y);A[y].add(x)
            if not all(A):continue
            seen={0};st=[0]
            while st:
                for u in A[st.pop()]-seen:seen.add(u);st.append(u)
            if len(seen)<n:continue
            if any(all(y not in A[x] for x,y in combinations(t,2)) for a in A for t in combinations(a,3)):continue
            worst=min(worst,check(n,E));count+=1
    print('Labelled connected claw-free graphs n<=6:',count,'PASS; min observed',worst)

def structured():
    count=0
    for k in (3,5,10,20,50):
        # Clique with one private leaf on every vertex, or only a subset.
        for l in (0,1,k//2,k):
            edges=list(combinations(range(k),2))+[(i,k+i) for i in range(l)]
            check(k+l,edges);count+=1
        # Cycles, including non-line examples from 5-wheel clique blowups below.
        check(k,[(i,(i+1)%k) for i in range(k)]);count+=1
    rng=Random(20261204)
    for _ in range(20):
        sizes=[rng.randint(1,4) for _ in range(6)];blobs=[];n=0
        for s in sizes:blobs.append(list(range(n,n+s)));n+=s
        edges=[e for blob in blobs for e in combinations(blob,2)]
        for a,b in [(0,i) for i in range(1,6)]+[(i,i%5+1) for i in range(1,6)]:edges.extend((x,y) for x in blobs[a] for y in blobs[b])
        check(n,edges);count+=1
    print('Structured leaf-support, cycle and W5 blow-up checks:',count,'PASS')
if __name__=='__main__':
    labelled_small();structured();print('ALL PASS; tests only, theorem is analytic')

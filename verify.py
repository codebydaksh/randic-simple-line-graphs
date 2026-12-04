"""Standard-library only: exact certificate, explicit small-graph pair counts.
No large census; no materialization of the final witness."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from math import comb,isqrt

def counts(k,s,r):
    return Counter({(0,0):k*comb(s,2)+s*comb(k,2), (1,1):s*comb(r,2), (0,1):s*k*r, (1,2):s*r})

def direct(k,s,r):
    edges=[]
    for i in range(k):
        for j in range(s): edges.append(((0,i),(1,j),0))
    for j in range(s):
        for l in range(r):
            edges.extend([((1,j),(2,j,l),1),((2,j,l),(3,j,l),2)])
    assert len({frozenset((u,v)) for u,v,_ in edges})==len(edges)
    d=Counter(x for u,v,_ in edges for x in (u,v))
    pairs=Counter(); line_degrees=Counter()
    for i,(u,v,c) in enumerate(edges):
        adj=0
        for j,(x,y,e) in enumerate(edges):
            if i!=j and ({u,v}&{x,y}):
                adj+=1
                if i<j:pairs[tuple(sorted((c,e)))]+=1
        assert adj==d[u]+d[v]-2
        line_degrees[(c,adj)]+=1
    assert pairs==counts(k,s,r)
    assert line_degrees==Counter({(0,s+k+r-2):s*k,(1,k+r):s*r,(2,1):s*r})
    print('direct edge-pair check',k,s,r,'PASS')

for params in [(1,2,3),(2,3,6),(3,5,9),(2,4,5)]:direct(*params)
k,s,r=576,329474,1728
a,b=s+k+r-2,k+r
t=s*k;m=s*(k+2*r)
assert isqrt(a)**2==a and isqrt(b)**2==b
roots=[isqrt(a),isqrt(b),1]
C=counts(k,s,r)
# Independently verify class-incidence handshake.
inc=Counter()
for (i,j),num in C.items():inc[i]+=num;inc[j]+=num
assert inc==Counter({0:t*a,1:s*r*b,2:s*r})
R=sum((Q(num,roots[i]*roots[j]) for (i,j),num in C.items()),Q(0))
assert R/m==Q(2683,10752)==Q(1,4)-Q(5,10752)
assert 4*R<m
print('root order', k+s+2*s*r,'root size',m,'line edge counts',dict(C))
print('R',R,'R/m',R/m,'strict margin m/4-R',Q(m,4)-R)
print('PASS: all exact checks')

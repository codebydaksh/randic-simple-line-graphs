"""Exact rational upper bound for the finite cascade; no graph materialization."""
from fractions import Fraction as Q
from math import isqrt

def invsqrt_upper(x, scale=10**15):
    return Q(scale, isqrt(x*scale**2))

M,L=10000,2
p={i:M**(L+2-i) for i in range(1,L+1)}
D={0:M**(L+2),**{i:3*p[i] for i in p}}
a={i:D[i]+D[i+1]-2 for i in range(L)}
a[L]=D[L]
u=Q(D[0]-1,2*a[0])+2**L*invsqrt_upper(a[L])
for i in p:
    u+=Q(2**(i-1)*(p[i]-1),2*a[i-1])+Q(2**i*(2*p[i]-1),2*a[i])+2**i*p[i]*invsqrt_upper(a[i-1]*a[i])
u/=3*2**L-1
assert u<Q(2296,10000)
assert Q(23,100)+Q(3,2)>0 and (Q(23,100)+Q(3,2))**2<3
print('Cascade edges:', (3*2**L-1)*M**(2*L+3))
print('Exact rational upper bound:', u)
print('PASS: R/m < 0.2296 < 0.23 < sqrt(3)-3/2')

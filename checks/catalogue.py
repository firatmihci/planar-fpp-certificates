"""Literal rational definition of L(K,r). No stochastic simulation.

This is reference pseudocode in executable Python. The full search requires
astronomical time and memory. The separate examples exercise finite pieces.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from heapq import heappop, heappush
from collections import Counter


def admissible(K, law):
    if not law or sum(law.values()) != 1 or min(law) < 0 or min(law.values()) <= 0:
        return False
    if sum(p for x,p in law.items() if x < F(1,K)) > F(1,2)-F(1,K):
        return False
    # E[min^2] by integration of the step tail
    s, last, total = F(1), F(0), F(0)
    for x,p in sorted(law.items()):
        total += s**4 * (x*x-last*last)
        s -= p
        last = x
    return total <= K


def parameters(K,n):
    d, H, J = F(1,K*n), K*n**4, K*K*n**5
    return d,H,J,2*K*J*n*n


def tables(K,n):
    d,_,J,N = parameters(K,n)
    for sample in combinations_with_replacement(range(J+1),N):
        law = {i*d:F(c,N) for i,c in Counter(sample).items()}
        if admissible(K,law):
            yield law


def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def hull(points):
    def half(seq):
        out = []
        for p in seq:
            while len(out)>1 and cross(out[-2],out[-1],p) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]
    p = sorted(set(points))
    return tuple(half(p)+half(reversed(p)))


def orbit(x,y):
    return {(s*a,t*b) for a,b in [(x,y),(y,x)] for s,t in product([-1,1],repeat=2)}


def polygons(n):
    vals = {F(i,j) for i in range(n+1) for j in range(1,n+1)}
    choices = sorted((x,y) for x in vals for y in vals if x>0 and y<=x)
    for k in range(1,len(choices)+1):
        for selected in combinations(choices,k):
            yield hull(q for p in selected for q in orbit(*p))


def gauge(P,w):
    """Vertices ordered counterclockwise. Zero lies in the interior."""
    return max(F(w[0]*(b[1]-a[1])-w[1]*(b[0]-a[0]),a[0]*b[1]-a[1]*b[0])
               for a,b in zip(P,P[1:]+P[:1]))


def edges(lo,hi):
    for x,y in product(range(lo,hi+1),repeat=2):
        if x<hi:
            yield (x,y),(x+1,y)
        if y<hi:
            yield (x,y),(x,y+1)


def configurations(law,lo,hi):
    ed = list(edges(lo,hi))
    for values in product(law,repeat=len(ed)):
        p,adj = F(1),{}
        for (a,b),v in zip(ed,values):
            p *= law[v]
            adj.setdefault(a,[]).append((b,v))
            adj.setdefault(b,[]).append((a,v))
        yield p,adj


def distances(adj,a):
    queue = [(F(0),a)]
    d = {}
    while queue:
        t,b = heappop(queue)
        if b in d:
            continue
        d[b] = t
        for c,v in adj[b]:
            if c not in d:
                heappush(queue,(t+v,c))
    return d


def bad_mass(law,P,L,r):
    def bad(adj):
        for a in product(range(L),repeat=2):
            for b,t in distances(adj,a).items():
                w = b[0]-a[0],b[1]-a[1]
                if max(map(abs,w)) == r*L and t <= F(r-1,r)*gauge(P,w):
                    return True
        return False
    return sum((p for p,adj in configurations(law,-r*L,L-1+r*L) if bad(adj)),F(0))


def box_mean(law,w,R):
    return sum(p*distances(adj,(0,0))[w] for p,adj in configurations(law,-R,R))


def allowance(K,n,w,R):
    M = 4*R*(2*R+1)
    return F(M,K*n)+F(162*K*sum(map(abs,w))*M,n)


def vertex_pass(K,n,law,v):
    for m in range(1,n+1):
        if any((x*m).denominator!=1 for x in v):
            continue
        w = tuple(int(x*m) for x in v)
        for R in range(max(map(abs,w))+2,n+1):
            if box_mean(law,w,R)+allowance(K,n,w,R) < m:
                return True
    return False


def passes(K,n,r,law,P):
    D = (2*r+1)**2
    if not all(vertex_pass(K,n,law,v) for v in P):
        return False
    return any(bad_mass(law,P,L,r) * (4*D)**(r*D) < 1 for L in range(1,n+1))


def catalogue(K,r):
    if K<3 or r<10:
        raise ValueError('K >= 3 and r >= 10 required')
    n = 1
    while True:
        out = set()
        for law in tables(K,n):
            matched = {P for P in polygons(n) if passes(K,n,r,law,P)}
            if not matched:
                break
            out.update(matched)
        else:
            return out
        n += 1

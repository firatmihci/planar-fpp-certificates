"""Small rational certificates for the direct directional criterion.
This file does not search the unbounded witness space. Python 3.11+.
"""
from fractions import Fraction as F
from itertools import product
from catalogue import admissible, bad_mass, gauge, hull, orbit, parameters

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def grid_member(K,n,law):
    d,cap,_,N = parameters(K,n)
    return admissible(K,law) and all(
        v <= cap and (v/d).denominator==1 and (p*N).denominator==1
        for v,p in law.items())


def budget(K,length):
    result = 1
    for _ in range(length):
        result = 4*(result + 81**2*K)
    return result


def path_edges(path,z):
    assert path and path[0] == (0,0) and path[-1] == z
    edges = []
    for a,b in zip(path,path[1:]):
        assert sum(abs(i-j) for i,j in zip(a,b)) == 1
        edges.append(tuple(sorted((a,b))))
    return edges


def short_score(K,law,z,w,m,H,walks):
    assert m>0 and H>0 and walks
    length=len(path_edges(w,z))
    paths=[path_edges(path,(m*z[0],m*z[1])) for path in walks]
    edges=sorted(set(e for path in paths for e in path))
    total=F(0)
    for values in product(law,repeat=len(edges)):
        weights=dict(zip(edges,values))
        p=F(1)
        for x in values:
            p *= law[x]
        best=min(sum((weights[e] for e in path),F(0)) for path in paths)
        total += p*min(F(H),best/m)
    return total + F(budget(K,length),H)


def coord(z):
    x,y=z
    a,b=1 if x>=0 else -1,1 if y>=0 else -1
    return [(a*i,0) for i in range(abs(x)+1)] + [(x,b*i) for i in range(1,abs(y)+1)]


def diamond_example(r,law,n):
    K=3
    assert grid_member(K,n,law)
    P=hull(orbit(F(1),F(0)))
    # For L=1 every path costs at least ||z||_1. Compare with the literal
    # finite graph computation in the one-label case.
    assert min(law)>=1 and F(r-1,r)<1
    if len(law)==1 and r==10:
        assert bad_mass(law,P,1,r)==0
    total=0
    for z in product(range(-r,r+1),repeat=2):
        path=coord(z)
        length=len(path_edges(path,z))
        H=2*r*budget(K,length)
        assert H>=length*max(law)
        score=length*sum(v*p for v,p in law.items())+F(budget(K,length),H)
        if length<=4:
            assert score==short_score(K,law,z,path,1,H,[path])
        assert score<gauge(P,z)+F(1,r)
        total+=1
    assert total==(2*r+1)**2
    print("Diamond, r =",r,", labels =",len(law),", clear L=1 and",total,"strict upper tests.")


if __name__=="__main__":
    for r in (10,25):
        diamond_example(r,{F(1):F(1)},1)
    mixed={F(1):F(1,2),F(1001,1000):F(1,2)}
    diamond_example(10,mixed,1000)
    # The same one-walk witnesses eventually fail for this mixed table.
    assert 2*100*F(1,2000)>F(1,100)
    assert not grid_member(3,1,mixed)
    assert not grid_member(3,1,{F(0):F(1)})
    assert not grid_member(3,1,{F(3):F(1)})
    # A direct route and a three-edge detour. Each edge is sampled once.
    sample={F(1):F(1,2),F(10):F(1,2)}
    z=(1,0)
    H=20*budget(10,1)
    direct=coord(z)
    detour=[(0,0),(0,1),(1,1),z]
    assert grid_member(10,1,sample)
    assert short_score(10,sample,z,direct,1,H,[direct,detour])==F(81,16)+F(1,20)
    print("Grid exclusions and two-route exact expectation passed.")

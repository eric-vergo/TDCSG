"""Exact arithmetic in Z[zeta_n], n = 5, 8, 10, 12, with coordinates as in TDCSG.InfiniteOrder.Models."""
import cmath
from math import sqrt,pi
add=lambda v,w:tuple(x+y for x,y in zip(v,w));sub=lambda v,w:tuple(x-y for x,y in zip(v,w));sc=lambda k,v:tuple(k*x for x in v)
class Ring:
    def __init__(s,n):
        s.n=n
        if n in(5,10):
            s.th=(1+sqrt(5))/2;z=cmath.exp(2j*pi/5);s.rel=(-1,-1,-1,-1)
        if n==8:s.th=sqrt(2);z=cmath.exp(2j*pi/8);s.rel=(-1,0,0,0)
        if n==12:s.th=sqrt(3);z=cmath.exp(2j*pi/12);s.rel=(-1,0,1,0)
        s.z=z;s.pw=[z**k for k in range(4)]
    def ev(s,v):return sum(a*b for a,b in zip(v,s.pw))
    def mz(s,v):t=v[3];r=s.rel;return(t*r[0],v[0]+t*r[1],v[1]+t*r[2],v[2]+t*r[3])
    def mzi(s,v):  # inverse
        r=s.rel;t=v[0]*r[0];return (v[1]-t*r[1],v[2]-t*r[2],v[3]-t*r[3],t)
    def mul(s,v,w):
        o=(0,0,0,0)
        for c in v:o=add(o,sc(c,w));w=s.mz(w)
        return o
    def conj(s,v):
        o=(0,0,0,0);p=(1,0,0,0)
        for c in v:o=add(o,sc(c,p));p=s.mzi(p)
        return o
    def mth(s,v):
        w=add(s.mz(v),s.mzi(v));return add(v,w) if s.n in(5,10) else w
    def lin(s,V,p):return add(sc(p[0],V),sc(p[1],s.mth(V)))
    def nsq(s,v):
        y=s.mul(v,s.conj(v))
        if s.n in(5,10):assert y[1]==0 and y[2]==y[3];return(y[0],-y[2])
        if s.n==8:assert y[2]==0 and y[1]==-y[3];return(y[0],y[1])
        assert y[2]==0 and y[1]==-2*y[3];return(y[0],-y[3])
    def cw(s,v):return s.mzi(v) if s.n!=10 else sc(-1,s.mz(s.mz(v)))
    def ccw(s,v):return s.mz(v) if s.n!=10 else sc(-1,s.mzi(s.mzi(v)))
    def val(s,p):return p[0]+p[1]*s.th
    def sgn(s,p):
        if s.n in(5,10):u,v,D=2*p[0]+p[1],p[1],5
        else:u,v,D=p[0],p[1],{8:2,12:3}[s.n]
        if u>=0 and v>=0:return int(u>0 or v>0)
        if u<=0 and v<=0:return -1
        q=u*u-D*v*v;return(1 if q>0 else -1)*(1 if u>0 else -1)

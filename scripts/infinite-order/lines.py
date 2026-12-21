"""turn a swap word found by the search into an exact line with a range of radii"""
import sys,re,itertools
import certificate as K
from ring import *
DEPTH=5
def setup(n):
    R=Ring(n);K.val=R.val;K.sgn=R.sgn;K.mul=R.mul;K.conj=R.conj;K.lin=R.lin;K.nsq=R.nsq;K.mzi=R.cw
    K.nums=[(a,b) for b in range(-120,121) for a in range(-210,211) if abs(a+b*R.th)<30];return R
def pw(w):return [(w[j]=='b',int(w[j+1],16)) for j in range(0,len(w),2)]
class Num:
    def __init__(s,R,L):
        s.R,s.L=R,L;n=R.n;s.rot=[cmath.exp(-2j*pi*k/n) for k in range(n)];s.P,s.U=R.ev(L.P)/L.N,R.ev(L.U)/L.N;s.f,s.b=R.val(L.fwd),R.val(L.bwd)
    def rad(s,c):return abs(s.P+1+c*s.U)
    def cut(s,r):
        a=abs(s.U)**2;b=((s.P+1)*s.U.conjugate()).real;d=abs(s.P+1)**2-r*r;q=b*b-a*d
        return None if q<0 else (-b+sqrt(q))/a
    def ok(s,c):
        r2=s.rad(c)**2
        for x0,x1,sh in((-s.b,0,s.f),(0,s.f,-s.b)):
            for j in range(41):
                X=x0+(x1-x0)*(j/40 if 0<j<40 else(1e-7 if j==0 else 1-1e-7));z=s.P+(c+X)*s.U;y=z
                for sd,i in s.L.word:
                    o=1 if sd else -1
                    if abs(y-o)**2<=r2:y=o+s.rot[i]*(y-o)
                if abs(y-z-sh*s.U)>1e-7:return False
        return True
    def rng(s,r,rmax=80):
        c=s.cut(r)
        if c is None or not s.ok(c):return None
        def ext(sg):
            a=c;h=.05
            while h>1e-7:
                if s.ok(a+sg*h) and s.rad(a+sg*h)<rmax and (sg>0 or s.rad(a-h)<s.rad(a)):
                    a+=sg*h
                    if sg>0 and s.rad(a)>10:h=2
                else:h/=2
            return a
        return ext(-1),ext(1)
def lines(R,w,t1,t2,r,B=3):
    """t1,t2 clockwise; yields lines with their ranges"""
    n=R.n;th=R.th
    for k in range(n):
        for e in((1,-1,0,0),(1,0,-1,0),(-1,1,0,0),(-1,0,1,0),(1,0,0,1),(-1,0,0,-1)):
            if n!=10 and e[3]:continue
            for _ in range(k):e=R.mz(e)
            q=R.ev(t1)/R.ev(e)
            if abs(q.imag)>1e-9 or q.real<0:continue
            f=b=None
            for a in range(-40,41):
                for c in range(-30,31):
                    if abs(a+c*th-q.real)<1e-9 and R.lin(e,(a,c))==t1:f=(a,c)
                    if R.lin(e,(a,c))==sc(-1,t2):b=(a,c)
            if f and b:
                E=R.ev(e);seen={};out=[]
                for P in itertools.product(range(-B,B+1),repeat=4):
                    h=round((R.ev(P)*E.conjugate()).imag/abs(E),7)
                    if h not in seen or sum(map(abs,P))<sum(map(abs,seen[h])):seen[h]=P
                for h,P in seen.items():
                    L=K.Line(P,e,1,w,f,b);N=Num(R,L);g=N.rng(r)
                    if g:out.append((N.rad(g[0]),N.rad(g[1]),g,L))
                return out
def z10(R,v):
    o=(0,0,0,0);w=(1,0,0,0)
    for a in v:
        o=add(o,sc(a,w));w=sc(-1,R.mz(R.mz(R.mz(w))))
    return o
def finish(R,L,lo,hi,unb=False):
    ex=lambda q:q if isinstance(q[0],int) and isinstance(q[1],int) else K.near(*q);c0=ex(lo);c1=None if unb else ex(hi)
    res=K.certify(L,c0,c1,DEPTH,0);return c0,c1,res
def rows(fn):
    for s in open(fn):
        m=re.match(r"([\d.]+) ([\d.]+) eta=\S+ U=\S+ (\w+) t1=\((.*)\) t2=\((.*)\)",s)
        if m:yield float(m[1]),float(m[2]),m[3],eval('('+m[4]+')'),eval('('+m[5]+')')

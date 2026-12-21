"""Certificates for the word a^3 b of GG 10 10 r r at r^2 = 4 - phi."""
from lines import *
import time
R=setup(10);K.phi=R.th
f,b=(-16,10),(10,-6);d=(12,-10);c=(-1,2)
for w in("a3b1",):
    L=K.Line((0,0,0,0),(0,0,1,0),1,pw(w),f,b);print(R.nsq(add(L.B,R.lin(L.U,c))),R.val(f),R.val(b),R.val(d)+R.val(c))
    for x0,x1,sh in((sub(d,b),d,f),(d,add(d,f),sc(-1,b))):
        for dep,te in((0,0),(0,2),(1,2),(2,3),(3,3)):
            t=time.time();r=K.search(L,K.tighten((x0,x1,c,c,None,None)),sh,dep,te);print(dep,te,time.time()-t,r and K.size(r));
            if r:print(K.lean(r));break

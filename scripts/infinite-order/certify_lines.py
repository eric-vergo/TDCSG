"""python3 certify_lines.py n file:rlo:rtest:lo:hi ...

For the word in the line of `file` (output of radius_ranges) that starts with the radius rlo, find an
exact line valid at the radius rtest with certificates for all radii in [lo, hi] (hi = inf for no upper
bound). Prints the data of a TDCSG.InfiniteOrder.Line, clockwise, and the two certificates."""
from lines import *
import json
BS=(3,4)
def auto(n,fn,rlo,rt,lo,hi):
    R=setup(n)
    for a,b,w,t1,t2 in rows(fn):
        if abs(a-rlo)>2e-4:continue
        t1,t2=R.conj(t1),R.conj(t2)
        if n==10:t1,t2=R.conj(z10(R,R.conj(t1))),0
        o=[q for B in BS for q in(lines(R,pw(w),t1,t2,rt,B) or [])]
        o=[q for q in o if q[0]<lo and (hi=='inf' and q[1]>50 or hi!='inf' and q[1]>hi)]
        o.sort(key=lambda q:(sum(map(abs,q[3].P)),q[0]))
        for q in o[:12]:
            L=q[3];N=Num(R,L);cl=N.cut(lo);c0=K.near(q[2][0]+(cl-q[2][0])*.3,cl)
            if hi=='inf':c1=None
            else:ch=N.cut(hi);c1=K.near(ch,q[2][1]-(q[2][1]-ch)*.3);
            if c0 is None or hi!='inf' and c1 is None:continue
            res=K.certify(L,c0,c1,5,0)
            if all(res):
                print(json.dumps(dict(n=n,w=w,P=L.P,U=L.U,f=L.fwd,b=L.bwd,c0=c0,c1=c1,r0=N.rad(R.val(c0)),r1=c1 and N.rad(R.val(c1)),q0=R.nsq(add(L.B,R.lin(L.U,c0))),q1=c1 and R.nsq(add(L.B,R.lin(L.U,c1))),t=[K.lean(x) for x in res])),flush=True);return
        print("none",len(o))
if __name__=="__main__":
    n=int(sys.argv[1])
    for a in sys.argv[2:]:
        f,rl,rt,lo,hi=a.split(':');auto(n,f,float(rl),float(rt),float(lo),hi if hi=='inf' else float(hi))

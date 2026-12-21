from decimal import Decimal as D,getcontext
import math
getcontext().prec=60
# exact-field check in high precision: complex numbers as pairs of 60-digit decimals
s5=D(5).sqrt();c1=(s5-1)/4;s1=((5+s5)/8).sqrt();phi=(1+s5)/2
mul=lambda a,b:(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
z=(c1,s1);z2=mul(z,z);E=(z[0]-z2[0],z[1]-z2[1]);E=(E[0],-E[1]);r2=3+phi;tol=D(10)**-50
def rot(p,s,k):
    w=(p[0]-s,p[1])
    for _ in range(k):w=mul(w,z)
    return (w[0]+s,w[1])
n2=lambda p,s:(p[0]-s)**2+p[1]**2

par=lambda X:(X[0]*E[0]+X[1]*E[1])/(E[0]**2+E[1]**2);off=lambda X:abs(X[0]*E[1]-X[1]*E[0])
at=lambda P,Q,u:(P[0]+u*(Q[0]-P[0]),P[1]+u*(Q[1]-P[1]))
from fractions import Fraction
def run(t0,t1,out,mmax=40):
    P=(E[0]*t0,E[1]*t0);Q=(E[0]*t1,E[1]*t1);contact=0
    for m in range(1,mmax+1):
        for s,k in((-1,1),(1,2)):
            dx,dy=Q[0]-P[0],Q[1]-P[1];A=dx*dx+dy*dy;B=(P[0]-s)*dx+P[1]*dy;C=n2(P,s)-r2;disc=B*B-A*C
            if disc>tol:
                for u in((-B-disc.sqrt())/A,(-B+disc.sqrt())/A):
                    if D(10)**-40<u<1-D(10)**-40:
                        c=t0+u*(t1-t0);run(t0,c,out);run(c,t1,out);return
            a=n2(at(P,Q,D(1)/2),s)-r2
            contact+=(abs(n2(P,s)-r2)<tol)+(abs(n2(Q,s)-r2)<tol)
            if a<0:P,Q=rot(P,s,k),rot(Q,s,k)
        lo,hi=sorted((par(P),par(Q)))
        if off(P)<tol and off(Q)<tol and lo>=-1-tol and hi<=1+tol:
            out.append((t0,t1,m,par(P)-t0,par(Q)-t1,contact));return
    out.append((t0,t1,None,D(0),D(0),contact))
def name(x):
    for q in range(-9,10):
        p=x-q*phi
        if abs(p-round(p))<tol:return "%d%+d*phi"%(round(p),q)
    return "%.6f"%x
out=[];run(D(-1),D(1),out)
tot=D(0)
for a,b,m,x,y,c in out:
    tot+=b-a;print("t in (%s, %s) = (%.5f, %.5f): (ab^2)^%s shifts t by %s = %.6f, isometry-consistent %s, rim contacts at ends %d"%(name(a),name(b),a,b,m,name(x),x,abs(x-y)<tol,c))
print("total length",name(tot),"; shifts mod 2:",{name(x%2 if x>=0 else x+2) for *_,x,y,c in out})

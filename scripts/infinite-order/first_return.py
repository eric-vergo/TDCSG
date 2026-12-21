import cmath,math
z=cmath.exp(2j*math.pi/5);p=[z**k for k in range(4)]
def ev(v):return sum(a*b for a,b in zip(v,p))
def rot(v,s,k,r2):
    w=(v[0]-s,)+v[1:]
    if abs(ev(w))**2>r2+1e-10:return v
    for _ in range(k):
        t=w[3];w=(-t,w[0]-t,w[1]-t,w[2]-t)
    return (w[0]+s,)+w[1:]
for name,r in (("r_c",math.sqrt(3+(1+5**.5)/2)),("2.2",2.2),("2.5",2.5)):
    r2=r*r;s={"2.5":(-2,-2,-1,-1)}.get(name,(-2,-1,-1,-1));v=s;pts=[]
    for _ in range(40000):
        pts.append(v);v=rot(rot(v,-1,1,r2),1,2,r2)
    from collections import Counter
    best=None
    for k in range(20):
        d=cmath.exp(1j*math.pi*k/10);C=Counter(round((ev(q)*d.conjugate()).imag,6) for q in pts)
        val,c=C.most_common(1)[0]
        if best is None or c>best[0]:best=(c,k,val)
    fam=0
    for q in pts:
        fam+=0
    c,k,L=best;d=cmath.exp(1j*math.pi*k/10)
    # how many (direction,line) pairs with >=50 points cover the orbit
    cover=set();lines=0
    for k2 in range(10):
        d2=cmath.exp(1j*math.pi*k2/10);D={}
        for i,q in enumerate(pts):D.setdefault(round((ev(q)*d2.conjugate()).imag,6),[]).append(i)
        for w in D.values():
            if len(w)>=400:lines+=1;cover.update(w)
    print(name,"distinct pts",len(set(pts)),"| lines with >=400 pts:",lines,"covering",len(cover),"of",len(pts),"| busiest line dir",18*k,"offset",L,"pts",c)
    idx=[i for i,q in enumerate(pts) if abs((ev(q)*d.conjugate()).imag-L)<2e-6]
    x=[(ev(pts[i])*d.conjugate()).real for i in idx];ret={}
    for i,j,a,b in zip(idx,idx[1:],x,x[1:]):ret.setdefault((j-i,round(b-a,6)),[]).append(a)
    print("  span %.6f .. %.6f"%(min(x),max(x)))
    for q,w in sorted(ret.items())[:14]:print("   return after %d, shift %+.6f, on [%.5f,%.5f], n=%d"%(q[0],q[1],min(w),max(w),len(w)))
    print("   #return types",len(ret))

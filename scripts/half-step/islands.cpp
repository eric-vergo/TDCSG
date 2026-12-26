// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Eric Vergo, Claude
//
// Floating-point experiments on the half step g of a simple generator f = g g. See
// notes/half-steps.md. The disks have radius 1 and centers -d/2, d/2. Long doubles throughout; an
// irrational N is allowed.
//
//   g++ -O2 -o islands scripts/half-step/islands.cpp
//   ./islands identities   T f T f = 1 and g g = f at random points; an orbit without mirror lines
//   ./islands finite       periods of the point where the circles meet
//   ./islands census       minimal period of the code of random points, and whether f^q = 1 for odd q
//   ./islands starts       overlap of the colours for three starting points
#include <bits/stdc++.h>
using namespace std; typedef long double D; typedef complex<D> C; const D PI=acosl(-1);
const D EPS=1e-14L; D d; C w;
bool inL(C z){return norm(z+d/2)<=1+EPS;}
C g(C z){ if(inL(z)) z=-d/2+(z+d/2)*w; return C(-z.real(),z.imag()); }
void setp(D N,D dd){d=dd;w=polar((D)1,2*PI/N);}
int G=60;
struct Gr{vector<double>v=vector<double>(G*G);double s=0;void add(C q){int i=min(G-1,max(0,(int)((q.real()+d/2+1)/2*G))),j=min(G-1,max(0,(int)((q.imag()+1)/2*G)));v[i*G+j]++;s++;}};
double tv(const Gr&a,const Gr&b){double t=0;for(int i=0;i<G*G;i++)t+=fabs(a.v[i]/a.s-b.v[i]/b.s);return t/2;}
double sh(const Gr&a,const Gr&b){double o=0,u=0;for(int i=0;i<G*G;i++){o+=a.v[i]&&b.v[i];u+=a.v[i]||b.v[i];}return u?o/u:0;}
// overlay: yellow = odd g-steps in L, blue = M(even f-points in R) = M O cap L, i.e. (as sets) points g^{odd}, M g^{even}
void run(const char*nm,D N,D dd,C z0,const char*st,long K){ setp(N,dd); C z=z0; Gr Y[2],B[2]; long per=0;
 for(long k=0;k<K;k++){ // z in O
  int h=k>=K/2; if(inL(z)){C y=-d/2+(z+d/2)*w;Y[h].add(y);} z=g(z); z=g(z); C m(-z.real(),z.imag()); if(inL(m))B[h].add(m);
  if(abs(z-z0)<1e-13L){per=k+1;break;} }
 Gr y=Y[0],b=B[0];for(int i=0;i<G*G;i++)y.v[i]+=Y[1].v[i],b.v[i]+=B[1].v[i];y.s+=Y[1].s;b.s+=B[1].s; int occ=0;for(double q:y.v)occ+=q>0;
 printf("%s d=%.3Lf %-8s f-period %-8ld K=%-10ld yellow/blue TV %.4f | yellow self TV %.4f | shared cells %.3f | cells %d\n",nm,dd,st,per,K,(y.s&&b.s)?tv(y,b):-1.,(!per&&Y[0].s&&Y[1].s)?tv(Y[0],Y[1]):0.,sh(y,b),occ);fflush(stdout);}
C tip(D dd){return C(0,sqrtl(1-dd*dd/4));}
// island census: minimal period of the one-bit code
void census(const char*nm,D N,D dd,int n){setp(N,dd);mt19937_64 r(7);uniform_real_distribution<double>u(-2,2);const int L=40000;int tot=0,odd=0,even=0,none=0,bad=0,badE=0;map<int,int>oq,eq;
 while(tot<n){C z(u(r),u(r));if(!inL(z)&&!inL(C(-z.real(),z.imag())))continue;tot++;vector<char>c(L);C x=z;vector<C>o(L);for(int i=0;i<L;i++){o[i]=x;c[i]=inL(x);x=g(x);}
  // smallest q <= L/4 with c periodic (KMP)
  vector<int>pi(L);for(int i=1;i<L;i++){int k=pi[i-1];while(k&&c[i]!=c[k])k=pi[k-1];if(c[i]==c[k])k++;pi[i]=k;}int q=L-pi[L-1];
  if(q>L/20){none++;continue;} if(q&1){odd++;oq[q]++;if(abs(o[2*q]-z)>1e-12L)bad++;}else{even++;eq[q]++;} }
 printf("%s d=%.3Lf: points %d, island code period odd %d (f^q!=id: %d), even %d, unresolved %d; odd q:",nm,dd,tot,odd,bad,even,none);int k=0;for(auto&p:oq)if(k++<8)printf(" %d(%d)",p.first,p.second);printf("  even q:");k=0;for(auto&p:eq)if(k++<8)printf(" %d(%d)",p.first,p.second);puts("");fflush(stdout);}

// exact-size comparison for finite tip orbits
void fin(D N,D dd){setp(N,dd);C p=tip(dd),z=p;vector<C>O;long q=0;do{O.push_back(z);z=g(z);q++;}while(abs(z-p)>1e-12L&&q<20000);if(q>=20000){printf("N=%.0Lf d=%.2Lf tip: g-period >20000\n",N,dd);return;}
 vector<C>E;C x=p;do{E.push_back(x);x=g(g(x));}while(abs(x-p)>1e-12L);
 auto rel=[&](function<C(C)>h){D m=0;for(C a:E){D n=9;for(C b:E)n=min(n,abs(b-h(a)));m=max(m,n);}return m;};
 D same=rel([](C a){return g(a);}),t=rel([](C a){return -g(a);}),r=rel([](C a){return -a;});
 printf("N=%.0Lf d=%.2Lf tip: g-period %ld f-period %zu | dist f-orbit to: g-image %.1Le, T-image %.1Le, R-image %.1Le\n",N,dd,q,E.size(),same,t,r);}

void identities(const char*nm,D N,D al,D be,D dd){ // T f T f = 1 and, for equal turns, g g = f
 D dl=dd;C ua=polar((D)1,2*PI*al/N),ub=polar((D)1,-2*PI*be/N);auto tl=[&](C z){return norm(z+dl/2)<=1?-dl/2+(z+dl/2)*ua:z;};auto tr=[&](C z){return norm(z-dl/2)<=1?dl/2+(z-dl/2)*ub:z;};
 auto f=[&](C z){return tr(tl(z));};auto T=[&](C z){return conj(tl(z));};auto h=[&](C z){C y=tl(z);return C(-y.real(),y.imag());};
 mt19937_64 r(1);uniform_real_distribution<double>u(-1.5,1.5);D e1=0,e2=0;int n=0;while(n<20000){C z(u(r),u(r));if(norm(z+dl/2)>1&&norm(z-dl/2)>1)continue;n++;e1=max(e1,abs(T(f(T(f(z))))-z));e2=max(e2,abs(h(h(z))-f(z)));}
 printf("%s: max |TfTf z - z| = %.1Le",nm,e1);if(al==be)printf(", max |g g z - f z| = %.1Le",e2);puts("");}
void asymmetric(){ // a closed orbit without the mirror lines: N = 7, turns 1 and 3, d = 1
 C ua=polar((D)1,2*PI/7),ub=polar((D)1,-6*PI/7),z(1.0559L,0.4468L),x=z;vector<C>A;int per=0;
 do{if(norm(x+.5L)<=1){x=-.5L+(x+.5L)*ua;A.push_back(x);}if(norm(x-.5L)<=1)x=.5L+(x-.5L)*ub;per++;}while(abs(x-z)>1e-12L);
 D m=0;for(C p:A){D n=9;for(C q:A)n=min(n,abs(q+.5L-conj(p+.5L)*ua));m=max(m,n);}printf("N=7 turns 1,3 d=1 start (1.0559,0.4468): period %d, left image is off its mirror image by %.4Lf\n",per,m);}
int main(int c,char**v){string m=c>1?v[1]:"";D q41=sqrtl(41);
 if(m=="identities"){identities("N=13 (1,1) d=1",13,1,1,1);identities("N=11 (5,2) d=0.7",11,5,2,.7L);identities("N=sqrt41 (1,1) d=0.9",q41,1,1,.9L);identities("N=e (2,5) d=0.8",expl(1),2,5,.8L);asymmetric();}
 else if(m=="finite")for(int N:{5,7,8,9,10,12})for(D x:{.8L,1.L,1.2L,1.4L})fin(N,x);
 else if(m=="census"){census("N=5",5,.9L,4000);census("N=8",8,1,4000);census("N=13",13,1,4000);census("N=sqrt41",q41,.9L,4000);}
 else if(m=="starts")for(int k=0;k<2;k++){D N=k?q41:13,x=k?.9L:1;const char*nm=k?"N=sqrt41":"N=13";run(nm,N,x,0,"midpoint",8000000);run(nm,N,x,x/2,"center",8000000);run(nm,N,x,tip(x),"circles",8000000);}
 else puts("usage: islands identities|finite|census|starts");
}

// The first starting point (coefficients at most 2) whose orbit under a^i b^j, n = 5, is open after
// 200000 steps, followed for cap steps, with floating-point disk tests and counterclockwise turns.
//   el2 r i j cap
// It follows one starting point only; exact_orbit.cpp has exact tests and all starting points.
#include <complex>
#include <cstdio>
#include <cmath>
#include <array>
#include <cstdlib>
using namespace std; typedef array<long,4> V; typedef complex<long double> C;
int main(int c,char**a){long double r=strtold(a[1],0);int i=atoi(a[2]),j=atoi(a[3]);long cap=atol(a[4]);const long double P=acosl(-1);
 C z=polar(1.0L,2*P/5),p[4]={1.0L,z,z*z,z*z*z},q[4]={1.0L,z*z,z*z*z*z,z};
 auto ev=[&](const V&v,C*b){C s=0;for(int i=0;i<4;i++)s+=b[i]*(long double)v[i];return s;};
 auto rot=[&](V v,long s,int k){V w=v;w[0]-=s;if(norm(ev(w,p))>r*r+1e-10L)return v;while(k--){long t=w[3];w={-t,w[0]-t,w[1]-t,w[2]-t};}w[0]+=s;return w;};
 long best=0;for(long x=-2;x<=2;x++)for(long y=-2;y<=2;y++)for(long u=-2;u<=2;u++)for(long w=-2;w<=2;w++){V s{x,y,u,w},v=s;if(abs(ev(s,p))>r+1)continue;long k=0;do{v=rot(rot(v,-1,i),1,j);k++;}while(v!=s&&k<200000);
  if(k<200000)continue; v=s;k=0;long nx=1000;printf("r=%.4Lf a^%d b^%d seed %ld,%ld,%ld,%ld |conj|:",r,i,j,x,y,u,w);long double mx=0;do{v=rot(rot(v,-1,i),1,j);k++;mx=max(mx,abs(ev(v,q)));if(k==nx){printf(" %ld:%.0Lf",k,mx);nx*=10;}}while(v!=s&&k<cap);printf(" steps %ld %s\n",k,v==s?"CLOSED":"open");return 0;}
 printf("r=%.4Lf a^%d b^%d all closed\n",r,i,j);}

// First-return pattern of the orbit of a lattice point along a line of direction pi*d/n through it.
// ./line_return n r i j x0 x1 x2 x3 steps d   (word a^i b^j, clockwise)   e.g. 8 1.711412235 1 5 1 0 -1 1 3000000 0
#include <complex>
#include <array>
#include <map>
#include <cstdio>
#include <cstdlib>
#include <cmath>
using namespace std;typedef complex<long double>C;typedef array<long,4>V;
int main(int c,char**v){int n=atoi(v[1]);long double r=strtold(v[2],0);int i=atoi(v[3]),j=atoi(v[4]);V s0{atol(v[5]),atol(v[6]),atol(v[7]),atol(v[8])};long N=atol(v[9]);int dn=atoi(v[10]);
 const long double P=acosl(-1);int m=n==10?5:n;C pw[4];for(int k=0;k<4;k++)pw[k]=polar(1.0L,2*P*k/m);int rel[4]={-1,n==8||n==12?0:-1,n==8?0:n==12?1:-1,n==8||n==12?0:-1};
 auto rot=[&](V w){long t=w[0]*rel[0];return V{w[1]-t*rel[1],w[2]-t*rel[2],w[3]-t*rel[3],t};};
 auto mz=[&](V w){long t=w[3];return V{t*rel[0],w[0]+t*rel[1],w[1]+t*rel[2],w[2]+t*rel[3]};};
 auto rn=[&](V w){if(n!=10)return rot(w);w=mz(mz(w));for(long&x:w)x=-x;return w;};
 auto ev=[&](V w){C s=0;for(int k=0;k<4;k++)s+=pw[k]*(long double)w[k];return s;};
 C U=polar(1.0L,P*dn/n);C P0=ev(s0);V x=s0;int k=0;long last=0;long double pt=0;int pk=0;
 struct Q{long cnt;long double lo,hi;};map<tuple<int,long,long>,Q>mp;
 for(long s=1;s<=N;s++){for(int g=-1;g<=1;g+=2){int e=g<0?i:j;V y=x;y[0]-=g;if(norm(ev(y))<=r*r+1e-10L){for(int q=0;q<e;q++)y=rn(y);k=(k+e)%n;}y[0]+=g;x=y;}
  C z=(ev(x)-P0)*conj(U);if(fabsl(z.imag())<1e-9L&&(k==0||2*k==n)){int kk=(k-pk+n)%n;long double t=z.real();long double d=kk?t+pt:(t-pt)*(pk?-1:1);/*sum for flips*/
   if(pk&&!kk)d=t-pt;auto&q=mp[{kk*10+(pk?1:0),s-last,lroundl(d*1e5)}];if(!q.cnt){q.lo=q.hi=pt;}q.cnt++;q.lo=min(q.lo,pt);q.hi=max(q.hi,pt);pt=t;pk=k;last=s;}}
 for(auto&e:mp)printf("k%d steps %ld disp %.5f n=%ld [%.5Lf,%.5Lf]\n",get<0>(e.first),get<1>(e.first),get<2>(e.first)/1e5,e.second.cnt,e.second.lo,e.second.hi);}

// Words a^i b^j with open orbits for n = 7, 8, 10, 12, with floating-point disk tests.
//   scan n r      (counterclockwise turns)
// At a critical radius orbits touch the rims, so r must be given to all 19 digits of a long double;
// a rounded r gives different words. For n = 5, 8, 10, 12 use exact_orbit.cpp, whose tests are exact.
// Starting points: coefficients at most 2 (n = 8, 10, 12) or 1 (n = 7). Step limit 60000.
#include <vector>
#include <complex>
#include <cstdio>
#include <cmath>
#include <map>
#include <numeric>
#include <cstdlib>
using namespace std;typedef vector<long>V;typedef complex<long double>C;
int main(int c,char**a){int n=atoi(a[1]);long double r=strtold(a[2],0);map<int,V>cy={{7,{1,1,1,1,1,1}},{8,{1,0,0,0}},{10,{1,-1,1,-1}},{12,{1,0,-1,0}}};V p=cy[n];int d=p.size();const long double P=acosl(-1);
 vector<vector<C>>em;for(int k=1;k<n;k++)if(gcd(k,n)==1&&2*k<n){vector<C>q;for(int i=0;i<d;i++)q.push_back(polar(1.0L,2*P*((i*k)%n)/n));em.push_back(q);}
 auto ev=[&](const V&v,int e){C s=0;for(int i=0;i<d;i++)s+=em[e][i]*(long double)v[i];return s;};
 auto rot=[&](V&v,long s,int k){v[0]-=s;if(norm(ev(v,0))<=r*r+1e-10L)while(k--){long t=v[d-1];for(int i=d-1;i>=0;i--)v[i]=(i?v[i-1]:0)-t*p[i];}v[0]+=s;};
 int hits=0;for(int i=1;i<n;i++)for(int j=i;j<n;j++){long double br=0;V bs;int B=d==4?2:1;long tot=1;for(int k=0;k<d;k++)tot*=2*B+1;
  for(long q=0;q<tot;q++){V s(d);long t=q;for(int k=0;k<d;k++){s[k]=t%(2*B+1)-B;t/=2*B+1;}if(abs(ev(s,0))>r+1)continue;V v=s;long k=0;do{rot(v,-1,i);rot(v,1,j);k++;}while(v!=s&&k<3000);if(k<3000)continue;
   long double m1=0,m2=0;while(v!=s&&k<60000){rot(v,-1,i);rot(v,1,j);k++;long double m=0;for(size_t e=1;e<em.size();e++)m=max(m,abs(ev(v,e)));if(k<=6000)m1=max(m1,m);m2=max(m2,m);}
   if(k<60000)continue;long double g=m2/m1;if(g>br){br=g;bs=s;}if(br>9)break;}
  if(br>0){printf("  n=%d a^%d b^%d open at 60000 steps, conj growth x%.2Lf per 10x steps%s\n",n,i,j,br,br>9?"  <- steady escape":"");hits++;}}
 printf("n=%d r=%.7Lf words with open orbits: %d\n",n,r,hits);}

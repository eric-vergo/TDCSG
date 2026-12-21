// ./radius_ranges n rmin rmax < output of swap_search : for every word the largest interval of radii
// found for a line parallel to its direction, by floating-point tests at sample points.
#include <complex>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <string>
#include <iostream>
using namespace std;typedef complex<double>C;const double PI=acos(-1);int n;C cc[16];
typedef vector<pair<int,int>>W;
bool ok1(const W&w,double r,C x,C t){C y=x;for(auto&p:w){C d=y-double(p.first);if(norm(d)<=r*r)y=double(p.first)+cc[p.second]*d;}return norm(y-x-t)<1e-14;}
// p on left rim, segment J1=p-t2*[0,1], J2=p+... : J1 moves by t1 (|J1|=|t2|), J2 by t2
bool valid(const W&w,double r,C U,double eta,C t1,C t2){C V=U*C(0,1);double b=(C(1,0)*conj(U)).real(),h=eta+(C(1,0)*conj(V)).real();double q=r*r-h*h;if(q<=0)return 0;double c=sqrt(q)-b;C p=eta*V+c*U;if(norm(p-1.0)>r*r)return 0;
 for(int j=0;j<=12;j++){double u=(j+(j==0?1e-7:j==12?-1e-7:0))/12;if(!ok1(w,r,p-u*abs(t2)*U,t1)||!ok1(w,r,p+u*abs(t1)*U,t2))return 0;}return 1;}
int main(int c,char**v){n=atoi(v[1]);double R0=atof(v[2]),R1=atof(v[3]);for(int i=0;i<n;i++)cc[i]=polar(1.0,2*PI*i/n);int m=n==10?10:n;C z=polar(1.0,2*PI/m);string s;
 while(getline(cin,s)){char ws[400];double r,th;int len,a[4],b[4];double x1,x2;if(sscanf(s.c_str(),"r=%lf th=%lf len=%d %s |t1|=%lf |t2|=%lf t1=(%d,%d,%d,%d) t2=(%d,%d,%d,%d)",&r,&th,&len,ws,&x1,&x2,a,a+1,a+2,a+3,b,b+1,b+2,b+3)!=14)continue;
  W w;for(int j=0;ws[j];j+=2)w.push_back({ws[j]=='a'?-1:1,ws[j+1]>='A'?ws[j+1]-'A'+10:ws[j+1]-'0'});C t1=0,t2=0;for(int k=0;k<4;k++){t1+=double(a[k])*pow(z,k);t2+=double(b[k])*pow(z,k);}
  C p=-1.0+polar(r,th);C U=t1/abs(t1);if((U*conj(p+1.0)).real()<0)U=-U;double sgn=(t1*conj(U)).real();if(sgn<0){printf("orient\n");continue;}
  double e0=(p*conj(U*C(0,1))).real();if(!valid(w,r,U,e0,t1,t2)){printf("inv %s\n",ws);continue;}
  double be=0,bl=r,bh=r;for(int k=-400;k<=400;k++){double e=e0+k*.004;double r0=r;if(!valid(w,r0,U,e,t1,t2)){bool f=0;for(double q=R0;q<R1&&!f;q*=1.01)if(valid(w,q,U,e,t1,t2)){r0=q;f=1;}if(!f)continue;}
   double lo=r0,hi=r0;while(lo>R0&&valid(w,lo-.001,U,e,t1,t2))lo-=.001;while(hi<R1&&valid(w,hi*1.002,U,e,t1,t2))hi*=1.002;if(log(hi/lo)>log(bh/bl)){bl=lo;bh=hi;be=e;}}
  printf("%.4f %.4f eta=%.4f U=%.5f %s t1=(%d,%d,%d,%d) t2=(%d,%d,%d,%d)\n",bl,bh,be,arg(U),ws,a[0],a[1],a[2],a[3],b[0],b[1],b[2],b[3]);fflush(stdout);}}

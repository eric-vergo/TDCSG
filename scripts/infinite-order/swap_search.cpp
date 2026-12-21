// Numerical search for words of GG n n r r (n = 5, 8, 10, 12) that exchange two adjacent segments at
// a point of the left rim. Turns are counterclockwise; the exponents are hexadecimal digits.
// clang++ -O2 -std=c++17 swap_search.cpp -o swap_search
// ./swap_search n r depth angles states length offset verbose     e.g.  12 1.85 48 81 3000000 1.6 .41 1
// A segment J1 inside the left disk moves by t1 and J2 outside it by t2, |J1| = |t2|, |J2| = |t1|.
#include <vector>
#include <complex>
#include <array>
#include <string>
#include <unordered_map>
#include <algorithm>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <numeric>
#define __gcd std::gcd
using namespace std;typedef complex<double>C;double LM=3.2;const double PI=acos(-1);typedef array<int,4>V;
struct G{int k;V t;bool operator==(const G&o)const{return k==o.k&&t==o.t;}};struct St{G a,b;bool operator==(const St&o)const{return a==o.a&&b==o.b;}};
struct H{size_t operator()(const St&s)const{size_t h=s.a.k*5+s.b.k;for(int x:s.a.t)h=h*1000003u+x;for(int x:s.b.t)h=h*1000003u+x;return h;}};
int n0=5;int pc[4]={1,1,1,1};C z5[16];C ev(const V&t){return (double)t[0]+(double)t[1]*z5[1]+(double)t[2]*z5[2]+(double)t[3]*z5[3];}
V mz(V v){int t=v[3];return{-t*pc[0],v[0]-t*pc[1],v[1]-t*pc[2],v[2]-t*pc[3]};}V add(V a,V b){for(int i=0;i<4;i++)a[i]+=b[i];return a;}V neg(V a){for(int&x:a)x=-x;return a;}
G act(int s,int i,G g){g.t[0]-=s;while(i--){g.t=mz(g.t);g.k=(g.k+1)%n0;}g.t[0]+=s;return g;}
int main(int c,char**v){n0=atoi(v[1]);v++;c--;if(n0==8){pc[0]=1;pc[1]=pc[2]=pc[3]=0;}if(n0==10){pc[0]=1;pc[1]=-1;pc[2]=1;pc[3]=-1;}if(n0==12){pc[0]=1;pc[1]=0;pc[2]=-1;pc[3]=0;}double r=atof(v[1]);int D=atoi(v[2]),N=atoi(v[3]);size_t M=atol(v[4]);if(c>5)LM=atof(v[5]);for(int i=0;i<n0;i++)z5[i]=polar(1.0,2*PI*i/n0);
 // translations: x*w, w in {2(1-z)z^k, 2(1-z^2)z^k}, x small in O_K, K=Q(z+1/z)
 auto mth=[&](V x){V w=x;for(int i=0;i<n0-1;i++)w=mz(w);return add(mz(x),w);};auto sm=[&](int k,V x){for(int&y:x)y*=k;return x;};
 double th0=2*cos(2*PI/n0),th1=0;for(int k=2;k<n0;k++)if(__gcd(k,n0)==1&&2*k<n0)th1=2*cos(2*PI*k/n0);
 struct K{int a,b;double v;};vector<K> xs;for(int a=-9;a<=9;a++)for(int b=-9;b<=9;b++){double x=a+b*th0,y=a+b*th1;if(x>0.12&&x<1.3&&abs(y)<10)xs.push_back({a,b,x});}
 vector<pair<V,V>> cand;for(int k=0;k<n0;k++)for(int m=1;m<=2;m++){V e={2,0,0,0},f=e;for(int i=0;i<m;i++)f=mz(f);e=add(e,neg(f));for(int i=0;i<k;i++)e=mz(e);V g=mth(e);for(auto&p:xs)for(auto&q:xs){if(p.a*q.b==p.b*q.a)continue;double l1=abs(ev(e))*p.v,l2=abs(ev(e))*q.v;if(l1+l2>LM||l1+l2<.5||l1/l2>6||l2/l1>6)continue;cand.push_back({add(sm(p.a,e),sm(p.b,g)),neg(add(sm(q.a,e),sm(q.b,g)))});}}
 if(c>7)fprintf(stderr,"cands %zu\n",cand.size());
 int found=0;G id{0,{0,0,0,0}};
 for(int q=0;q<N;q++){double th=-PI+2*PI*(q+(c>6?atof(v[6]):.377))/N;C p=-1.0+r*polar(1.0,th);
  for(auto&cd:cand){V v1=cd.first,v2=cd.second;C t1=ev(v1),t2=ev(v2);if((t1*conj(p+1.0)).real()<=0)continue;
   auto cls=[&](const G&g,C d,double s){int in=0,out=0;C a=z5[g.k]*p+ev(g.t)-s,dd=z5[g.k]*d;for(int e=0;e<=8;e++){double y=e?e/8.:1e-6;(abs(a+y*dd)<=r?in:out)++;}return in&&out?-1:in>0;};
   if(cls(id,t2,-1)!=1||cls(id,t1,-1)!=0)continue;
   St s0{id,id},sT{{0,v1},{0,v2}};
   vector<St> nd[2];vector<int>par[2],mv[2],dp[2];unordered_map<St,int,H> seen[2];
   auto push=[&](int w,St s,int P,int m,int d){if(seen[w].emplace(s,(int)nd[w].size()).second){nd[w].push_back(s);par[w].push_back(P);mv[w].push_back(m);dp[w].push_back(d);}};
   push(0,s0,-1,-1,0);push(1,sT,-1,-1,0);size_t h[2]={0,0};bool done=false;int F=0,B=0;
   while(!done){int w=(nd[0].size()<=nd[1].size())?0:1;if(h[w]>=nd[w].size())w=1-w;if(h[w]>=nd[w].size())break;if(nd[0].size()+nd[1].size()>M)break;
    int n=h[w]++;if(dp[w][n]>=D)continue;St s=nd[w][n];
    for(int S=-1;S<=1&&!done;S+=2){if(mv[w][n]>=0&&(mv[w][n]<n0)==(S<0))continue;int A=cls(s.a,t2,S),Bb=cls(s.b,t1,S);if(A<0||Bb<0||(!A&&!Bb))continue;
     for(int i=1;i<n0&&!done;i++){St t{A?act(S,i,s.a):s.a,Bb?act(S,i,s.b):s.b};push(w,t,n,(S<0?0:n0)+i,dp[w][n]+1);auto it=seen[1-w].find(t);if(it!=seen[1-w].end()){done=true;int me=seen[w][t];F=w==0?me:it->second;B=w==0?it->second:me;}}}}
   if(done){vector<int>W;for(int m=F;par[0][m]>=0;m=par[0][m])W.push_back(mv[0][m]);reverse(W.begin(),W.end());for(int m=B;par[1][m]>=0;m=par[1][m]){int x=mv[1][m];W.push_back(x<n0?n0-x:n0+(2*n0-x));}
    string ws;for(int m:W)ws+=string(m<n0?"a":"b")+string(1,"0123456789AB"[m%n0]);printf("r=%.4f th=%.4f len=%zu %s |t1|=%.4f |t2|=%.4f t1=(%d,%d,%d,%d) t2=(%d,%d,%d,%d)\n",r,th,W.size(),ws.c_str(),abs(t1),abs(t2),v1[0],v1[1],v1[2],v1[3],v2[0],v2[1],v2[2],v2[3]);fflush(stdout);if(++found>=60)return 0;}
  }}
 printf("r=%.4f found %d\n",r,found);}

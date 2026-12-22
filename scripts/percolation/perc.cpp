// Breadth-first cluster sizes of the origin at given radii, in exact coordinates.
// Authors: Eric Vergo, Claude
// Membership is tested in double precision with 1e-12 added to R = r/2, so that points
// exactly on the circle count as inside. Do not use it within 1e-12 of a threshold.
// Graph: v in Z[zeta_n] coset, |v|<=R=r/2, alternate steps +root / -root. Cluster size of the seed z=0 (v=1/2 offset).
#include <array>
#include <map>
#include <vector>
#include <complex>
#include <unordered_set>
#include <deque>
#include <cmath>
#include <cstdio>
#include <cstdlib>
using namespace std; typedef array<int,8> V;
struct H{size_t operator()(const V&a)const{size_t h=1469598103934665603ull;for(int x:a){h^=(unsigned)x+0x9e3779b9;h*=1099511628211ull;}return h;}};
int main(int c,char**a){int n=atoi(a[1]);double r=atof(a[2]);size_t cap=atol(a[3]);
 map<int,vector<int>> cy={{5,{1,1,1,1}},{7,{1,1,1,1,1,1}},{8,{1,0,0,0}},{9,{1,0,0,1,0,0}},{10,{1,-1,1,-1}},{12,{1,0,-1,0}},{14,{1,-1,1,-1,1,-1}}};
 auto p=cy[n];int d=p.size();vector<complex<double>>pw;for(int i=0;i<d;i++)pw.push_back(polar(1.0,2*M_PI*i/n));
 vector<V> rt;V u{};u[0]=1;for(int k=0;k<n;k++){rt.push_back(u);int t=u[d-1];V w{};for(int i=0;i<d;i++)w[i]=(i?u[i-1]:0)-t*p[i];u=w;}
 // state: v = 1/2 + lattice, side in slot 7
 double R=r/2+1e-12;V s{};unordered_set<V,H>S;S.insert(s);deque<V>q{s};double mx=0;
 while(!q.empty()&&S.size()<cap){V v=q.front();q.pop_front();int sg=v[7]?1:-1;for(auto&e:rt){V w=v;complex<double>z(0.5,0),in(0,0);for(int i=0;i<d;i++){w[i]+=sg*e[i];z+=pw[i]*(double)w[i];}w[7]^=1;if(abs(z)<=R&&S.insert(w).second)q.push_back(w);}}
 printf("n=%d r=%.9f cluster=%zu %s\n",n,r,S.size(),q.empty()?"FINITE":"cap");}

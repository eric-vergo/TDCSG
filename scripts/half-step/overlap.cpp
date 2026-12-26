// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Eric Vergo, Claude
//
// Overlap of the two colours on the orbit of a point where the boundary circles meet, for a prime
// order N and equal turns. See notes/half-steps.md, Section 6.
//
// The disks have radius 1 and centers -d/2, d/2. The point is kept as
//     z = w^m * tip + (d/2) * sum s_k w^k,   w = exp(2 pi i / N),   s_k integers,
// so no rounding error accumulates. Membership in a disk is decided from a long double value; points
// within 1e-13 of the circle count as boundary points and are reported as "ties", and "nearest miss"
// is the smallest distance to the circle among all other points.
//
//   g++ -O3 -march=native -o overlap scripts/half-step/overlap.cpp
//   ./overlap N d STEPS [picture.ppm]        STEPS counts steps of the generator (two half steps)
//
// Output: total variation distance between the colours on a 60 x 60 grid, and the share of the
// occupied cells that hold both colours.
#include <bits/stdc++.h>
using namespace std; typedef long double D; typedef complex<D> C; const D PI=acosl(-1);
int N; D d; vector<C> W; C tip; const int G=60;
struct P{int m=0;array<int,16>s{};};
int main(int c,char**v){N=atoi(v[1]);d=strtold(v[2],0);long K=atol(v[3]);const char*fn=c>4?v[4]:0;W.resize(N);for(int k=0;k<N;k++)W[k]=polar((D)1,2*PI*k/N);tip=C(0,sqrtl(1-d*d/4));
 P p;long tie=0;D tieMax=0,gap=9;int big=0;
 auto val=[&](const P&q){D x=0,y=0;for(int k=0;k<N;k++){x+=q.s[k]*W[k].real();y+=q.s[k]*W[k].imag();}return W[q.m]*tip+(d/2)*C(x,y);};
 vector<double>Y(G*G),B(G*G);double sy=0,sb=0;auto cell=[&](C q){int i=min(G-1,max(0,(int)((q.real()+d/2+1)/2*G))),j=min(G-1,max(0,(int)((q.imag()+1)/2*G)));return i*G+j;};
 const int R=700;vector<unsigned>py(fn?R*R:0),pb(py);auto pix=[&](C q){int i=(q.real()+d/2+1.02L)/2.04L*R,j=(1.02L-q.imag())/2.04L*R;return j*R+i;};
 long next=100000;long firstShare=-1;
 C z=val(p);
 for(long n=0;n<2*K;n++){ // half step n -> n+1
  D e=norm(z+d/2)-1;bool in; if(fabsl(e)<1e-13L){tie++;tieMax=max(tieMax,fabsl(e));in=true;}else{gap=min(gap,fabsl(e));in=e<0;}
  P q;q.m=p.m; if(in){q.m=(p.m+1)%N;for(int k=0;k<N;k++)q.s[(k+1)%N]=p.s[k];q.s[1]+=1;q.s[0]-=1;}else q.s=p.s;
  P r;r.m=(N-q.m)%N;for(int k=0;k<N;k++)r.s[(N-k)%N]=-q.s[k];
  int mn=*min_element(r.s.begin(),r.s.begin()+N);if(abs(mn)>1000){for(int k=0;k<N;k++)r.s[k]-=mn;}for(int k=0;k<N;k++)big=max(big,abs(r.s[k]));
  p=r;z=val(p);C mz(-z.real(),z.imag());
  // odd step: mz=a(w), yellow. even step: z in R, mirrored blue = mz in L.
  if(n%2==0){if(in){int k=cell(mz);Y[k]++;sy++;if(fn)py[pix(mz)]++;}}
  else if(norm(mz+d/2)<=1+1e-13L){int k=cell(mz);B[k]++;sb++;if(fn)pb[pix(mz)]++;}
  long f=(n+1)/2; if(n%2&&(f==next||f==K)){double t=0,o=0,u=0;for(int i=0;i<G*G;i++){t+=fabs(Y[i]/sy-B[i]/sb);o+=Y[i]&&B[i];u+=Y[i]||B[i];}
   printf("N=%d d=%.2Lf exact: steps %-10ld TV %.4f shared %.3f cells %.0f | ties %ld (max %.1Le) nearest miss %.1Le coef %d\n",N,d,f,t/2,o/u,u,tie,tieMax,gap,big);fflush(stdout);next=next*sqrt(10.)+.5;if(f==K)break;}
  if(p.m==0){bool zero=true;for(int k=1;k<N;k++)zero&=p.s[k]==p.s[0];if(zero){printf("N=%d d=%.2Lf CLOSED g-period %ld\n",N,d,n+1);break;}}
 }
 if(fn){FILE*f=fopen(fn,"wb");fprintf(f,"P6 %d %d 255\n",R,R);for(int i=0;i<R*R;i++){double t=py[i]+pb[i];unsigned char c[3]={0,0,0};if(t){double q=py[i]/t,l=min(1.,.45+.25*log10(1+t));c[0]=l*(q*255+(1-q)*70);c[1]=l*(q*205+(1-q)*165);c[2]=l*(q*40+(1-q)*255);}fwrite(c,1,3,f);}fclose(f);}
}

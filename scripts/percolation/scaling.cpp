// Cluster sizes and internal diameters just below the threshold of the switch graph of GG_n.
// Authors: Eric Vergo, Claude
//
// Invasion (see invade.cpp) supplies a threshold estimate R* (greatest weight accepted in the last
// three quarters) and seeds sampled from the last half. For each radius R* - delta the cluster of every
// seed is searched exhaustively up to a cap, and the largest size and the largest extent in each
// internal plane (the images under zeta -> zeta^j) are printed. "capped" counts unfinished searches.
//
// usage: ./scaling n invasioncap rmax x y hashseed seeds clustercap [rstar]
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <queue>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint64_t u64;
static vector<long> cyclotomic(int n) {
  vector<long> p(n + 1, 0); p[0] = -1; p[n] = 1;
  for (int d = 1; d < n; d++) if (n % d == 0) {
    vector<long> q = cyclotomic(d), r; int a = p.size() - 1, b = q.size() - 1; r.assign(a - b + 1, 0);
    for (int i = a - b; i >= 0; i--) { r[i] = p[i + b]; for (int j = 0; j <= b; j++) p[i + j] -= r[i] * q[j]; }
    p = r; }
  return p;
}
struct Node { double w, x, y; u64 h; bool operator<(const Node &o) const { return w > o.w; } };
struct Mix { size_t operator()(u64 x) const { x ^= x >> 31; x *= 0x9e3779b97f4a7c15ull; return x ^ (x >> 29); } };
int main(int c, char **a) {
  int n = atoi(a[1]); size_t cap = atof(a[2]); double rmax = atof(a[3]), x0 = atof(a[4]), y0 = atof(a[5]);
  mt19937_64 g(atol(a[6])); int seeds = atoi(a[7]); size_t ccap = atof(a[8]);
  vector<long> P = cyclotomic(n), v; int d = P.size() - 1; v.assign(d, 0); v[0] = 1;
  vector<u64> w(d), H(n); for (auto &t : w) t = g(); vector<double> X(n), Y(n);
  for (int k = 0; k < n; k++) { H[k] = 0; for (int i = 0; i < d; i++) H[k] += (u64)v[i] * w[i];
    X[k] = cos(2 * M_PI * k / n); Y[k] = sin(2 * M_PI * k / n);
    long t = v[d - 1]; for (int i = d - 1; i > 0; i--) v[i] = v[i - 1] - t * P[i]; v[0] = -t * P[0]; }
  double M = rmax * rmax / 4; vector<Node> tail; double rs = c > 9 ? atof(a[9]) : 0;
  { unordered_set<u64, Mix> S; priority_queue<Node> Q; u64 h0 = g(); Q.push({x0 * x0 + y0 * y0, x0, y0, h0}); S.insert(h0);
    size_t N = 0; double m = 0;
    while (!Q.empty() && N < cap) { Node u = Q.top(); Q.pop(); N++; if (N > cap / 4) m = max(m, u.w);
      if (N > cap / 2) { if ((int)tail.size() < seeds) tail.push_back(u); else { size_t i = g() % (N - cap / 2); if (i < (size_t)seeds) tail[i] = u; } }
      for (int k = 0; k < n; k++) { double x = X[k] - u.x, y = Y[k] - u.y, q = x * x + y * y; if (q > M) continue;
        u64 h = H[k] - u.h; if (S.insert(h).second) Q.push({q, x, y, h}); } }
    if (Q.empty()) { printf("n=%d invasion exhausted at %zu\n", n, N); return 0; }
    if (!rs) rs = 2 * sqrt(m); }
  vector<int> J; for (int j = 2; 2 * j < n; j++) if (gcd(j, n) == 1) J.push_back(j);
  int p = J.size(); printf("n=%d phi=%d rstar=%.9f planes:", n, d, rs); for (int j : J) printf(" %d", j); puts("");
  for (double e = 1; e < 14; e += 0.5) { double del = 0.1 * (rs - 1) * pow(2, -e), R2 = (rs - del) * (rs - del) / 4;
    size_t big = 0, capped = 0; vector<double> D(p, 0);
    for (auto &s : tail) { if (s.w > R2) continue; unordered_set<u64, Mix> S; vector<double> q; vector<u64> hq; vector<char> sg; S.insert(s.h);
      int st = 2 + 2 * p; q.push_back(s.x); q.push_back(s.y); q.resize(st, 0); hq.push_back(s.h); sg.push_back(1);
      vector<double> lo(2 * p, 0), hi(2 * p, 0); size_t i = 0;
      for (; i < hq.size() && hq.size() < ccap; i++) for (int k = 0; k < n; k++) { double x = X[k] - q[i * st], y = Y[k] - q[i * st + 1];
        if (x * x + y * y > R2) continue; u64 h = H[k] - hq[i]; if (!S.insert(h).second) continue;
        size_t b = i * st; int s2 = -sg[i]; q.push_back(x); q.push_back(y); hq.push_back(h); sg.push_back(s2);
        for (int t = 0; t < p; t++) { int z = (long)J[t] * k % n; double xx = X[z] - q[b + 2 + 2 * t], yy = Y[z] - q[b + 3 + 2 * t]; q.push_back(xx); q.push_back(yy);
          lo[2 * t] = min(lo[2 * t], s2 * xx); hi[2 * t] = max(hi[2 * t], s2 * xx); lo[2 * t + 1] = min(lo[2 * t + 1], s2 * yy); hi[2 * t + 1] = max(hi[2 * t + 1], s2 * yy); } }
      if (i < hq.size()) { capped++; continue; }
      big = max(big, hq.size()); for (int t = 0; t < p; t++) D[t] = max(D[t], max(hi[2 * t] - lo[2 * t], hi[2 * t + 1] - lo[2 * t + 1])); }
    printf("delta %.4e size %zu capped %zu diam", del, big, capped); double L = 0; for (double z : D) { printf(" %.2f", z); L += log(z); } printf(" logprod %.3f\n", L);
    fflush(stdout); if (capped > 0) break; }
}

// Do two large clusters over the same lattice coset meet? Test for GG_n at a radius r.
// Authors: Eric Vergo, Claude
//
// Two steps change a point by a difference of roots of unity, so x0 + a and x0 + b can only be joined
// if a - b lies in the ideal (1 - zeta_n). Seeds are x0 + a with a a sum of at most m such
// differences, all in one class. A seed counts as large if its cluster reaches the first cap. The clusters of the large
// seeds are grown together breadth first, up to a common total cap, and merged when they meet.
// Output: number of seeds tried, of large seeds, of classes left, and the sizes of the largest classes.
//
// usage: ./unique n r x0 y0 terms seeds cap1 captotal hashseed
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <unordered_map>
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
struct Mix { size_t operator()(u64 x) const { x ^= x >> 31; x *= 0x9e3779b97f4a7c15ull; return x ^ (x >> 29); } };
struct Pt { double x, y; u64 h; };
int main(int c, char **a) {
  int n = atoi(a[1]); double r = atof(a[2]), R2 = r * r / 4, x0 = atof(a[3]), y0 = atof(a[4]); int m = atoi(a[5]), T = atoi(a[6]);
  size_t cap1 = atof(a[7]), cap2 = atof(a[8]); mt19937_64 g(atol(a[9]));
  vector<long> P = cyclotomic(n), v; int d = P.size() - 1; v.assign(d, 0); v[0] = 1;
  vector<u64> w(d), H(n); for (auto &t : w) t = g(); vector<double> X(n), Y(n);
  for (int k = 0; k < n; k++) { H[k] = 0; for (int i = 0; i < d; i++) H[k] += (u64)v[i] * w[i];
    X[k] = cos(2 * M_PI * k / n); Y[k] = sin(2 * M_PI * k / n);
    long t = v[d - 1]; for (int i = d - 1; i > 0; i--) v[i] = v[i - 1] - t * P[i]; v[0] = -t * P[0]; }
  u64 h0 = g(); vector<Pt> big; unordered_set<u64, Mix> seen; int tried = 0;
  for (long it = 0; it < 100000000L && tried < T; it++) { Pt p{x0, y0, h0}; int q = 1 + g() % m;
    q *= 2; while (q--) { int k = g() % n; double s = q % 2 ? 1 : -1; p.x += s * X[k]; p.y += s * Y[k]; p.h += s > 0 ? H[k] : -H[k]; }
    if (p.x * p.x + p.y * p.y > R2 || !seen.insert(p.h).second) continue; tried++;
    unordered_set<u64, Mix> S{p.h}; vector<Pt> Q{p};
    for (size_t i = 0; i < Q.size() && Q.size() < cap1; i++) for (int k = 0; k < n; k++) { Pt z{X[k] - Q[i].x, Y[k] - Q[i].y, H[k] - Q[i].h};
      if (z.x * z.x + z.y * z.y <= R2 && S.insert(z.h).second) Q.push_back(z); }
    if (Q.size() >= cap1) big.push_back(p); }
  int B = big.size(); vector<int> f(B); iota(f.begin(), f.end(), 0); auto root = [&](int i) { while (f[i] != i) i = f[i] = f[f[i]]; return i; };
  unordered_map<u64, int, Mix> own; own.reserve(cap2); vector<Pt> Q; vector<int> o; int cls = B; size_t last = 0;
  for (int i = 0; i < B; i++) { auto z = own.emplace(big[i].h, i); if (z.second) { Q.push_back(big[i]); o.push_back(i); } }
  vector<size_t> open(B, 0); size_t i = 0;
  for (; i < Q.size() && Q.size() < cap2 && cls > 1; i++) for (int k = 0; k < n; k++) { Pt z{X[k] - Q[i].x, Y[k] - Q[i].y, H[k] - Q[i].h};
    if (z.x * z.x + z.y * z.y > R2) continue; auto e = own.emplace(z.h, o[i]);
    if (e.second) { Q.push_back(z); o.push_back(o[i]); } else { int s = root(e.first->second), t = root(o[i]); if (s != t) { f[s] = t; cls--; last = Q.size(); } } }
  unordered_map<int, size_t> sz; for (size_t j = 0; j < Q.size(); j++) sz[root(o[j])]++; vector<size_t> z; for (auto &p : sz) z.push_back(p.second);
  sort(z.rbegin(), z.rend()); printf("n=%d r=%.7f tried=%d large=%d classes=%d lastmerge=%zu total=%zu top:", n, r, tried, B, cls, last, Q.size());
  for (size_t j = 0; j < z.size() && j < 6; j++) printf(" %zu", z[j]); puts("");
}

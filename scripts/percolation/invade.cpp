// Invasion percolation on the folded switch graph of GG_n: x -> w - x, w^n = 1.
// Authors: Eric Vergo, Claude
//
// Vertices are the points x of the two cosets +-x0 + Z[zeta_n]; the weight of a vertex is |x|.
// Starting from one seed, the program always accepts the undecided neighbour of least weight.
// It prints, in terms of the disk radius r = 2|x|:
//   grow  N r : r is the least radius at which the seed's cluster has more than N vertices
//   tail  N r : r is the greatest weight accepted after step N
// Points are identified by a 64-bit linear hash of their exact integer coordinates (additive, so a
// step costs one subtraction); positions are doubles. Collisions and rounding make this a
// numerical tool, not a proof.
//
// usage: ./invade n cap rmax x y hashseed [verbose]
//   seed point (x, y); the values "h 0" and "0 0" mean the offsets 1/2 (physical seed 0) and 0.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <queue>
#include <random>
#include <vector>
using namespace std;
typedef uint64_t u64;

struct Set {
  vector<u64> t; size_t n = 0, m;
  Set() : t(1 << 20, 0), m((1 << 20) - 1) {}
  static u64 mix(u64 x) { x ^= x >> 31; x *= 0x9e3779b97f4a7c15ull; x ^= x >> 29; return x; }
  bool insert(u64 k) {
    if (!k) k = 1;
    if (3 * n > 2 * m) { vector<u64> o; o.swap(t); m = 2 * m + 1; t.assign(m + 1, 0);
      for (u64 x : o) if (x) { size_t i = mix(x) & m; while (t[i]) i = (i + 1) & m; t[i] = x; } }
    size_t i = mix(k) & m;
    while (t[i]) { if (t[i] == k) return false; i = (i + 1) & m; }
    t[i] = k; n++; return true;
  }
};

static vector<long> cyclotomic(int n) {   // coefficients of Phi_n, constant term first
  vector<long> p(n + 1, 0); p[0] = -1; p[n] = 1;
  for (int d = 1; d < n; d++) if (n % d == 0) {
    vector<long> q = cyclotomic(d), r;
    int a = p.size() - 1, b = q.size() - 1; r.assign(a - b + 1, 0);
    for (int i = a - b; i >= 0; i--) { r[i] = p[i + b]; for (int j = 0; j <= b; j++) p[i + j] -= r[i] * q[j]; }
    p = r;
  }
  return p;
}

struct Node { double w; double x, y; u64 h; bool operator<(const Node &o) const { return w > o.w; } };

int main(int c, char **a) {
  int n = atoi(a[1]); size_t cap = atof(a[2]); double rmax = atof(a[3]);
  bool half = !strcmp(a[4], "h"); double x0 = half ? 0.5 : atof(a[4]), y0 = atof(a[5]);
  mt19937_64 g(atol(a[6])); bool verbose = c > 7;
  vector<long> P = cyclotomic(n); int d = P.size() - 1;
  vector<u64> w(d); for (auto &v : w) v = g();
  u64 hx = (x0 == 0 && y0 == 0) ? 0 : g(); if (half) w[0] = 2 * hx;
  vector<u64> H(n); vector<double> X(n), Y(n); vector<long> v(d, 0); v[0] = 1;
  for (int k = 0; k < n; k++) {
    H[k] = 0; for (int i = 0; i < d; i++) H[k] += (u64)v[i] * w[i];
    X[k] = cos(2 * M_PI * k / n); Y[k] = sin(2 * M_PI * k / n);
    long t = v[d - 1]; for (int i = d - 1; i > 0; i--) v[i] = v[i - 1] - t * P[i]; v[0] = -t * P[0];
  }
  double M = rmax * rmax / 4; Set S; priority_queue<Node> Q;
  Q.push({x0 * x0 + y0 * y0, x0, y0, hx}); S.insert(hx);
  double run = 0; size_t N = 0; vector<double> blk; double bm = 0; size_t B = max<size_t>(1, cap / 4096);
  while (!Q.empty() && N < cap) {
    Node u = Q.top(); Q.pop();
    if (u.w > run) { if (N && (verbose || N >= 1000)) printf("grow %zu %.10f\n", N, 2 * sqrt(u.w)); run = u.w; }
    N++; bm = max(bm, u.w); if (N % B == 0) { blk.push_back(bm); bm = 0; }
    double rho = sqrt(u.w), th = atan2(u.y, u.x);
    // |w - x| <= R  <=>  cos(angle) >= (1 + rho^2 - R^2) / (2 rho)
    double cs = rho > 0 ? (1 + u.w - M) / (2 * rho) : (1 <= M ? -2 : 2);
    if (cs > 1) continue;
    double al = cs <= -1 ? M_PI : acos(cs);
    int lo = (int)ceil((th - al) * n / (2 * M_PI) - 1e-6), hi = (int)floor((th + al) * n / (2 * M_PI) + 1e-6);
    if (hi - lo >= n) hi = lo + n - 1;
    for (int k = lo; k <= hi; k++) {
      int j = ((k % n) + n) % n; double x = X[j] - u.x, y = Y[j] - u.y, q = x * x + y * y;
      if (q > M) continue; u64 h = H[j] - u.h; if (S.insert(h)) Q.push({q, x, y, h});
    }
  }
  if (Q.empty()) printf("exhausted %zu rmax %.10f\n", N, rmax);
  else { double s = bm; size_t i = blk.size(); vector<double> suf(i + 1); suf[i] = s;
    while (i--) suf[i] = max(suf[i + 1], blk[i]);
    for (double f : {0., .01, .1, .25, .5, .75, .9}) { size_t k = f * blk.size(); printf("tail %zu %.10f\n", k * B, 2 * sqrt(suf[k])); } }
}

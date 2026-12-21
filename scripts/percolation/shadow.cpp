// Invasion percolation on a one-dimensional shadow of the switch graph of GG_n.
// Authors: Eric Vergo, Claude
//
// A walk v -> v + s w (s = +-1 alternating, w^n = 1) in the disk |v| <= R is projected to one real
// coordinate y (Im or Re). A shadow vertex is a block of k consecutive steps, remembered only
// through y and the k roots; it is allowed at R if some value of the forgotten coordinate keeps all
// k + 1 points in the disk. Blocks follow each other by dropping the first step and adding a new
// last one. Every infinite walk has an infinite shadow, so the shadow threshold is at most r_c, and
// it increases with k. The forgotten coordinate ranges over intervals, so by Helly's theorem on the
// line the weight of a block is the greatest weight of a pair of its points.
//
// usage: ./shadow n k cap rmax im|re y0 hashseed
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <queue>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint64_t u64;
static const int K = 32;
struct Node { double w, y; u64 h; signed char side, s[K]; bool operator<(const Node &o) const { return w > o.w; } };
static vector<long> cyclotomic(int n) {
  vector<long> p(n + 1, 0); p[0] = -1; p[n] = 1;
  for (int d = 1; d < n; d++) if (n % d == 0) {
    vector<long> q = cyclotomic(d), r; int a = p.size() - 1, b = q.size() - 1; r.assign(a - b + 1, 0);
    for (int i = a - b; i >= 0; i--) { r[i] = p[i + b]; for (int j = 0; j <= b; j++) p[i + j] -= r[i] * q[j]; }
    p = r; }
  return p;
}
int main(int c, char **a) {
  int n = atoi(a[1]), k = atoi(a[2]); size_t cap = atof(a[3]); double M = atof(a[4]); M = M * M / 4;
  bool im = !strcmp(a[5], "im"); double y0 = atof(a[6]); mt19937_64 g(atol(a[7]));
  vector<long> P = cyclotomic(n), v; int d = P.size() - 1; v.assign(d, 0); v[0] = 1;
  vector<u64> w(d), H(n), G(n); vector<double> X(n), Y(n); for (auto &t : w) t = g();
  for (int j = 0; j < n; j++) {
    H[j] = 0; for (int i = 0; i < d; i++) H[j] += (u64)v[i] * w[i];
    double C = cos(2 * M_PI * j / n), S = sin(2 * M_PI * j / n); X[j] = im ? C : S; Y[j] = im ? S : C;
    long t = v[d - 1]; for (int i = d - 1; i > 0; i--) v[i] = v[i - 1] - t * P[i]; v[0] = -t * P[0]; }
  for (int j = 0; j < n; j++) G[j] = im ? H[j] - H[(n - j) % n] : H[j] + H[(n - j) % n];
  auto pair2 = [](double dx, double y, double z) {  // least R^2 for points (t, y), (t + dx, z)
    double m = max(y * y, z * z); if (fabs(dx) < 1e-12) return m;
    double t = (y * y - z * z - dx * dx) / (2 * dx);
    return t * (t + dx) <= 0 ? t * t + y * y : m; };
  auto weight = [&](const Node &q) { double x[K + 1], y[K + 1], m = 0; x[0] = 0; y[0] = q.y; int s = q.side;
    for (int i = 0; i < k; i++) { x[i + 1] = x[i] + s * X[q.s[i]]; y[i + 1] = y[i] + s * Y[q.s[i]]; s = -s; }
    for (int i = 0; i <= k; i++) for (int j = 0; j < i; j++) m = max(m, pair2(x[i] - x[j], y[j], y[i]));
    return m; };
  auto key = [&](const Node &q) { u64 z = q.h * 2 + (q.side > 0); for (int i = 0; i < k; i++) { z = (z ^ (z >> 29)) * 0xbf58476d1ce4e5b9ull + q.s[i] + 1; } return z ^ (z >> 32); };
  unordered_set<u64> S, D; priority_queue<Node> Q; vector<double> acc; u64 h0 = g();
  // all blocks of k steps from y0
  { Node q; memset(&q, 0, sizeof q); q.y = y0; q.h = h0; q.side = 1; 
    // depth first, pruned: the weight of a block only grows with its length
    int full = k; auto rec = [&](auto &&self, int i) -> void {
      if (i) { k = i; q.w = weight(q); k = full; if (q.w > M) return; }
      if (i == full) { if (S.insert(key(q)).second) Q.push(q); return; }
      for (int j = 0; j < n; j++) if (!i || j != q.s[i - 1]) { q.s[i] = j; self(self, i + 1); } };
    rec(rec, 0); }
  size_t N = 0;
  while (!Q.empty() && N < cap) {
    Node u = Q.top(); Q.pop(); N++; acc.push_back(u.w); D.insert(u.h * 2 + (u.side > 0));
    for (int dir = 0; dir < 2; dir++) for (int j = 0; j < n; j++) { Node q = u; q.side = -u.side;
      if (dir) { if (j == u.s[k - 1]) continue; int f = u.s[0]; q.y += u.side * Y[f]; q.h += (u64)(long)u.side * G[f];
        for (int i = 0; i + 1 < k; i++) q.s[i] = u.s[i + 1]; q.s[k - 1] = j; }
      else { if (j == u.s[0]) continue; q.y += u.side * Y[j]; q.h += (u64)(long)u.side * G[j]; // earlier point: y - q.side * Y = y + u.side * Y
        for (int i = k - 1; i > 0; i--) q.s[i] = u.s[i - 1]; q.s[0] = j; }
      q.w = weight(q); if (q.w <= M && S.insert(key(q)).second) Q.push(q); } }
  if (Q.empty()) { printf("n=%d k=%d exhausted blocks=%zu values=%zu\n", n, k, N, D.size()); return 0; }
  double m = 0; size_t i = N; double t2 = 0, t4 = 0; while (i--) { m = max(m, acc[i]); if (i == N / 2) t2 = m; if (i == N / 4) t4 = m; }
  printf("n=%d k=%d %s blocks=%zu values=%zu tail(N/4)=%.7f tail(N/2)=%.7f\n", n, k, a[5], N, D.size(), 2 * sqrt(t4), 2 * sqrt(t2));
}

// Breadth-first cluster of one point of Z[zeta_n] in the switch graph, with certified decisions.
// Authors: Eric Vergo, Claude
// usage: python3 cluster_input.py n r c0,c1,... | ./cluster cap
//
// Positions are 64-bit integers in units of 2^-62. The roots and the seed are rounded once and steps
// are exact in these units, so a point at depth D has a coordinate error of at most (D+1)/2 units and
// a norm error below D+1 units. The program prints this bound and the least distance | |x| - R | over
// all decisions; if the distance is larger, every decision is correct. Points are recognised by a
// 64-bit linear hash of their coordinates. A collision can only lose points, so a count at the cap
// is a true lower bound; "finite" relies on the absence of collisions. For a finite cluster without
// loops, n|C| - edges is the number of points of the physical orbit (blocks minus shared points).
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
typedef uint64_t u64; typedef __int128 i128;
struct Set {
  vector<u64> t; size_t n = 0, m;
  Set() : t(size_t(1) << 24, 0), m((size_t(1) << 24) - 1) {}
  static u64 mix(u64 x) { x ^= x >> 31; x *= 0x9e3779b97f4a7c15ull; x ^= x >> 29; return x; }
  bool insert(u64 k) {
    if (!k) k = 1;
    if (4 * n > 3 * m) { vector<u64> o; o.swap(t); m = 2 * m + 1; t.assign(m + 1, 0);
      for (u64 x : o) if (x) { size_t i = mix(x) & m; while (t[i]) i = (i + 1) & m; t[i] = x; } }
    size_t i = mix(k) & m;
    while (t[i]) { if (t[i] == k) return false; i = (i + 1) & m; }
    t[i] = k; n++; return true;
  }
};
static vector<long> cyclotomic(int n) {
  vector<long> p(n + 1, 0); p[0] = -1; p[n] = 1;
  for (int d = 1; d < n; d++) if (n % d == 0) {
    vector<long> q = cyclotomic(d); int a = p.size() - 1, b = q.size() - 1; vector<long> r(a - b + 1, 0);
    for (int i = a - b; i >= 0; i--) { r[i] = p[i + b]; for (int j = 0; j <= b; j++) p[i + j] -= r[i] * q[j]; }
    p = r; }
  return p;
}
struct P { int64_t x, y; u64 h; };
int main(int argc, char **argv) {
  size_t cap = atof(argv[1]); int n, d; long long hi, l1; unsigned long long lo; P s;
  if (scanf("%d %d %lld %llu %lld", &n, &d, &hi, &lo, &l1) != 5) return 1;
  i128 M = ((i128)hi << 64) + lo; if (scanf("%lld %lld", (long long *)&s.x, (long long *)&s.y) != 2) return 1;
  vector<P> E(n); for (auto &e : E) if (scanf("%lld %lld", (long long *)&e.x, (long long *)&e.y) != 2) return 1;
  vector<long> f = cyclotomic(n), v(d, 0); if ((int)f.size() != d + 1) return 1;
  mt19937_64 g(1); vector<u64> w(d); for (auto &t : w) t = g();
  s.h = 0; for (int i = 0; i < d; i++) { long c; if (scanf("%ld", &c) != 1) return 1; s.h += (u64)c * w[i]; }
  v[0] = 1; for (auto &e : E) { e.h = 0; for (int i = 0; i < d; i++) e.h += (u64)v[i] * w[i];
    long t = v[d - 1]; for (int i = d - 1; i > 0; i--) v[i] = v[i - 1] - t * f[i]; v[0] = -t * f[0]; }
  auto norm2 = [](const P &p) { return (i128)p.x * p.x + (i128)p.y * p.y; };
  double least = 1e300, R = sqrt((double)M); if (norm2(s) > M) { puts("seed outside"); return 0; }
  Set S; vector<P> q{s}; S.insert(s.h); size_t depth = 0, end = 1, i = 0, deg = 0;
  // |root| + |x| can reach 1 + R < 2, so a neighbour's coordinates fit in 64 bits.
  for (; i < q.size() && q.size() < cap; i++) { if (i == end) { depth++; end = q.size(); }
    for (const P &e : E) { P z{e.x - q[i].x, e.y - q[i].y, e.h - q[i].h}; i128 t = norm2(z) - M;
      least = min(least, fabs((double)t) / (2 * R)); if (t > 0) continue; deg++; if (S.insert(z.h)) q.push_back(z); } }
  double u = ldexp(1, -62); bool ok = least > depth + 3;
  printf("n=%d r=%.12f cluster %s %zu, depth %zu, least margin %.2e, rounding bound %.2e, decisions %s", n,
         2 * R * u, i == q.size() ? "finite" : "at least (cap reached)", q.size(), depth, least * u, (depth + 3) * u, ok ? "certified" : "NOT certified");
  if (i == q.size()) printf(", cycle rank %zu, n|C| - edges = %zu", deg / 2 + 1 - i, n * i - deg / 2);
  puts("");
}

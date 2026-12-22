// Breadth-first cluster C of one point of Z[zeta_n] in the switch graph, with certified decisions.
// Authors: Eric Vergo, Claude
// usage: python3 cluster_input.py n r c0,c1,... | ./cluster cap        (0 < r < 2)
//
// Positions are 64-bit integers in units of 2^-62. The roots and the seed are rounded once and steps
// are exact in these units, so a point at depth D has a coordinate error of at most (D+1)/2 units and
// a norm error below D+1 units. The program prints this bound and the least distance | |x| - R | over
// all decisions; if the distance is larger, every decision is correct.
//
// Points are recognised by the value of their coordinate polynomial at an element of order n modulo a
// 61-bit prime. A collision can only lose points, so a count at the cap is a true lower bound;
// "finite" relies on the absence of collisions.
//
// Size of the physical orbit of 2x - 1 (proof in notes/percolation.md, Section 3). Rotates have equal
// n-th powers of the hash and equal norms, so "no rotates" is certain. If no two points found are rotates of each
// other, the orbit has at least n/2 points per point found. If moreover C is finite, bipartite and
// does not contain 0, the orbit has exactly n|C| - edges points. Without these conditions both fail.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef uint64_t u64; typedef __int128 i128;
struct Set {
  vector<u64> t; size_t n = 0, m;
  Set() : t(size_t(1) << 24, 0), m((size_t(1) << 24) - 1) {}
  static u64 mix(u64 x) { x ^= x >> 31; x *= 0x9e3779b97f4a7c15ull; x ^= x >> 29; return x; }
  bool has(u64 k) const { k++; size_t i = mix(k) & m; while (t[i]) { if (t[i] == k) return true; i = (i + 1) & m; } return false; }
  bool insert(u64 k) {
    k++;
    if (4 * n > 3 * m) { vector<u64> o; o.swap(t); m = 2 * m + 1; t.assign(m + 1, 0);
      for (u64 x : o) if (x) { size_t i = mix(x) & m; while (t[i]) i = (i + 1) & m; t[i] = x; } }
    size_t i = mix(k) & m;
    while (t[i]) { if (t[i] == k) return false; i = (i + 1) & m; }
    t[i] = k; n++; return true;
  }
};
static u64 mul(u64 a, u64 b, u64 p) { return (unsigned __int128)a * b % p; }
static u64 power(u64 a, u64 e, u64 p) { u64 r = 1; for (; e; e >>= 1, a = mul(a, a, p)) if (e & 1) r = mul(r, a, p); return r; }
static bool prime(u64 p) {  // Miller-Rabin; these bases decide all 64-bit numbers
  u64 d = p - 1; int s = 0; while (d % 2 == 0) d /= 2, s++;
  for (u64 a : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) { u64 x = power(a, d, p); if (x == 1 || x == p - 1) continue;
    int i = 1; for (; i < s; i++) { x = mul(x, x, p); if (x == p - 1) break; } if (i >= s) return false; }
  return true;
}
struct P { int64_t x, y; u64 h; };
int main(int argc, char **argv) {
  if (argc != 2) { fputs("usage: cluster cap\n", stderr); return 1; }
  size_t cap = atof(argv[1]); int n, d; long long hi, l1, X, Y; unsigned long long lo; P s;
  if (scanf("%d %d %lld %llu %lld", &n, &d, &hi, &lo, &l1) != 5 || n < 3 || cap < 1) { fputs("bad input\n", stderr); return 1; }
  // R < 1: |root| + |x| < 2, so a neighbour's coordinates fit in 64 bits.
  if (hi < 0 || hi >= 1ll << 60) { fputs("need 0 < r < 2\n", stderr); return 1; }
  i128 M = ((i128)hi << 64) + lo; if (scanf("%lld %lld", &X, &Y) != 2) return 1;
  s.x = X; s.y = Y; vector<P> E(n); for (auto &e : E) { if (scanf("%lld %lld", &X, &Y) != 2) return 1; e.x = X; e.y = Y; }
  u64 p = ((1ull << 61) - 1) / n * n + 1, g = 1; while (!prime(p)) p -= n;
  for (u64 a = 2;; a++) { g = power(a, (p - 1) / n, p); bool ok = true; for (int q = 1; q < n; q++) if (n % q == 0 && power(g, q, p) == 1) ok = false; if (ok) break; }
  s.h = 0; for (int i = 0; i < d; i++) { long c; if (scanf("%ld", &c) != 1) return 1; u64 c1 = c < 0 ? p - (u64)(-c) : (u64)c; s.h = (s.h + mul(c1, power(g, i, p), p)) % p; }
  for (int k = 0; k < n; k++) E[k].h = power(g, k, p);
  auto norm2 = [](const P &a) { return (i128)a.x * a.x + (i128)a.y * a.y; };
  auto step = [p](const P &e, const P &a) { return P{e.x - a.x, e.y - a.y, e.h >= a.h ? e.h - a.h : e.h + p - a.h}; };
  double least = 1e300, R = sqrt((double)M); if (norm2(s) > M) { fputs("seed outside\n", stderr); return 1; }
  vector<P> q{s}; vector<size_t> level{0, 1}; size_t i = 0, deg = 0;  // level[k]: first index at depth k
  { Set S; S.insert(s.h);
    for (; i < q.size() && q.size() < cap; i++) { if (i == level.back()) level.push_back(q.size());
      for (const P &e : E) { P z = step(e, q[i]); i128 t = norm2(z) - M;
        least = min(least, fabs((double)t) / (2 * R)); if (t > 0) continue; deg++; if (S.insert(z.h)) q.push_back(z); } } }
  size_t N = q.size(), depth = level.size() - 2; bool fin = i == N, rot = false, zero = false, odd = false;
  double u = ldexp(1, -62); bool ok = least > depth + 3;
  printf("n=%d r=%.12f cluster %s %zu, depth %zu, least margin %.2e, rounding bound %.2e, decisions %s", n,
         2 * R * u, fin ? "finite" : "at least (cap reached)", N, depth, least * u, (depth + 3) * u, ok ? "certified" : "NOT certified");
  // Rotates also have equal norms, which excludes chance matches of the n-th powers.
  { Set T; for (size_t j = 0; j < N && !rot; j++) { const P &a = q[j]; if (a.h == 0) zero = true; u64 k = power(a.h, n, p); if (T.insert(k)) continue;
      for (size_t l = 0; l < j && !rot; l++) if (power(q[l].h, n, p) == k && fabs((double)(norm2(q[l]) - norm2(a))) / R < 4 * (depth + 3.0)) rot = true; } }
  if (fin) { Set even; size_t k = 0; auto side = [&](size_t j) { while (k + 1 < level.size() && j >= level[k + 1]) k++; return k % 2 == 0; };
    for (size_t j = 0; j < N; j++) if (side(j)) even.insert(q[j].h);
    k = 0; for (size_t j = 0; j < N && !odd; j++) { bool a = side(j); for (const P &e : E) { P z = step(e, q[j]); if (norm2(z) <= M && even.has(z.h) == a) { odd = true; break; } } }
    printf(", edges %zu%s", deg / 2, odd ? " (loops count half), odd closed walk" : ", bipartite"); }
  printf(", %s", rot ? "rotates present" : "no rotates");
  if (fin && !rot && !odd && !zero) printf(", orbit exactly %zu", n * N - deg / 2);
  else if (!rot && !zero) printf(", orbit at least %zu", n * N / 2);
  puts("");
}

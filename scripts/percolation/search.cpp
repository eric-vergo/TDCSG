// Many-seed search for the lowest infinite-looking region of the switch graph of GG_n.
// Authors: Eric Vergo, Claude
//
// Seeds are random points of Z[zeta_n] (small coefficients) in the disk with a neighbour at rmax, so
// every point found is exact and can be given to tdcsg-orbit.
//
//   ./search scan n rmax seeds steps keep steps2 hashseed
//       invasion of `steps` steps from every seed; the `keep` lowest runs are continued from their
//       last accepted point for steps2 steps. Lines "seed i estimate" and
//       "cont i estimate1 estimate2 coefficients": an estimate is the greatest r = 2|x| accepted
//       after a quarter of the steps, and the coefficients (power basis) are those of the last accepted
//       point x of the first run. "small N": a run whose component at rmax is finite, with N points.
//   ./search cluster n r cap c0,c1,...
//       breadth-first cluster of an exact point at radius r; also prints the least | |x| - r/2 |
//       over all membership decisions, to be compared with the rounding error.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <queue>
#include <random>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u64;
struct Set {
  vector<u64> t; size_t n = 0, m;
  explicit Set(int b = 20) : t(size_t(1) << b, 0), m((size_t(1) << b) - 1) {}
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
    vector<long> q = cyclotomic(d), r; int a = p.size() - 1, b = q.size() - 1; r.assign(a - b + 1, 0);
    for (int i = a - b; i >= 0; i--) { r[i] = p[i + b]; for (int j = 0; j <= b; j++) p[i + j] -= r[i] * q[j]; }
    p = r; }
  return p;
}
struct Node { double w, x, y; u64 h; uint32_t id; bool operator<(const Node &o) const { return w > o.w; } };
int n, d; vector<vector<long>> E; vector<u64> w, H; vector<double> X, Y;
typedef vector<long> V;
static void place(const V &c, double &x, double &y, u64 &h) { x = y = 0; h = 0; for (int i = 0; i < d; i++) { x += c[i] * X[i]; y += c[i] * Y[i]; h += (u64)c[i] * w[i]; } }
struct Out { double est; size_t small; V last; };
static Out invade(const V &c0, size_t steps, double rmax, bool track) {
  double M = rmax * rmax / 4; Node s; place(c0, s.x, s.y, s.h); s.w = s.x * s.x + s.y * s.y; s.id = 0;
  Set S; priority_queue<Node> Q; vector<uint32_t> par{0}; vector<unsigned char> dir{0}; Q.push(s); S.insert(s.h);
  size_t N = 0; double m = 0; uint32_t last = 0;
  while (!Q.empty() && N < steps) { Node u = Q.top(); Q.pop(); N++; if (N > steps / 4) m = max(m, u.w); last = u.id;
    double rho = sqrt(u.w), cs = rho > 0 ? (1 + u.w - M) / (2 * rho) : 2; if (cs > 1) continue;
    double th = atan2(u.y, u.x), al = cs <= -1 ? M_PI : acos(cs);
    int lo = (int)ceil((th - al) * n / (2 * M_PI) - 1e-6), hi = (int)floor((th + al) * n / (2 * M_PI) + 1e-6); if (hi - lo >= n) hi = lo + n - 1;
    for (int k = lo; k <= hi; k++) { int j = ((k % n) + n) % n; double x = X[j] - u.x, y = Y[j] - u.y, q = x * x + y * y; if (q > M) continue;
      u64 h = H[j] - u.h; if (!S.insert(h)) continue; uint32_t id = 0; if (track) { id = par.size(); par.push_back(u.id); dir.push_back(j); } Q.push({q, x, y, h, id}); } }
  Out o; o.small = Q.empty() ? N : 0; o.est = 2 * sqrt(m); o.last = c0;
  if (track) { vector<int> path; for (uint32_t i = last; i; i = par[i]) path.push_back(dir[i]); reverse(path.begin(), path.end());
    for (int j : path) for (int i = 0; i < d; i++) o.last[i] = E[j][i] - o.last[i]; }
  return o;
}
int main(int argc, char **a) {
  string mode = a[1]; n = atoi(a[2]); double r = atof(a[3]); mt19937_64 g(mode == "scan" ? atol(a[8]) : 1);
  vector<long> P = cyclotomic(n); d = P.size() - 1; V v(d, 0); v[0] = 1; w.resize(d); for (auto &t : w) t = g();
  for (int k = 0; k < n; k++) { E.push_back(v); u64 h = 0; for (int i = 0; i < d; i++) h += (u64)v[i] * w[i]; H.push_back(h); X.push_back(cos(2 * M_PI * k / n)); Y.push_back(sin(2 * M_PI * k / n));
    long t = v[d - 1]; for (int i = d - 1; i > 0; i--) v[i] = v[i - 1] - t * P[i]; v[0] = -t * P[0]; }
  if (mode == "cluster") { size_t cap = atof(a[4]); V c; stringstream s(a[5]); string t; while (getline(s, t, ',')) c.push_back(atol(t.c_str())); c.resize(d, 0);
    double R = r / 2, M = R * R, gap = 1; Set S(24); struct Q3 { double x, y; u64 h; }; vector<Q3> q; Q3 p; place(c, p.x, p.y, p.h); if (p.x * p.x + p.y * p.y > M) { puts("seed outside"); return 0; }
    q.push_back(p); S.insert(p.h); size_t i = 0; for (; i < q.size() && q.size() < cap; i++) for (int k = 0; k < n; k++) { Q3 z{X[k] - q[i].x, Y[k] - q[i].y, H[k] - q[i].h}; double e = z.x * z.x + z.y * z.y;
      gap = min(gap, fabs(sqrt(e) - R)); if (e <= M && S.insert(z.h)) q.push_back(z); }
    printf("n=%d r=%.10f cluster=%zu %s least margin %.1e\n", n, r, q.size(), i == q.size() ? "finite" : "cap", gap); return 0; }
  int T = atoi(a[4]); size_t st = atof(a[5]), st2 = atof(a[7]); int keep = atoi(a[6]); vector<pair<double, int>> E1; vector<V> L(T); double R = r / 2;
  for (int i = 0; i < T; i++) { V c(d); while (1) { for (auto &z : c) z = (long)(g() % 7) - 3; double x, y; u64 h; place(c, x, y, h); if (x * x + y * y > R * R) continue;
      bool ok = false; for (int k = 0; k < n; k++) if (hypot(X[k] - x, Y[k] - y) <= R) ok = true; if (ok) break; }
    Out o = invade(c, st, r, true); if (o.small) { printf("n %d small %zu\n", n, o.small); continue; } printf("n %d seed %d %.10f\n", n, i, o.est); E1.push_back({o.est, i}); L[i] = o.last; }
  sort(E1.begin(), E1.end());
  for (int j = 0; j < keep && j < (int)E1.size(); j++) { int i = E1[j].second; Out o = invade(L[i], st2, r, false);
    printf("n %d cont %d %.10f %s%.10f ", n, i, E1[j].first, o.small ? "small" : "", o.est); for (int k = 0; k < d; k++) printf("%s%ld", k ? "," : "", L[i][k]); puts(""); }
}

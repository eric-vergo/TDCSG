// Orbits of lattice points under words in a and b, with exact integer disk and line tests.
//
// Points are x0 + x1 z + x2 z^2 + x3 z^3 with z = exp(2 pi i/m), m = n for n = 5, 8, 12 and m = 5 for
// n = 10. The turns are clockwise by 2 pi/n and the disks are closed, as in the Lean library. The
// squared radius is (p + q t)/d with t = golden ratio (n = 5, 10), sqrt 2 (n = 8), sqrt 3 (n = 12).
// WORD is the list of exponents of a, b, a, b, ..., applied from left to right: 1,2 is ab^2.
//
//   exact_orbit orbit n p q d WORD x0 x1 x2 x3 cap
//       Follow one orbit; print the largest absolute value of the conjugate coordinate at 10^k steps.
//   exact_orbit scan  n p q d L box cap [i]
//       For every word with L syllables (L even) take the starting points with |xk| <= box in the two
//       disks; among the orbits open after cap steps print the one whose conjugate coordinate grows
//       most over the last factor 10 of steps. An exchange of two segments gives a factor 10.
//       With i only the words that start with a^i.
//   exact_orbit line  n p q d WORD x0 x1 x2 x3 cap e      (e in steps of 1/2)
//       Returns of the orbit to the line through the starting point with direction exp(i pi e/n), by
//       a translation: number of steps, displacement, its coefficients, count, range of positions.
//
// Squared critical radii (p q d): n=5: 3 1 1;  n=8: 10 -5 1;  n=10: 4 -1 1;  n=12: 40 -22 1.
// Rational radii: r = 2.6 is 676 0 100. Limits: d <= 2^20, |p|, |q| <= 2^60, coordinates <= 2^40.
// "open" after cap steps is an observation, not a proof that the orbit is infinite.
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <tuple>
#include <vector>
typedef long long ll;
typedef __int128 LL;
typedef std::array<ll, 4> V;
static int n, D;
static LL P, Q, den;

// Limits. With |xk| <= 2^40, d <= 2^20 and |p|, |q| <= 2^60 the numbers a, b below stay under 2^107,
// and their squares are compared in 256 bits. The program stops if a limit is exceeded.
static const ll MAX_X = 1LL << 40, MAX_D = 1LL << 20, MAX_PQ = 1LL << 60;

struct Wide { unsigned __int128 hi, lo; };
static Wide square_times(LL x, unsigned m) {  // m x^2 for |x| < 2^107, m <= 5
  typedef unsigned __int128 U;
  U u = x < 0 ? -(U)x : (U)x, mask = ~(unsigned long long)0;
  U l = u & mask, h = u >> 64, ll2 = l * l, lh = l * h, hh = h * h;
  U mid = (ll2 >> 64) + 2 * (lh & mask);
  U limb[4] = {ll2 & mask, mid & mask, 0, 0};
  U t = (mid >> 64) + 2 * (lh >> 64) + (hh & mask);
  limb[2] = t & mask;
  limb[3] = (t >> 64) + (hh >> 64);
  U carry = 0;
  for (U &d : limb) { d = d * m + carry; carry = d >> 64; d &= mask; }
  return {limb[3] << 64 | limb[2], limb[1] << 64 | limb[0]};
}
// sign of a + b sqrt(D)
static int sgn(LL a, LL b) {
  if (a >= 0 && b >= 0) return a > 0 || b > 0;
  if (a <= 0 && b <= 0) return -1;
  const LL small = (LL)1 << 62;
  int s;
  if (a < small && a > -small && b < small && b > -small) {
    LL u = a * a, v = b * b * D;
    s = u > v ? 1 : u < v ? -1 : 0;
  } else {
    Wide u = square_times(a, 1), v = square_times(b, D);
    s = u.hi != v.hi ? (u.hi > v.hi ? 1 : -1) : u.lo != v.lo ? (u.lo > v.lo ? 1 : -1) : 0;
  }
  return a > 0 ? s : -s;
}
static bool inside(const V &x) {
  for (ll t : x) if (t > MAX_X || t < -MAX_X) { fprintf(stderr, "coordinate beyond 2^40\n"); exit(2); }
  LL c0 = 0, c1 = 0, c2 = 0, c3 = (LL)x[0] * x[3];
  for (int k = 0; k < 4; k++) c0 += (LL)x[k] * x[k];
  for (int k = 0; k < 3; k++) c1 += (LL)x[k] * x[k + 1];
  for (int k = 0; k < 2; k++) c2 += (LL)x[k] * x[k + 2];
  LL a, b;
  if (n == 5 || n == 10) { a = c0 - c1; b = c1 - c2 - c3; }
  else if (n == 8) { a = c0; b = c1 - c3; }
  else { a = c0 + c2; b = c1; }
  a = a * den - P; b = b * den - Q;
  return (D == 5 ? sgn(2 * a + b, b) : sgn(a, b)) <= 0;
}
static V turn(const V &x) {  // multiply by exp(-2 pi i/n)
  ll t = x[0];
  if (n == 8) return {x[1], x[2], x[3], -t};
  if (n == 12) return {x[1], x[2] + t, x[3], -t};
  if (n == 5) return {x[1] - t, x[2] - t, x[3] - t, -t};
  // n = 10: exp(-2 pi i/10) = -z^2
  V y = x;
  for (int k = 0; k < 2; k++) { ll s = y[3]; y = {-s, y[0] - s, y[1] - s, y[2] - s}; }
  for (ll &c : y) c = -c;
  return y;
}
static double conjugate(const V &x) {
  int m = n == 10 ? 5 : n, e = n == 8 ? 3 : n == 12 ? 5 : 2;
  static std::complex<double> w[4];
  static bool init = false;
  if (!init) { for (int k = 0; k < 4; k++) w[k] = std::polar(1.0, 2 * M_PI * e * k / m); init = true; }
  std::complex<double> s = 0;
  for (int k = 0; k < 4; k++) s += w[k] * (double)x[k];
  return std::abs(s);
}
static std::vector<int> word;
static V step(V x) {
  for (size_t k = 0; k < word.size(); k++) {
    ll s = k % 2 ? 1 : -1;
    x[0] -= s;
    if (inside(x)) for (int q = 0; q < word[k]; q++) x = turn(x);
    x[0] += s;
  }
  return x;
}
static std::complex<double> value(const V &x) {
  int m = n == 10 ? 5 : n;
  std::complex<long double> s = 0;
  for (int k = 0; k < 4; k++) s += std::polar(1.0L, 2 * acosl(-1.0L) * k / m) * (long double)x[k];
  return {(double)s.real(), (double)s.imag()};
}
static V times_z(const V &x) {  // multiply by z
  ll t = x[3];
  if (n == 8) return {-t, x[0], x[1], x[2]};
  if (n == 12) return {-t, x[0], x[1] + t, x[2]};
  return {-t, x[0] - t, x[1] - t, x[2] - t};
}
// Is w real multiple of exp(i pi h/(2n))? Equivalent to w = exp(i pi h/n) conj(w), tested in the ring.
static bool on_line(const V &w, int h) {
  int m = n == 10 ? 5 : n, k, sign = 1;  // exp(i pi h/n) = sign z^k
  if (n == 5) { h = ((h % 10) + 10) % 10; if (h % 2) { sign = -1; h += 5; } k = h / 2; }
  else {
    if (h % 2) return w == V{0, 0, 0, 0};  // exp(i pi h/n) is not in the field
    h /= 2; h = ((h % n) + n) % n;
    if (n == 10) { if (h % 2) { sign = -1; h += 5; } h /= 2; }
    k = h;
  }
  V s = {0, 0, 0, 0};
  for (int j = 0; j < 4; j++) {
    V t = {w[j], 0, 0, 0};
    for (int q = (k - j + 2 * m) % m; q > 0; q--) t = times_z(t);
    for (int q = 0; q < 4; q++) s[q] += sign * t[q];
  }
  return s == w;
}
struct Run { bool open; double growth; std::string text; };
static Run follow(V s, ll cap) {
  V x = s; double m = 0, m0 = 1; ll next = 1000; char buf[80]; std::string out;
  for (ll k = 1; k <= cap; k++) {
    x = step(x);
    if (x == s) { snprintf(buf, 80, " closed after %lld steps", k); return {false, 0, out + buf}; }
    m = std::max(m, conjugate(x));
    if (k == cap / 10) m0 = m;
    if (k == next || k == cap) {
      snprintf(buf, 80, " %.0e:%.3g", (double)k, m); out += buf;
      if (k == next) next *= 10;
    }
  }
  snprintf(buf, 80, " open, last factor %.2f", m / m0);
  return {true, m / m0, out + buf};
}
static V point(char **v) { V s; for (int k = 0; k < 4; k++) s[k] = atoll(v[k]); return s; }
static std::string name() {
  std::string s;
  for (size_t k = 0; k < word.size(); k++) s += (k ? "," : "") + std::to_string(word[k]);
  return s;
}
int main(int c, char **v) {
  if (c < 9) { fprintf(stderr, "see the head of the source for usage\n"); return 1; }
  std::string mode = v[1];
  n = atoi(v[2]); P = atoll(v[3]); Q = atoll(v[4]); den = atoll(v[5]);
  if (n != 5 && n != 8 && n != 10 && n != 12) return 1;
  if (den < 1 || den > MAX_D || P > MAX_PQ || P < -MAX_PQ || Q > MAX_PQ || Q < -MAX_PQ) {
    fprintf(stderr, "radius beyond the limits\n"); return 1;
  }
  D = n == 8 ? 2 : n == 12 ? 3 : 5;
  if (mode != "scan") for (char *t = strtok(strdup(v[6]), ","); t; t = strtok(nullptr, ",")) word.push_back(atoi(t));
  if (mode == "orbit" && c == 12) {
    V s = point(v + 7);
    printf("n=%d word %s start (%lld,%lld,%lld,%lld)%s\n", n, v[6], s[0], s[1], s[2], s[3],
      follow(s, atoll(v[11])).text.c_str());
  } else if (mode == "scan") {
    int L = atoi(v[6]), B = atoi(v[7]); ll cap = atoll(v[8]); int count = 0;
    std::vector<V> seeds;
    for (int a = -B; a <= B; a++) for (int b = -B; b <= B; b++) for (int e = -B; e <= B; e++)
      for (int f = -B; f <= B; f++) {
        V l = {a + 1, b, e, f}, r = {a - 1, b, e, f};
        if (inside(l) || inside(r)) seeds.push_back({a, b, e, f});
      }
    int first = c > 9 ? atoi(v[9]) : 0;
    word.assign(L, 1);
    if (first) word[0] = first;
    while (true) {
      Run best{false, 0, ""}; V bs{};
      for (const V &s : seeds) { Run r = follow(s, cap); if (r.open && r.growth > best.growth) { best = r; bs = s; } }
      if (best.open) {
        count++;
        printf("%s start (%lld,%lld,%lld,%lld)%s\n", name().c_str(), bs[0], bs[1], bs[2], bs[3], best.text.c_str());
        fflush(stdout);
      }
      int k = L - 1;
      while (k >= 0 && word[k] == n - 1) word[k--] = 1;
      if (k < (first ? 1 : 0)) break;
      word[k]++;
    }
    printf("n=%d L=%d box %d (%zu starts) cap %lld: %d words with an open orbit\n", n, L, B, seeds.size(), cap, count);
  } else if (mode == "line" && c == 13) {
    V s = point(v + 7), x = s, y = s; ll cap = atoll(v[11]), last = 0; double e = atof(v[12]), pt = 0;
    std::complex<double> z0 = value(s), u = std::polar(1.0, M_PI * e / n);
    struct T { ll count; double lo, hi, move; };
    std::map<std::pair<ll, V>, T> types;
    int turned = 0, half = (int)std::lround(2 * e);
    for (ll k = 1; k <= cap; k++) {
      for (size_t q = 0; q < word.size(); q++) {
        ll t = q % 2 ? 1 : -1;
        x[0] -= t;
        if (inside(x)) { for (int w = 0; w < word[q]; w++) x = turn(x); turned = (turned + word[q]) % n; }
        x[0] += t;
      }
      if (turned) continue;
      std::complex<double> z = (value(x) - z0) * std::conj(u);
      if (!on_line({x[0] - s[0], x[1] - s[1], x[2] - s[2], x[3] - s[3]}, half)) continue;
      V by = {x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3]};
      T &t = types.try_emplace({k - last, by}, T{0, pt, pt, z.real() - pt}).first->second;
      t.count++; t.lo = std::min(t.lo, pt); t.hi = std::max(t.hi, pt);
      last = k; pt = z.real(); y = x;
      if (x == s) break;
    }
    for (auto &t : types) printf("steps %lld displacement %.6f (%lld,%lld,%lld,%lld) count %lld positions [%.6f, %.6f]\n",
      t.first.first, t.second.move,
      t.first.second[0], t.first.second[1], t.first.second[2], t.first.second[3], t.second.count, t.second.lo, t.second.hi);
    printf("%zu types\n", types.size());
  } else return 1;
}

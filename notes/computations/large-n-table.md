# The large-n entries of the critical-radius table

Authors: Eric Vergo and Claude (Anthropic).

**Question.** The paper's Appendix A gives r_c(33) = 1.035512, which equals the touching radius
g(33) = |2 − ζ₃₃| = 1.035512053 to six decimals, and for n ≥ 79 every entry equals g(n) to rounding
([`experiments.md`](experiments.md), E1b). At r = g(33) every orbit tested with the exact engine is finite.
Are there starting points with very large orbits at the table radius? The table is the work of the
repository owner and coauthors; the aim is to record what the exact computation does and does not see.

**Answer.** Yes, for the ten orders tested (n = 27, 29, 31, 33, 35, 40, 41, 53, 80, 81), where for n = 31
"at the table radius" means within 10⁻⁶ of it. They can be rare, and short sums of roots of unity do not find
them for n = 31, 33, 35, 40, 41. A random search in ℤ[ζ_n] does ([`percolation.md`](../percolation.md), Section 3).
The computations support these entries to about 10⁻⁶, and to the printed precision except at n = 31. They
prove no entry, because no finite search shows that an orbit is infinite.

**Status.** All numbers are **[computed]** with exact or certified membership (commands at the end).
"Finite" means an exhausted search; "cap" means the cap was reached and nothing is claimed about
finiteness. The paper imaged points with at least 10¹⁰ images; the caps here are 2·10⁶ to 10⁸. The
searches with short sums, near-point clouds and grids were independently refereed
([`referee-report-engine-campaign.md`](referee-report-engine-campaign.md), which lists what was
reproduced and what was not checked). The random search was refereed in
[`referee-report-percolation.md`](../proofs/referee-report-percolation.md), which found the low n = 33 region.

## Summary

1. **n = 33, at g and just above.** About 6 260 distinct starting points were tested, not all at
   every radius (see the table below): every signed sum of up to five 33rd roots of unity in the lens
   (one per symmetry class; at r² = g² and g² + 10⁻⁵, the four-root sums also at g² + 10⁻⁷ and
   g² + 10⁻⁶), generic points near the touching points a(0), b(0) and near the lens corners (at all
   four radii), and a grid of generic points along the lens axis (at g² and g² + 10⁻⁵); r − g is at
   most 4.8·10⁻⁶. **Every tested orbit, at the tested radii, is finite.** The largest has 65 089
   points at g (the origin's) and 78 529 at g² + 10⁻⁵.
2. **The first caps for n = 33.** Sweeping the seven largest lens orbits upward from g, the
   earliest reaches the cap of 6·10⁷ at r² − g² = 2.843·10⁻⁵ (r − g = 1.37·10⁻⁵), right after a finite
   orbit of 18 057 213 points; the others reach it between 4.0·10⁻⁵ and 1.5·10⁻⁴. All of this is far
   above the table's resolution of about 5·10⁻⁷. The earliest cap comes closer to g the more points
   are searched (r − g = 3.8·10⁻⁵ for the best four-root point, 1.37·10⁻⁵ for the best five-root
   point), and points that blow up still closer to g do exist (point 5).
3. **The same picture for n = 31, 35, 40, 41**, where the table is above g by 3·10⁻⁶ to 2.5·10⁻⁵:
   at the table radius every orbit tested is finite and small (at most 16 400 points), and the
   origin's orbit reaches the cap only 7·10⁻⁵ to 3.7·10⁻⁴ above the table value (in r). So small finite
   orbits at the table radius are not special to n = 33.
4. **n = 80, 81 are different**: the origin's orbit is already large at g (1 269 847 and 478 881
   points, finite) and reaches the cap of 2·10⁷ within r − g ≈ 1·10⁻⁷, below the table's rounding.
   There the data agree with the table.
5. **Random starting points reach the cap at or near the table radii.** For n = 33 a point of ℤ[ζ₃₃] has an orbit
   of more than 8·10⁷ points (cap, exact engine) and a switch cluster of more than 10⁸ points (cap,
   certified) at r = 1.0355125, which is 4.5·10⁻⁷ above g and at the upper edge of the rounding interval
   of the entry 1.035512. The same happens for n = 35, 40, 41, 80, 81, and
   for n = 31 at 1.040159, just above the interval (next section). For n = 27, 29, 53 see
   [`percolation.md`](../percolation.md), Section 3.
6. **Conclusion: the table is supported numerically, not proved.** The seeds of points 1 to 3 have
   thresholds above r_c(n) and say little about the table. The caps are evidence only that r_c(n) is not above
   the entry. That it is not below the rounding interval is proved for n = 33, 80 and 81, because
   r_c(n) ≥ g(n) ([Lean](../../TDCSG/CriticalRadius/LensBranch.lean)) and g(n) lies in the interval. For the other
   orders it rests on random searches, 100 to 500 seeds each, that found nothing lower. What remains open is whether the large orbits
   are infinite. For n = 33 the cluster of the same point is finite with 41 690 612 points at
   r = 1.03551247, so very large finite orbits do occur just below the radius where the cap is reached.

## Random starting points

The points come from invasion runs from 100 to 500 random seeds in ℤ[ζ_n]. For n = 33 only 6 of 500 seeds
ended near the lowest value. The switch cluster C of a point is defined in
[`percolation.md`](../percolation.md), Section 1. The points found in the runs below contain no
two rotates of each other and not 0. Then the orbit has at least n/2 times as many points as the part of the
cluster that was explored (Proposition 8 there), so here a cap on the cluster is a stronger test than the same
cap on the orbit. This is not true for every starting point. The starting points and the full output are in
[`clusters.txt`](../../scripts/percolation/data/clusters.txt).

| n | table | r | orbit (exact engine) | switch cluster (certified) | finite cluster of the same point |
|---|---|---|---|---|---|
| 31 | 1.040158 | 1.040159 | – | ≥ 5·10⁷ (cap) | 11 273 576 at 1.0401585 |
| 33 | 1.035512 | 1.0355125 | ≥ 8·10⁷ (cap) | ≥ 10⁸ (cap) | 41 690 612 at 1.03551247 |
| 35 | 1.031647 | 1.0316475 | ≥ 10⁷ (cap) | ≥ 2·10⁷ (cap) | – |
| 40 | 1.024352 | 1.0243525 | ≥ 10⁷ (cap) | ≥ 2·10⁷ (cap) | – |
| 41 | 1.023174 | 1.0231745 | ≥ 10⁷ (cap) | ≥ 2·10⁷ (cap) | – |
| 80 | 1.006146 | 1.0061465 | ≥ 10⁷ (cap) | ≥ 2·10⁷ (cap) | – |
| 81 | 1.005996 | 1.0059965 | ≥ 10⁷ (cap) | ≥ 2·10⁷ (cap) | – |

The radii are the upper ends of the rounding intervals of the entries, except for n = 31. There all five
points tried are finite at 1.0401585, with 2.9·10⁶ to 1.1·10⁷ cluster points, and all five reach the
cap at 1.040159. So for n = 31 the search supports the entry to 10⁻⁶ only.

## n = 33 at r = g and just above

`scan` at each radius; points already in a computed orbit are skipped.

| starting points | count | r² = g² | g² + 10⁻⁷ | g² + 10⁻⁶ | g² + 10⁻⁵ |
|---|---|---|---|---|---|
| signed sums of ≤ 4 roots of unity in the lens | 279 (265 orbits) | max 65 089 | 65 089 | 65 089 | 65 089 |
| signed sums of ≤ 5 roots of unity in the lens | 1 943 at g² (1 720 orbits), 1 944 at g² + 10⁻⁵ (1 721 orbits) | max 65 089 | – | – | 78 529 |
| generic points within 3·10⁻⁷ of a(0), b(0), the lens corners | 288 | max 32 577 | 65 089 | 65 089 | 65 089 |
| generic grid along the lens axis (spacing 1/1009) | 4 032 | max 46 465 | – | – | 77 889 |

The four-root sums are among the five-root sums, so the rows contain about 6 260 distinct starts.
The number of orbits depends on `--total-cap`, which limits how many computed points are recorded
for skipping later starts: with `--total-cap 5000000` the referee obtained 1 796 orbits from the
same 1 944 candidates at g² + 10⁻⁵, with the same maximum.

All are finite. At g the five-root sums give orbits of 129 to 65 089 points, with the sizes 2 112,
4 224, 8 448 and 10 560 the most frequent; the next largest after the origin's are 46 465, 34 241 and
26 881. The lens corners are not in ℚ(ζ₃₃) ([`engine.md`](../engine.md)); generic points within
3·10⁻⁷ of them have orbits of at most 769 points.

## The thresholds above g

For the origin and the largest lens orbits, the sweep from r² = g² upward (`thresholds --from touch
--rc touch`) gives the exact radii at which the orbit grows, up to the cap:

| start (power-basis coefficients) | orbit at g | thresholds to the cap | last finite size | cap reached at r² − g² |
|---|---|---|---|---|
| origin | 65 089 | 1 | 65 089 | 1.20014·10⁻⁴ (cap 10⁸) |
| ζ²² − ζ²³ − ζ²⁷ + ζ²⁸ | 16 257 | 47 | 36 300 353 | 7.941·10⁻⁵ (cap 8·10⁷) |
| 0,0,−1,0,0,0,1,0,0,0,0,−1,1,−1,0,0,0,1,0,−1 | 46 465 | 5 | 18 057 213 | 2.843·10⁻⁵ (cap 6·10⁷) |
| −1,−1,0,1,−1,0,1,−1,−1,2,−1,0,0,−1,1,0,−1,1,0,−2 | 8 385 | 12 | 192 193 | 4.011·10⁻⁵ |
| −1,0,1,−1,0,1,−1,−1,2,0,0,0,−1,1,0,−2,1,0,−1,1 | 26 881 | 3 | 77 889 | 5.456·10⁻⁵ |
| 0,0,−1,0,0,0,0,1,0,0,0,0,0,−1,0,−1,1,0,1,−1 | 34 241 | 12 | 1 976 321 | 9.274·10⁻⁵ |
| −1,0,0,0,0,0,0,−1,0,1,0,−1,0,0,0,1,0,0,−1,−1 | 3 521 | 207 | 20 560 640 | 1.249·10⁻⁴ |
| −1,0,1,−1,1,1,−1,0,1,−1,0,0,−2,2,0,0,0,0,−1,1 | 24 065 | 4 | 39 745 | 1.495·10⁻⁴ |

The last six rows are the largest orbits of the five-root scan at g² + 10⁻⁵ (cap 6·10⁷; peak memory
9 GB). The orbit of the third row grows 46 465 → 53 313 → 101 697 → 110 529 → 18 057 213 → cap, at
r² − g² = 1.195, 2.412, 2.708, 2.836 and 2.843 (all ·10⁻⁵). The last two thresholds are only 7·10⁻⁸
apart while the orbit grows by more than a factor of 3. That looks like an accumulation of
thresholds just above g² + 2.84·10⁻⁵, but a finite sweep cannot show it.

The values are exact elements of ℤ[ζ₃₃]⁺; for the origin the next threshold is
`re:3541,-1398,-1726,2362,-780,-1122,1756,-544,-960,858`.

**No formula of the n ≡ 4 (mod 8) type.** For n ≡ 4 (mod 8) the origin's next threshold is one
trigonometric expression, r₁² = 1 + 8s² + 512s⁶(1 − s²), s = sin(π/n), for all n. For odd n the
corresponding values r₁² − g² of the origin are irregular:

| n | 25 | 27 | 29 | 31 | 33 | 35 | 37 | 39 | 41 | 43 | 45 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| orbit at g | 2 353 | 2 549 | 2 745 | 14 221 | 65 089 | 9 589 | 29 737 | 9 805 | 6 801 | 7 141 | 22 969 |
| r₁² − g² (10⁻⁵) | 72.8 | 111.8 | 31.4 | 17.9 | 12.0 | 26.3 | 18.9 | 10.8 | 2.81 | 6.74 | 5.87 |
| orbit at r₁ | 73 393 | ≥ 3·10⁶ | 9 913 | 77 101 | ≥ 3·10⁶ | 9 857 | 54 793 | 28 957 | 13 521 | ≥ 3·10⁶ | 38 809 |

They do not follow a smooth function of n, and the n ≡ 4 (mod 8) formula would give 3.8·10⁻⁴ for
n = 33. For these n the origin's orbit is not organised by a single second threshold.

## Other n

| n | g(n) | table − g | origin's orbit at g | origin reaches the cap at r − g | largest orbit tested at the table radius |
|---|---|---|---|---|---|
| 31 | 1.040134720 | 2.33·10⁻⁵ | 14 221 | 9.0·10⁻⁵ (2·10⁷) | 14 221 |
| 33 | 1.035512053 | −5·10⁻⁸ | 65 089 | 5.8·10⁻⁵ (10⁸) | 8 448 (r < g there) |
| 35 | 1.031640269 | 6.7·10⁻⁶ | 9 589 | 3.7·10⁻⁴ (2·10⁷) | 9 589 |
| 40 | 1.024327407 | 2.46·10⁻⁵ | 10 063 | 1.5·10⁻⁴ (2·10⁷) | 10 063 |
| 41 | 1.023170712 | 3.3·10⁻⁶ | 6 801 | 7.9·10⁻⁵ (2·10⁷) | 16 400 |
| 80 | 1.006146443 | −4·10⁻⁷ | 1 269 847 | 9.5·10⁻⁸ (2·10⁷) | 18 960 (r < g there) |
| 81 | 1.005996141 | −1·10⁻⁷ | 478 881 | 1.3·10⁻⁷ (2·10⁷) | 103 680 (r < g there) |

"Largest orbit tested" is over the signed sums of at most three roots of unity in the lens (4 to 23
orbits per n) at the table's radius. For n = 33, 80, 81 the table value is just below g, where the
origin's orbit still has 2n − 1 points.

For n = 31, 35, 40, 41 the table value lies strictly between g and the radius at which the origin's
orbit reaches the cap, and none of the orbits in this table is large there. The points that are large there
are those of "Random starting points". For n = 80 and 81 the origin's orbit itself reaches the cap
within 1.3·10⁻⁷ of g, which is the table's value to rounding.

## Commands

The commands for the random starting points are in [`percolation.md`](../percolation.md), Section 7. All
other runs used the engine at commit 4dd9017, `B=.lake/build/bin/tdcsg-orbit`, one heavy run at a
time with `gtimeout` limits of 30 to 50 minutes (none was reached).

```sh
# lens sums at g² and above (OFF = "", +1e-7, +1e-6, +1e-5)
$B scan -n 33 --r2 touch$OFF --terms 4 --cap 3000000 --total-cap 25000000 --top 40
$B scan -n 33 --r2 touch$OFF --terms 5 --cap 3000000 --total-cap 20000000 --top 30   # OFF = "", +1e-5
# clouds near a(0), b(0) and the lens corners
$B scan -n 33 --r2 touch$OFF --near "b0;a0;xy:0,0.268859091;xy:0,-0.268859091;xy:0,0.2688;xy:0,0.268" \
   --scale 10000019 --spread 3 --cap 3000000 --total-cap 20000000 --top 30
# lens axis: 14 centres xy:0,y for y = ±0.02, ±0.06, …, ±0.26
$B scan -n 33 --r2 touch$OFF --near "xy:0,-0.26;xy:0,-0.22;…;xy:0,0.26" --scale 1009 --spread 8 \
   --cap 3000000 --total-cap 20000000 --top 30
# sweeps upward from g (the seven largest five-root orbits at g² + 10⁻⁵), peak 9 GB
$B thresholds -n 33 --start pow:… --from touch --cap 60000000 --rc touch --format lines
# other n: origin through g, and three-root lens sums at g and at the table value t²
$B thresholds -n N --from touch-1e-12 --cap 20000000 --rc touch --format lines
$B scan -n N --r2 touch --terms 3 --cap 3000000 --total-cap 15000000 --top 10
$B scan -n N --r2 t² --terms 3 --cap 3000000 --total-cap 15000000 --top 10
# first threshold above g for odd n = 25, …, 45
$B thresholds -n N --from touch-1e-12 --max-steps 2 --cap 3000000 --rc touch --format lines
```

## What would settle it

- **A proof that one orbit is infinite** at a radius within 10⁻⁶ of g(n) for some n ≥ 31. Deeper searches
  can only add support.
- **The paper's seeds and criterion.** Which starting point (or set of points) was followed, and
  whether the radius was found by bisection on the size of one orbit. With that, the exact engine
  can recompute the orbit at the table radius directly.
- **A deeper engine.** Orbits of 10⁹–10¹⁰ points (the paper's scale) need the packed storage
  sketched in [`engine.md`](../engine.md), "Possible next steps".

# Referee report on the order-seven frontier and three-polygon traps

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Reviewed the source range `cfdae11..c88998c`. The first radius with an
infinite orbit at order seven satisfies $1.615<F_7\le1.623576155885$.
The necklace radii and universal overlap thresholds satisfy
$N_{10}<\sqrt{34-14\sqrt5}\le U_{10}$ and
$N_{12}<\sqrt{44-24\sqrt3}\le U_{12}$.
[Radius article](../supercritical-radii.md) ·
[Frontier guide](seven-frontier.md) · [Polygon trap guide](supercritical-polygon-trap.md)

## Order-seven boundary certificate

The left and right centers are $-1$ and $1$. A left-chart seed $z$
represents the physical point $2z-1$, so the boundary test in that chart
uses $R=r/2$. A switch in the $j$th rotation frame has folded coordinate
$\zeta^{-j}-z$, with $\zeta=\exp(2\pi i/7)$. A finite switch trap lifts
to both physical charts and all seven rotation frames. The left
generator stays in that lift by changing the frame and switching charts
when necessary. Negation exchanges the generators, and their finite
orders make the lift invariant under the inverses as well. The argument
includes equality in the disk test.
[Sector reduction](../../TDCSG/CriticalRadius/SevenFrontierReduction.lean)

If $r\ge F_7$, attainment supplies an infinite orbit from a boundary
point at $F_7$. Moving radially to the boundary of radius $r$ shifts the
seed by exactly $r-F_7$, within the closed radius increment allowed by
the orbit transfer theorem. Negation, the nearest left rotation and
conjugation move this seed into $|z|=R$, $\Re z\ge0.9R$,
$\Im z\ge0$, since $\cos(\pi/7)>0.9$. At $r=1.615$ this sector
lies in the checked ordinates $0\le10^7\Im z\le3{,}520{,}700$.
Trapping it contradicts infinitude even if $r=F_7$, which makes the
lower bound strict.
[Sector certificate](../../TDCSG/CriticalRadius/SevenFrontier.lean)

For each subarc, the integer rectangle encloses the seed using its known
nonnegative real coordinate and the circle equation. Its enclosing
disk has radius $\delta$ in scaled units. Each row gives a signed seed
plus seven root translations with coefficients in $[-32,31]$. The
distance bound uses at most $4$ units of error per scaled root, at most
$7\cdot32\cdot4=896$ for the row, and another $4$ for the test. A
discarded switch requires squared integer distance strictly greater
than $(10^7R+\delta+1000)^2$. A retained switch points to an in-range row
of the opposite sign whose digits sum to $64$, or $65$ for the selected
root. This verifies an identity of affine functions on the whole arc.
The row-zero condition gives the original seed, and all blocks share
one table.
[Integer arithmetic](../../TDCSG/CriticalRadius/SevenFrontierArithmetic.lean) ·
[Checker soundness](../../TDCSG/CriticalRadius/SevenFrontierCheck.lean)

I independently enumerated the tables with tuples of signed coefficients
and exact integers, separately from the packed-row elaborator. The 32
closed intervals have matching endpoints and 11,743 total rows, in 104
blocks of at most 128 checks. The smallest arc table has 14 rows and
the largest 1,280, within the capacity of the 12-bit destination fields.
The smallest rejected squared-distance gap over these conservative tests
is 52,388,823 in scaled units. Lean checks the actual packed rows by
kernel reduction. These certificates bound $F_7$. An argument determining
its exact value or algebraicity remains open.

## Three polygons in each disk

In the two physical charts $u=z+1$ and $u=1-z$, the turn subtracts
$2$ from the angle index with angles in units of $t=\pi/n$, and the
opposite chart has coordinate $2-u$. Each proof uses two even polygons
$A,B$ and an odd polygon $C$. I checked the axial contact $a+b=2$ and
the extra contacts by their real and imaginary parts. At ten they give
$A_2\leftrightarrow A_{-2}$ and $B_2\leftrightarrow C_{-1}$, and at
twelve $C_1\leftrightarrow C_{-1}$ and $A_2\leftrightarrow C_{-3}$.
The negative indices follow by conjugation.

The squared test distance for a vertex of radius $a$ is
$a^2+4-4a\cos(kt)$. On $0\le |k|\le n$ it increases with $|k|$.
For the three polygons in order at ten, the first omitted squared
distances are $4$, $26-10\sqrt5$ and $34-14\sqrt5$. At twelve they are
$24-12\sqrt3$, $44-24\sqrt3$ and $4$. In each case the minimum is
strictly above the squared necklace radius, which is $(40-12\sqrt5)/5$
or $16-8\sqrt3$, respectively. The orbit of the axial seed lies in
the finite union of the two charts at every radius from the necklace
through all radii strictly below the first omitted distance. Since the
universal overlap property holds at its own infimum, this proves the
claimed lower bound on that infimum. The finite-set argument uses a
strict bound on the radius and gives a weak lower inequality for $U_n$.

I ran the guide's exact-engine commands on the axial seeds. Order ten
reached 52 points at squared radius $20-8\sqrt5$ and order twelve 64
points at $16-8\sqrt3$. At the first omitted distance both runs reached
the 10,000-point cap. A capped enumeration gives a finite lower count
for one orbit, so it leaves infinitude and the universal property at
that contact unresolved by this calculation.
[Lean polygon proofs](../../TDCSG/Supercritical/PolygonTrap.lean) ·
[Exact engine reproduction](supercritical-polygon-trap.md#reproduction)

## Public verification

`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG` passed all
9,552 jobs with Lean 4.36.0. The heartbeat and recursion limits are
scoped to the certificate bands. The build retains the existing
unused-tactic diagnostics in `CriticalRadius/Eight` and
`CriticalRadius/Twelve`. `GIT_ALLOW_PROTOCOL=file caffeinate -i lake test`
passed 4,654 engine checks. PILean checked all 16 animations with no
engine errors and no label gaps below three pixels.

Eight fresh examples using only `import TDCSG` checked the physical
first-radius bracket, the finite group at $1.615$, a seed on the folded
sector axis, boundary switches in the sector, both radical bounds, and
failure of universal overlap infinitude below the first omitted order-ten
contact and at the order-twelve necklace radius.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `SevenFrontier` | 2 | 0 | 0 | 0 | 0 |
| `SevenFrontierArithmetic` | 27 | 25 | 1 | 1 | 1 |
| `SevenFrontierCheck` | 6 | 9 | 0 | 0 | 0 |
| `SevenFrontierGenerate` | 0 | 1 | 0 | 0 | 0 |
| `SevenFrontierReduction` | 1 | 0 | 0 | 0 | 0 |
| `PolygonTrap` | 2 | 0 | 0 | 0 | 0 |
| Total | 38 | 35 | 1 | 1 | 1 |

All 76 public declarations, including generated declarations, matched a
`#print axioms` entry and the recorded kind in the leanexport 3.1.0
stream. Its dependency closure contains 22,437 theorem names,
7,218 definitions, 762 inductive types, 863 constructors and 764
recursors. Both axiom inventories contain only `propext`,
`Classical.choice` and `Quot.sound`. The export is 176,167,961 bytes and
the largest packed literal in it has 49,317 decimal digits.
`leanchecker --from-export` accepted the stream in the empty default
kernel.

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and the [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and select these defining modules.

```lean
  let selected (m : Name) := [
    `TDCSG.CriticalRadius.SevenFrontier, `TDCSG.CriticalRadius.SevenFrontierArithmetic,
    `TDCSG.CriticalRadius.SevenFrontierCheck, `TDCSG.CriticalRadius.SevenFrontierGenerate,
    `TDCSG.CriticalRadius.SevenFrontierReduction, `TDCSG.Supercritical.PolygonTrap].contains m
```

# Referee report on the order-seven frontier and the order-eight and order-twelve thresholds

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Reviewed the source range `e4e0913..7acaf70`. At order seven the first
infinite-orbit radius satisfies $1.621<F_7\le1.623576155885$. The universal
infinitude thresholds on the closed overlap are
$U_8=N_8=\sqrt{12-6\sqrt2}$ and
$U_{12}=\sqrt{44-24\sqrt3}>N_{12}$, where $N_n$ is the necklace radius.
Both overlap thresholds are algebraic and include equality in their
universal statements. The union thresholds are both two.
[Radius article](../supercritical-radii.md) ·
[Frontier guide](seven-frontier.md) ·
[Eightfold cover](supercritical-eight-cover.md) ·
[Twelvefold cover](supercritical-twelve-cover.md)

## Finite-orbit reduction and closed word tests

The overlap property includes inhabitation. Zero is in the overlap
at each of the proposed endpoints. A hypothetical finite orbit meeting
the overlap has finitely many points even after including its negated
and conjugated orbits. The symmetries preserve the overlap, and the
ordinary orbit of any point in this larger set stays in the set.
A minimum of the norm among these overlap points can therefore be
reflected into the first quadrant without losing minimality.

At a minimum $z=x+iy$, the left distance bounds $x\le r-1$.
A counterclockwise right turn has new real part
$1+c(x-1)-sy$, where $c$ and $s$ are the cosine and sine of the turn
angle. The right squared distance is unchanged. A smaller real part
would decrease the left squared distance by four times the decrease
and decrease the squared norm by twice that amount. The turned point
would stay in the overlap and contradict minimality. With $s>0$, this
gives $y\le(1-x)(\sqrt2-1)$ at eight and
$y\le(1-x)(2-\sqrt3)$ at twelve.

A prescribed turn after an affine prefix pulls back its closed disk
constraint to a convex set, and the target rectangle or ball is convex.
The first letter is supplied by the **actual seed's** overlap membership.
Some vertices used for interpolation are outside the overlap. Including
their first tests would reject valid covers. I checked the noninitial
tests and terminal constraints with independent exact arithmetic in
$\mathbb{Q}(\sqrt2)$ and $\mathbb{Q}(\sqrt3)$.
[Shared reduction and word domains](../../TDCSG/Supercritical/OverlapSector.lean)

## Order eight

The known suspension map yields an irrational rotation by $2-\sqrt2$
on half-open phases $[0,1)$. Iteration supplies infinitely many distinct
phases, and the physical embedding is injective. The chord lies at
$x=1-\sqrt2/2$ and its negative ordinates cover $[-11/10,0]$. The
symmetries supply both abscissae and both signs of the ordinate.
For any target in either rectangle, choose the same ordinate on the
chord or its reflection. The seed distance is then at most $4/25$.
The critical chord radius $\sqrt{10-5\sqrt2}<1.712$ and
$1.873<N_8$ give the needed extra margin for closed orbit transfer.
[Chord infinitude](../../TDCSG/Supercritical/EightCoverChord.lean)

The strips are cut at $1/5$ and $2/5$. I checked the eight-letter
word `babbabAB` on the left, the identity in the middle, and `ab`
on the right. Their affine endpoint formulas agree with the guide.
There are 32 noninitial vertex tests, counting the repeated degenerate
right-strip vertex in the Lean certificate. The second step of the
left word at $(0,\sqrt2-1)$ has squared distance exactly
$12-6\sqrt2$. The right-strip upper bound $x=1$ is used for interpolation,
although overlap seeds satisfy $x\le N_8-1<1$. The three strip
checks route to infinite orbits at $N_8$. The general necklace obstruction
gives the reverse inequality for $U_8$.
[Exact word checks](../../TDCSG/Supercritical/EightCoverWords.lean) ·
[Threshold theorem](../../TDCSG/Supercritical/EightCoverExact.lean)

## Order twelve

Truncation at $x=3/5$ covers all overlap minima since
$\sqrt{44-24\sqrt3}<8/5$. The cut $x=2\sqrt3-3$ and the two
diagonals partition this sector into four triangles. Midpoint subdivision
of the first two yields ten nondegenerate triangles. Their doubled
areas sum to $(3/5)(2-3/5)(2-\sqrt3)$, the doubled area of the truncated
sector. I checked all 30 vertex endpoints and 135 noninitial disk tests.
Six triangle rows include a rim equality, with shared vertices counted
in each row that uses them. The largest terminal squared distance to
the designated symmetry of the seed is $220-127\sqrt3<(179/1000)^2$.

The displacement allowance is in physical units. The Lean checker uses
vertex numerators with denominator ten, and scales the target comparison
by another factor of 200 to check the rational margin. The bounds
$\sqrt{40-22\sqrt3}<1.378$ and $1.558<\sqrt{44-24\sqrt3}$ leave
more than $179/1000$ for orbit transfer. The three-polygon lower bound
comes from an axial seed that stays finite below the first escape
radius. The new upper proof applies to the entire closed overlap at
that radius, including the axial seed. It establishes the equality even
though the trap argument only gives the weak lower inequality.
[Vertex arithmetic](../../TDCSG/Supercritical/TwelveCoverArithmetic.lean) ·
[Cover theorem](../../TDCSG/Supercritical/TwelveCover.lean) ·
[Threshold theorem](../../TDCSG/Supercritical/TwelveCoverExact.lean)

The general formula $T=\max(2,U)$ now gives $T=2$ in both orders.
The common threshold theorem gives density at every radius above two
and identifies both density infima as two. Density at radius two itself
requires an endpoint argument. The exact order-ten overlap radius
also remains open at this source cutoff.

## Order seven and the shared tables

The boundary reduction still uses radial transport of an infinite
seed at the attained critical radius, then folds by $p=2z-1$ and
reduces to $|z|=r/2$, $\Re z\ge0.9r/2$, $\Im z\ge0$. The rotation
and conjugation preserve the infinite orbit property on the closed
boundary. For $r=1.621$ the scaled radial coordinate is 8,105,000,
and the sector ordinate lies in $[0,3{,}533{,}780]$. The 61 intervals
cover this entire range with shared edges.

For a table of tolerance $\Delta$ and scaled center $c$, any $w$ with
$|10^7w-c|\le\Delta$ yields a finite set of affine row values
closed under switches of target norm at most $r/2$. The arithmetic
allowance for a legal switch is at most $\Delta+900$, since seven
coefficients have absolute value at most 32 and each root has error
at most 4, including the root used for that switch. The checker
rejects only beyond $\Delta+1000$ added to the scaled radius.

For reuse, the new subarc lies in a disk of center $a$ and radius
$\delta$ in scaled units. A chosen row is an affine isometry $v$.
If $b$ is the approximate image of the table center under that row,
the checker requires $|a-b|+\delta+896\le\Delta$. The 896 accounts
for the row's root errors, with no extra root because this is a
center check rather than a switch. Pulling any new seed $z$ back as
$w=v^{-1}(z)$ gives $|10^7 w-c|\le\Delta$. The pulled-back $w$ may
be off the boundary circle. The set of row values contains the actual
boundary seed $z$ and is closed under all its legal switches. The
argument uses the verified row, with no need for the generator's path
from its initial state. An uncovered subarc uses an identity row in
a fresh table with $\Delta=\delta+896$.
[Checker](../../TDCSG/CriticalRadius/SevenFrontierCheck.lean) ·
[Certificate](../../TDCSG/CriticalRadius/SevenFrontier.lean)

I independently reconstructed the search using tuples of signed
coefficients and exact squared distances, then verified the packed
144-bit row layout including the seven 14-bit destinations. The shared
central, outer and bridge tables have 10,864, 1,869 and 690 rows.
They are used for 18, 15 and two arcs, respectively. The 26 additional
tables have 7,604 rows total, giving 21,027 rows in 176 check blocks.
Every discarded switch had positive squared-distance margin. Every
reused row satisfied the shifted enclosure with positive squared slack.
The smallest margins in scaled squared units were 18,187,075 and
23,879 respectively. The traps exclude an infinite orbit already at
$r=1.621$, so the lower inequality is strict. The exact first radius
and its algebraicity remain open.

## Public verification

The [public umbrella](../../TDCSG/Supercritical.lean) exposes the seven
cover modules. The [top-level module](../../TDCSG.lean) already reexports
the frontier. `GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`
passed all 9,566 jobs with Lean 4.36.0. The build retains 20 existing
unused-tactic diagnostics from `CriticalRadius/Eight` and
`CriticalRadius/Twelve`. `GIT_ALLOW_PROTOCOL=file caffeinate -i lake test`
passed all 4,654 orbit engine checks. PILean checked 16 animations
with no engine errors and no label gaps below three pixels.

Twenty-three fresh examples with only `import TDCSG` check the new
strict bracket, finite group at its lower radius, a folded sector
axis seed, equality of a legal switch at the rim, and the packed
row boundary. At orders eight and twelve they check exact overlap
and union thresholds, single-seed infinitude at contact, failure
below the overlap thresholds, union infinitude at two and its
failure at overlap contact. They also check algebraicity, the density
infima and universal closed-union density strictly above two. At each
overlap endpoint a common-syndrome ball exists since $U<2=T$. The
ball lies entirely outside the overlap because positive area and
a common syndrome force all of its site orbits to be finite.
[Syndrome ball theorem](../../TDCSG/Walls/SyndromeBall.lean)

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `EightCoverChord` | 4 | 0 | 0 | 0 | 0 |
| `EightCoverExact` | 6 | 0 | 0 | 0 | 0 |
| `EightCoverWords` | 4 | 0 | 0 | 0 | 0 |
| `OverlapSector` | 9 | 3 | 0 | 0 | 0 |
| `SevenFrontier` | 2 | 0 | 0 | 0 | 0 |
| `SevenFrontierArithmetic` | 29 | 25 | 1 | 1 | 1 |
| `SevenFrontierCheck` | 10 | 20 | 1 | 1 | 1 |
| `SevenFrontierGenerate` | 0 | 2 | 0 | 0 | 0 |
| `SevenFrontierReduction` | 1 | 0 | 0 | 0 | 0 |
| `TwelveCover` | 3 | 0 | 0 | 0 | 0 |
| `TwelveCoverArithmetic` | 15 | 8 | 0 | 0 | 0 |
| `TwelveCoverExact` | 3 | 0 | 0 | 0 | 0 |
| Total | 86 | 58 | 2 | 2 | 2 |

All 150 public roots matched a `#print axioms` entry and a declaration
of the recorded kind in the leanexport 3.1.0 stream. Its dependency
closure contains 23,152 theorem names, 7,501 definitions, 774 inductive
types, 875 constructors and 776 recursors. The export is 190,171,492
bytes. Its largest packed literal has 470,911 decimal digits. Both
axiom inventories contained only `propext`, `Classical.choice` and
`Quot.sound`. `leanchecker --from-export` accepted the stream in the
empty default kernel.

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and the [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and select these defining modules.

```lean
  let selected (m : Name) := [
    `TDCSG.CriticalRadius.SevenFrontier, `TDCSG.CriticalRadius.SevenFrontierArithmetic,
    `TDCSG.CriticalRadius.SevenFrontierCheck, `TDCSG.CriticalRadius.SevenFrontierGenerate,
    `TDCSG.CriticalRadius.SevenFrontierReduction, `TDCSG.Supercritical.EightCoverChord,
    `TDCSG.Supercritical.EightCoverExact, `TDCSG.Supercritical.EightCoverWords,
    `TDCSG.Supercritical.OverlapSector, `TDCSG.Supercritical.TwelveCover,
    `TDCSG.Supercritical.TwelveCoverArithmetic, `TDCSG.Supercritical.TwelveCoverExact].contains m
```

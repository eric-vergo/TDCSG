# Independent review of fivefold word depth and limiting bodies

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The three Lean modules prove bounds for the actual closed-disk orbit
of zero. Any two distinct endpoints reachable in at most $N$ signed
letters have physical separation at least $|1-\zeta|/(2N)$. In every
fixed positive-radius central patch strictly within the excess radius
$r-R$, the minimum depth is bounded above and below linearly in the
internal norm, with an additive constant in the upper bound. One
smaller radius works for all upper-bound witnesses across the five
affine classes. The same patch contains $\Theta(N^2)$ distinct physical
endpoints. All three modules are available from `import TDCSG`.
[Depth-window guide](walls-depth-window.md)

## Statement and proof audit

- `depthImage r N` includes the zero-length word and counts idle
  letters toward the bound. For one fixed starting seed, deleting
  idle letters preserves the endpoint and leaves every pre-letter
  test active at the closed radius. Each signed centre rotation
  contributes at most one internal long chord. The resulting
  translation label and the unique weight-zero label for an endpoint
  give the same internal coordinate, since the physical and internal
  projections have the same kernel. This applies at every radius.
- In the separation proof, distinct endpoints force $N>0$. If
  $\varphi^k\le2N<\varphi^{k+1}$, the two internal norm bounds give
  internal distance at most $2N|1-\zeta^2|$. The golden minimum
  forbids physical distance below $|1-\zeta|\varphi^{-k}$. The
  lower bound uses a short chord in the physical plane and a long
  chord in the internal plane. Both signs are allowed.
- The chord factorization sends a weight-zero projection into
  $E\mathbb Z[\zeta]$, and twice that projection into the translation
  module $M=2E\mathbb Z[\zeta]$. Physical rounding uses a factor
  $(\varphi-1)^k$. Under the second embedding its absolute scaling
  is $\varphi^k$. For paired rounding, doubling the exponent
  index interchanges the projections with conjugation on the second
  iterate. The first rounding costs at most half the physical tolerance
  and the correction in the other plane costs the remaining half.
- The chosen displacement is in $M$, so subtraction preserves each
  of the five affine classes separately. The projected residual
  stays in the closed patch and its internal norm decreases by at
  least one. Both displacement norms are bounded independently of
  the target. The finite window theorem supplies finitely many such
  labels and terminal sites. For each displacement the same lens
  word acts at every start whose two endpoints fit in the patch.
  The induction appends this word to one for the residual. The
  base case allows internal budget zero. At a smaller radius the
  orbit in the patch is still exactly the same five classes, which
  yields one strict margin for all endpoints and all budgets.
- The coverage theorem spends a fixed multiple of the rounded
  internal height plus one. Rounding on a slightly larger patch
  ensures that centres near the edge are legal. In the count proof
  the covered patch has half the observation radius, so all the
  centres actually counted are in the original patch for large
  $N$. The disjoint packing disks have radius $|1-\zeta|/(6N)$.
  The lower count already uses translation endpoints alone. The
  upper count packs all endpoints together, including the other
  four classes and any endpoints on the physical patch boundary.

The positive patch condition is essential to the quadratic lower
count. The coverage statement allows a patch of radius zero.
The constants and onset budget are existential. The budget counts
signed letters.

## Written limiting-body argument

The written proof also passed review. A fixed finite translation
menu changes the observation patch at bounded cost and bounded
internal displacement. Conjugation by a short word of slope
$\zeta^j$ rotates a long translation by $\zeta^{2j}$ in the
internal plane. It starts by reversing the short word at a shifted
start, uses the long word with the radius margin $r-s$, and ends
with the short word again. Its initial and final errors can be
made smaller than the two required margins by shrinking the
prototype patch. Negation and conjugation act directly on the
signed letters. The finite menu and reversal carry accumulation
points of each class back to the translation class.

For interior filling, finitely many long translations provide
approximate velocities for any compact interior target at a smaller
radius. Bounded corrections after each prototype keep all starting
points close to zero. The time and internal drift for these resets
are bounded by a constant times the number of prototypes. The final
short word absorbs this drift using the proved depth upper bound.
Its endpoint from zero is $x-\zeta^j y$ when the current endpoint is
$y$ and the desired final endpoint is $x$ in class $j$. This stays in
class $j$, so its affine slope is $\zeta^j$. Thus starting the last
word at $y$ gives $x$ and the normalized error estimates hold
simultaneously for every point in a compact subset of the interior.
Paired rounding in each class supplies the approximating sites
needed for Hausdorff convergence.

The continuity argument at and above $S$ uses the full rims of both
disks. Even a test circle passing through the interior of the other
disk can force a replacement. Shortest paths have distinct prefix
isometries. Finite orbit intersections with the circles thus give
finite visits on each limiting infinite simple path. A compactness and
prefix argument makes near-rim visits sparse uniformly over long
paths. Cut at uniformly interior sites away from the necklace
exceptions at $S$. Strict endpoint replacement preserves each segment's
entire affine motion, using a bounded list of segment lengths and
a compact set of endpoint pairs. Only segments containing a nearly
tight test can need replacing. This passes through the threshold
from below and proves left and right continuity of the bodies for
all $r\ge S$. These continuity and limiting-body proofs are written
arguments. The exact boundary membership remains open.
[Finiteness on circles](../../TDCSG/CriticalRadius/OrbitSphere.lean) ·
[Strict endpoint theorem](../../TDCSG/Continuation/AttainmentExact.lean) ·
[Written proofs](walls-depth-window.md#the-limiting-convex-body)

## Decagon and Penrose density

The large-radius description passes written review. The inverse
prefix formula agrees with the repository's clockwise forward turns.
A clockwise letter increases the exponent of the inverse slope.
The edge increments on the proposed block are $A,A,-D,B,B,-D$
when the repetition count is one. For repetition count two, each
two-edge excursion is repeated. Return to slope one makes the final
forward displacement the negative of the inverse translation part.
Boundedness of the physical return parameter fixes the average
repetition count at $\varphi$. Conjugating its increment and dividing
by the signed letter count gives the outer-vertex velocity.
[Signed letter definitions](../../TDCSG/CriticalRadius/Basic.lean) ·
[Word blocks and velocity](walls-depth-decagon.md#a-vertex-with-strict-tests)

I independently recomputed all 32 pulled test centres at the four
branch endpoints with exact rational interval arithmetic. The four
squared maxima have certified upper bounds 9.660148445, 9.664181165,
9.611214892 and 9.115234619, in this order. The upper endpoints are
largest at letters 5, 5, 6 and 6 in the respective blocks. The Lean
script proves the root enclosures and checks the rational
comparisons with kernel reduction. It prints the same four bounds
as integers scaled by $10^9$. The real part of $\zeta^2$ is
$-\varphi/2$. A tighter intermediate interval
$[0.80901699,0.809017]$ for its absolute value justifies the stated
imaginary-part enclosure. Convexity in the initial $s$ extends the
estimates from the four branch endpoints. The common margin permits
a fixed strict translation from zero to a seed near $w$ and the
reverse word on sufficiently close returns. I ran
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/critical-radius/DepthDecagon.lean`
on the resulting script. This check concerns the finite inequalities.
The connection from the interval trace to the disk words, the limiting
argument and the shape theorems are written proofs.
[Exact interval script](../../scripts/critical-radius/DepthDecagon.lean)

The outer bound follows from the two signed triples in the
physical-kernel polytope. They project in the same ten directions,
with denominators $2+\tau$ and $2+\varphi$. The first triple supplies
the outer radius $1.624598481\ldots$ and the unique preimage of a
chosen vertex. In the obstruction proof this uniqueness makes all
but $o(N)$ letters follow the three designated slope edges with
their prescribed signs. Two middle crossings in a good run test
centres separated by $2|kA-1|$. At $k=2$ the squared half-distance is
$16-3\sqrt5$. Below its square root, at most one round trip on the
$A$ edge can lie between those crossings. Bounded inverse-prefix
translations handle the ends of short or interrupted runs. The
required limiting edge ratio $\varphi$ contradicts this bound.
The saturation radius is in
$[\sqrt{16-3\sqrt5},25/8]$. The proof applies to the identified outer
decagon. The shape of smaller bodies can still vary.
[Upper bound](walls-depth-decagon.md#an-upper-bound-from-signed-turns) ·
[Obstruction](walls-depth-decagon.md#a-lower-bound-on-decagon-saturation)

The Penrose comparison takes the local limit first, then planar
density. For each putative rhomb all four vertices occur jointly
in a sufficiently late golden-zoom crop, which licenses the
finite-depth rhomb obstruction. Units preserve the translation
module, so the whole embedded tiling is in one class. Each Penrose
layer lies on an index-five subcoset of $dO$ while the full depth
cloud has five $M$ classes. This accounts for the denominator $25J$
with $J=[M:dO]$. The sum of the four window areas is $\sqrt5$ times
the area of their convex hull. Boundary choices in the local
limit have density zero, by the Jordan collar count. For $J=1$
the unit angles are multiples of $\pi/5$, and the forced orientation
agrees with the depth decagon because $E^\star=\zeta^2D^\star$.
The exact supremum lies in the interval
$[0.080901699\ldots,0.089442719\ldots]$ in general and reaches its
upper endpoint for $r\ge25/8$. This conclusion gives a density
test for complete four-window tilings. It leaves the exact boundary
readout and finite-crop selection open.
[Golden zoom and density](walls-depth-decagon.md#golden-zoom-and-a-density-constant) ·
[Penrose fraction](walls-depth-decagon.md#the-fraction-belonging-to-a-penrose-tiling)

## Exact computation

I extracted the Lean block from the guide and reran it. All ten rows
match, including the 904,019 global endpoints, 273 patch endpoints and
41 translations at $r=11/5$, $N=610$. At $r=5/2$, $N=233$, the counts
are 250,037, 1,761 and 361. The breadth-first layers expand all first
arrivals, including endpoints outside the patch. Repeated or idle words
cannot discover a new site earlier. The left and right turns use both
multiplications by $\zeta$ and $\zeta^{-1}$. Scaling the displacement
by the radius denominator gives a closed comparison at the exact
rational radius. In the basis $1,\zeta,\zeta^2,\zeta^3$, the four
nontranslation residue patterns mod two are distinct and nonzero.
The coefficient pair for the squared norm is conjugated before
comparing internal maxima. The printed counts are exact evaluations,
separate from the Lean proofs about growth. Both tested radii are
below $S$. Radial maxima only give one scalar size statistic.
[Exact BFS block](walls-depth-window.md#exact-finite-test)

## Public verification

Each source module passed `lake env lean`. The aggregate build
`lake build TDCSG` passed 10,106 jobs with 20 existing unused-tactic
warnings in the eightfold and twelvefold critical-radius files.
The `lake test` run passed all 4,654 engine checks. PILean found no
errors in 16 animations and no pair of labels closer than three pixels.
Fresh downstream examples passed through `import TDCSG`. They exercise
depth zero, both left turns at radius-one contact, depth-one separation,
the quadratic count at $r=11/5$, strict witnesses in all five classes
at that radius, and coverage at patch radius zero.

All eleven public theorems and the definition passed `#check` and
`#print axioms` through `import TDCSG`. The three sources contain no
proof placeholders, `native_decide` or new axioms. The same twelve roots
were found by declaration kind in the 352,942,981-byte export. It
contains 40,086 theorems, 10,278 definitions, 982 inductive types, 1,085
constructors and 984 recursors. Both checks found only
`propext`, `Classical.choice` and `Quot.sound`. Lean 4.36.0 accepted
the export in the empty default kernel.

| Module | Theorems | Definitions |
| --- | ---: | ---: |
| `TDCSG.Walls.DepthRounding` | 3 | 0 |
| `TDCSG.Walls.DepthWindow` | 7 | 1 |
| `TDCSG.Walls.DepthCount` | 1 | 0 |

## Reproduction

Use the [wall declaration-kind replay](referee-report-walls-star.md#reproducing-the-replay)
with the three modules in the table. Use `import TDCSG` for the
root inventory, `#check` and `#print axioms`. Use
`lake env leanexport TDCSG.Walls.DepthCount -- $(cat "$d/names")`
for the selected roots, then `lake env leanchecker --from-export`
on that export. Use
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2`
before the build, test and replay commands.

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open Filter Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

private theorem small_patch : (1 / 25 : ℝ) < 11 / 5 - criticalRadius 5 := by
  have hs : Real.sqrt 5 < (9 / 4 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [criticalRadius_five]
  have hr : Real.sqrt (3 + φ) < (54 / 25 : ℝ) := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    unfold Real.goldenRatio
    linarith
  linarith

example (r : ℝ) : depthImage r 0 = {0} := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [Nat.le_zero, List.length_eq_zero_iff] at hw
    subst w
    rfl
  · rintro rfl
    exact ⟨[], by decide, rfl⟩

example : ({zeta - 1, zeta ^ 4 - 1} : Set ℂ) ⊆ depthImage 1 1 := by
  have h (l : Letter) (hl : l.center = -1) :
      l.perm 5 1 0 = l.factor 5 - 1 := by
    have h0 : (0 : ℂ) ∈ closedBall l.center 1 := by
      rw [hl, mem_closedBall, dist_eq_norm, zero_sub, neg_neg, norm_one]
    rw [Letter.perm_apply_of_mem h0, Letter.glob, hl, zero_sub, neg_neg, mul_one]
    ring
  intro x hx
  rcases hx with hx | hx
  · change x = _ at hx
    subst x
    refine ⟨[.aInv], by decide, ?_⟩
    change (Letter.aInv).perm 5 1 0 = _
    rw [h .aInv rfl]
    simp [Letter.factor, exp_two_pi_I_div_five]
  · change x = _ at hx
    subst x
    refine ⟨[.a], by decide, ?_⟩
    change (Letter.a).perm 5 1 0 = _
    rw [h .a rfl]
    simp [Letter.factor, exp_rotationAngle_five]

example {x y : ℂ} (hx : x ∈ depthImage 1 1) (hy : y ∈ depthImage 1 1)
    (hne : x ≠ y) : shortChord / 2 ≤ dist x y := by
  have h := depthImage_separation hx hy hne
  norm_num at h
  linarith

example : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    a * (n : ℝ) ^ 2 ≤ ((depthImage (11 / 5) n ∩ closedBall 0 (1 / 25)).ncard : ℝ) ∧
      ((depthImage (11 / 5) n ∩ closedBall 0 (1 / 25)).ncard : ℝ) ≤ b * (n : ℝ) ^ 2 :=
  depthImage_quadratic (by norm_num) small_patch

example :
    ∃ s < (11 / 5 : ℝ), ∃ C : ℕ, ∀ i : Fin 5,
      ∃ x : ℂ, ‖x‖ ≤ 1 / 25 ∧
        (∃ u ∈ Algebra.adjoin ℤ ({zeta} : Set ℂ),
          x = zeta ^ (i : ℕ) - 1 + 2 * Cyc.embed pointE * u) ∧
        ∃ w : List Letter, w.length ≤ C * (⌈‖starInternal x‖⌉₊ + 1) ∧
          WordValid 5 s w 0 0 ∧ globalWord 5 w 0 = x := by
  obtain ⟨s, hs, C, hw⟩ := strict_depthImage_words (by norm_num) small_patch
  obtain ⟨D, hD, hd⟩ := depth_rounding
  refine ⟨s, hs, C, fun i ↦ ?_⟩
  let t := max 1 (D * 25)
  have ht : 1 ≤ t := le_max_left ..
  obtain ⟨a, ha, hp, -⟩ := hd t ht (1 - zeta ^ (i : ℕ))
  obtain ⟨u, hu, he⟩ := proj_eq_pointE_mul ha
  let x := zeta ^ (i : ℕ) - 1 + 2 * Cyc.embed pointE * u
  have hx : ‖x‖ ≤ 1 / 25 := by
    have ht' : D / t ≤ (1 / 25 : ℝ) := by
      rw [div_le_iff₀ (show 0 < t by linarith)]
      have hb : D * 25 ≤ t := le_max_right ..
      linarith
    rw [show x = -(1 - zeta ^ (i : ℕ) - 2 * proj a) by unfold x; rw [he]; ring,
      norm_neg]
    exact hp.trans ht'
  have ho := (mem_orbit_zero_iff_cyclotomic (hx.trans_lt small_patch)).mpr ⟨i, u, hu, rfl⟩
  exact ⟨x, hx, ⟨u, hu, rfl⟩, hw _ x ho hx (Nat.le_ceil _)⟩

example {r : ℝ} (hr : 0 < r - criticalRadius 5) :
    ∃ D > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ a : Label, weight a = 0 ∧
      2 * proj a ∈ depthImage r n ∧ ‖2 * proj a‖ ≤ D / n := by
  obtain ⟨D, hD, h⟩ := depthImage_coverage (show (0 : ℝ) ≤ 0 by rfl) hr
  refine ⟨D, hD, h.mono fun n hn ↦ ?_⟩
  simpa using hn 0 (by simp)
```

</details>

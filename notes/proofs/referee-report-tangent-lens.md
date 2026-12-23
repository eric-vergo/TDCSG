# Independent review of tangent returns and the fixed lens

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At tangent logistic rims the two sides on a saturation edge are
physically realizable. The marked observer retains one. In the closed
hard-disk problem three rotation blocks suffice to decide entry into
the open overlap. **Three can be necessary, and the passing set can
fail to be closed**, even at admissible mixed orders. The example
below proves both facts on paper.

## Tangent twists and the closing side

1. The normalization is centres zero and one, radius $1/2$ and
   positive turns. Each of the $qN$ letters in a block preserves
   its own radius. For $q>0$ the total angle in turns is exactly
   $Nx_h$. The half-turn $C(z)=1-z$ exchanges the centres and
   conjugates the first block to the second. Thus the actual word,
   zero first, is the square of the auxiliary half-step. After one
   block the physical site is $1-z_1$ and the second block uses
   radius $|z_1|$. The side sign reverses there.
   [Physical word](../../TDCSG/Smoothing/TangentBasic.lean)
2. For $N\ge3$, $h>0$ and $4096N^3h\le1$, the allowed windings
   and quarter-width boxes give adjacent activation sums at most
   $1-1/(2N)$. The squared-height lower bound $h/(4N)$ gives
   height at least $32Nh$ even at the largest width. The two real
   parts in the argument calculation are at least $1/3$, so the
   choice of endpoint for principal arguments is immaterial.
   The two angle errors, each at most $D/16$ for activation change
   $D$, give the contraction factor $1/(8N)$ after rescaling.
   Reconstruction uses radius preservation in both directions.
   Equality of seeds determines the past by injectivity, and the
   winding identity and strict side sign then recover the code.
   The uniqueness theorem requires the stated boxed readings.
   [Bounds](../../TDCSG/Smoothing/TangentBounds.lean) ·
   [Orbit](../../TDCSG/Smoothing/TangentOrbit.lean)
3. In [the records](../../TDCSG/Smoothing/TangentRecords.lean)
   $n=N-3$ and the labels are zero-based. On a strict edge,
   decoration zero means upper and one means lower, as specified by
   [SidePath](../../TDCSG/Physics/RadialScanRecords.lean).
   Cardinality alone would allow a swap. `selectedSideEquiv_upper`
   and `closedScan_first_upper` check this convention. On $i+j=n$
   only zero is available. Reduction modulo the positive length
   sends time $-1$ to the source of the closing edge. Every
   positive even closed record gives one fixed seed in its boxes.
   Two records of the same length at different anchors also give
   different seeds, since the initial winding recovers the anchor.
   Shorter periods dividing the iterate count, and the start stays
   marked. At two bins the selected matrix has rows $(2,1),(1,0)$,
   so the first two physical iterates have diagonal counts $(5,1)$
   and $(29,5)$. Taking a quotient by cyclic shifts would change
   this observable.

### Direct physical check

I independently solved the period-two half-step equations with
100-digit decimal arithmetic. For windings $i,j$ and each of the four
side assignments, initialize the activations at $i/N,j/N$. Form the
two signed intersections using [the circle equations](smoothing-tangent.md).
Replace each activation by the winding plus the outgoing angle minus
the incoming angle, divided by $N$. Stop when the largest change
is below $10^{-90}$. Replay the actual $qN$ single letters at zero,
then $qN$ at one, recomputing the exponential from the current
squared radius at each letter. Use $q=5$ and $h=1/(4096N^3)$.

| $N$ | All boxed seeds | Selected | All at first bin | Selected at first bin |
|---:|---:|---:|---:|---:|
| 3 | 4 | 1 | 4 | 1 |
| 4 | 12 | 6 | 8 | 5 |
| 8 | 84 | 66 | 24 | 21 |

For each size the maximum coordinate error at the intermediate
and final sites was below $10^{-84}$. The intermediate sign always
reversed, and distinct initial sites were more than $10^{-8}$ apart
in the maximum coordinate norm. These are numerical checks. The
exact counts follow by enumerating the $N-2$ saturation pairs and
$(N-2)(N-3)/2$ strict pairs. Each strict pair has four choices and
each saturation pair has four before selection and one after.
At $N=3$ the downstream examples below prove existence of both
physical signs at the initial site and test the odd sign directly.
At $N=4$ they exhibit five distinct fixed seeds from one anchor.

[Compact conjugacy, isolation and limiting moments](physics-tangent-spectrum.md)
use additional written arguments. The lifts do not bound multiplicity
outside the boxes. A next test for the [radial scan](physics-radial-scan.md)
is to quantify the radial measurement error that preserves the bins
as the width tends to zero.

## Three blocks can be necessary

Take orders $(4,6)$, hard centres $-1,1$ and clockwise rotations
$A(z)=-1-i(z+1)$ and $B(z)=1+(1-i\sqrt3)(z-1)/2$. Put
$$
 c=5i/4,\qquad p=B^{-1}c=1/2-5\sqrt3/8+i(5/8-\sqrt3/2),
 \qquad t=\ell(p)=\sqrt{41}/4.
$$
The seed lies on the right rim and strictly inside the left disk.
The table gives signs of the left and right squared distances minus
$t^2$, in order of increasing nonzero exponent. I evaluated the
two coordinates in $\mathbb Q(\sqrt3)$, comparing opposite signs
in $a+b\sqrt3$ by comparing $a^2$ with $3b^2$.

| Start | $A^1,A^2,A^3$ | $B^1,B^2,B^3,B^4,B^5$ |
|---|---|---|
| $p$ | $(-,+),(-,+),(-,+)$ | $(0,0),(+,0),(+,0),(+,0),(+,0)$ |
| $c$ | $(0,-),(0,+),(0,+)$ | $(+,0),(+,0),(+,0),(+,0),(-,0)$ |

Only $B$ brings $p$ back to the closed overlap in a nontrivial
block, and no second block from $c$ reaches the open overlap. But
$Ac=1/4-i$ and $BAc$ has squared distances $65/16-2\sqrt3$ and
$25/16$, both below $41/16$. Thus the legal sequence $B,A,B$ enters
strictly. The directly reached corner in
[the three-block test](../../TDCSG/CriticalRadius/FixedLensRim.lean)
is essential.

Moreover put $p_\varepsilon=B^{-1}(c+\varepsilon)$ for small
positive real $\varepsilon$. Its farther centre is still the right
one, and $Bp_\varepsilon$ is now strictly outside the left disk
at the seed's own entry radius. Every other nontrivial first block
still misses the overlap by continuity of the strict exclusions in
the table. Thus $p_\varepsilon$ passes and $p$ fails. The set $E$
in [the fixed lens reduction](critical-fixed-lens.md) need not be
closed.

## The finite trap and the two extrema

* For any positive orders, each power reduces modulo its order,
  including when a centre is fixed. Inside the closed overlap the
  whole block about either centre is legal. Conjugation reverses
  the power and preserves both tests, so reflected starts can be
  used in the finite trap without assuming reachability. On a rim
  a turn about its centre continues a listed cycle. The corners
  are conjugates, possibly equal. A turn about a strictly closer
  centre ending in the overlap must preserve the other distance
  under acceptance. Two prescribed distances give at most the
  point and its conjugate. Taking full cycles at these finitely
  many sites also covers every excursion outside the overlap.
  Each generator preserves this finite set, hence so does its
  inverse. Rejection uses at most $3(\max(m,n)-1)$ letters.
* [For admissible pairs](../../TDCSG/CriticalRadius/FixedLens.lean)
  seed thresholds are attained. Replay gives the Lipschitz
  estimate. At $F$ minimize entry over infinite seeds in the
  overlap. A strict descent at that entry radius would replay at
  $F$ and contradict minimality. Below $U$ and at or above $F$,
  take a finite orbit meeting the overlap and minimize entry there.
  These two arguments give the minimum and supremum on $E$.
  Compactness then gives both extrema on either stated compact
  domain, including when the supremum on $E$ is unattained.
* [Finite tests](../../TDCSG/CriticalRadius/FixedLensFrames.lean)
  count affine frames. Several can send a seed to the same point.
  The finite support family is nonempty at the seed threshold
  and every successful support contains at least one test centre,
  since only the identity is available with none. At the attained
  finite threshold the count estimate applies with $B\ge\max(2,U)$,
  $L\ge1$ and the strict cutoff $k+2>D L^{8(\varphi(N)/2-1)}$.
  The resulting $3/L$ errors are one-sided. Taking the maximum
  with two preserves their sign and cannot enlarge them.

### Field check

The polygon argument is valid **on the closure of the passing set**.
For $H=\mathbb Q(\zeta_N)$ and $H^+=H\cap\mathbb R$, every $u\in H$
has coordinates in $H^+$ in the real basis $1,\zeta_N$. Indeed its
second coordinate is $(u-\bar u)/(\zeta_N-\bar\zeta_N)$, fixed by
conjugation. All active words are isometries with coefficients in
$H$. Squared test differences therefore cancel their quadratic
term and have affine coefficients in $H^+$. Testing the two squared
entry branches, equality strata and intermediate overlap conditions
requires only these signs. Keep the nonempty passing cells first.
A segment toward a point of such a cell justifies weakening its
strict tests when taking the closure.

All cells are bounded by universal overlap persistence. Linear
elimination places their vertices in $H$, including isolated points.
Convexity gives the squared lens radius in $H^+$. For each finite
support threshold refine by the bisectors of all candidate centres.
A single winning squared distance extends to each closed cell by
continuity. Check the vertices for its maximum. For the minimum
also check the centre if feasible and projections lying on edges.
For endpoints $v,w$ and centre $u$, the projection parameter
$\langle u-v,w-v\rangle/|w-v|^2$ is in $H^+$ whenever $v\ne w$.
This proves both squared finite extrema belong to $H^+$.
The same vertex argument does not apply to a circular boundary.

The [equal-order obstruction](../../TDCSG/CriticalRadius/FixedLensAlgebraicity.lean)
leaves a boundary alternative in Lean. The written field argument
excludes it for transcendental $U$. The other alternative is a
local maximum with infinite strict orbit. The finite estimates do
not settle algebraicity of the limit. A useful next test is to track
winning supports across indices on the same polygon, including
changes confined to its edges.

## Build and replay

I built the aggregate and examples and checked the following commands
with Lean 4.36.0.

```sh
export GIT_ALLOW_PROTOCOL=file
caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG TDCSG.Smoothing.TangentRecords \
  TDCSG.CriticalRadius.FixedLensExamples TDCSG.CriticalRadius.FrameRateExamples
caffeinate -i env LEAN_NUM_THREADS=2 lake test
caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/TangentSpectrum.lean --check
```

The build repeated eight unused-tactic warnings in `Eight.lean` and
twelve in `Twelve.lean`. All 4,654 engine tests passed. PILean checked
16 animations with zero errors and no labels closer than three pixels.
The tangent experiment passed 288 volume brackets, 144 spin traces and
80 leading coefficients, and replayed 88 marked cycles.

| Module | Theorem roots | Definition roots |
|---|---:|---:|
| TangentBasic | 16 | 14 |
| TangentBounds | 7 | 0 |
| TangentOrbit | 9 | 0 |
| TangentRecords | 13 | 4 |
| FixedLensRim | 7 | 5 |
| FixedLens | 17 | 2 |
| FixedLensFrames | 7 | 2 |
| FixedLensAlgebraicity | 3 | 0 |
| FixedLensExamples | 4 | 0 |
| Total | 83 | 27 |

All 110 public roots passed `#check` and `#print axioms`. Lean's
default kernel accepted their joint export from an empty environment.
I matched each root by name and declaration kind among 44,818
distinct theorem and 11,378 definition records. Both axiom inventories
were exactly `propext`, `Classical.choice` and `Quot.sound`.
Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with [kind checks](referee-report-walls-star.md#reproducing-the-replay)
and both kinds of root. Use this module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Smoothing.TangentBasic, `TDCSG.Smoothing.TangentBounds,
    `TDCSG.Smoothing.TangentOrbit, `TDCSG.Smoothing.TangentRecords,
    `TDCSG.CriticalRadius.FixedLensRim, `TDCSG.CriticalRadius.FixedLens,
    `TDCSG.CriticalRadius.FixedLensFrames, `TDCSG.CriticalRadius.FixedLensAlgebraicity,
    `TDCSG.CriticalRadius.FixedLensExamples].contains m
```

<details>
<summary>Eleven downstream tests</summary>

Save the two blocks separately under `.lake` and check each with
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`
followed by the file name.

```lean
import TDCSG.Smoothing

open TDCSG.Smoothing TDCSG.Smoothing.Tangent TDCSG.Physics.RadialScan

example : Fintype.card (SidePath 1 2 0 0) = 5 ∧
    Fintype.card (SidePath 1 2 1 1) = 1 ∧
    Fintype.card (SidePath 1 4 0 0) = 29 := by
  have hc (p : ℕ) (i : Fin 2) : Fintype.card (SidePath 1 p i i) = (edge ℕ 1 ^ p) i i := by
    simpa using card_sidePath ℕ (n := 1) p i i
  rw [hc, hc, hc]
  decide +kernel

private def low : SidePath 1 2 0 0 :=
  ⟨0, ⟨1, by decide⟩, 0, ⟨0, by decide⟩, (), rfl⟩

example : (closedScan low 0).2 = false := by
  rw [Bool.eq_false_iff, Ne, closedScan_first_upper (l := 1)]
  decide

example (p : SidePath 0 2 0 0) : (closedScan p (-1)).2 = true := by
  exact (closedScan_selected p (by decide) (-1)).2 (by simp)

example : ∃ a : ℂ, word 5 3 (1/110592) a = a ∧
    ((twist 0 (logisticTurns (· ^ 2) 1 5 (1/2) (1/110592)))^[15] a).im < 0 ∧ 0 < a.im := by
  let p : ℤ → Fin 1 × Bool := fun _ ↦ (0, true)
  obtain ⟨a, ⟨ha, z, hz, hr, rfl⟩, _⟩ :=
    selected_periodic_seed (n := 0) (m := 1) (q := 5) (h := 1/110592) (p := p)
      (by decide) (by norm_num) (by norm_num) (fun _ ↦ by decide) (fun _ ↦ rfl)
  refine ⟨z 0, ha, ?_, ?_⟩
  · rw [show 15 = 5 * 3 by decide, hz.block_point (by decide)]
    simpa [side, scanPath, p] using (hr 1).2.1
  · simpa [side, scanPath, p] using (hr 0).2.1

example : ∃ a : ℂ, word 5 3 (1/110592) a = a ∧ a.im < 0 := by
  let p : Path := fun _ ↦ (1, false)
  obtain ⟨a, ⟨ha, z, _, hr, rfl⟩, _⟩ :=
    unique_periodic_seed (N := 3) (m := 1) (q := 5) (h := 1/110592) (p := p)
      (by decide) (by decide) (by norm_num) (by norm_num) (fun _ ↦ by decide) (fun _ ↦ rfl)
  exact ⟨z 0, ha, by simpa [p, side] using (hr 0).2.1⟩

example : ∃ f : Fin 5 → ℂ, Function.Injective f ∧ ∀ i, word 5 4 (1/262144) (f i) = f i := by
  have hc : Fintype.card (SidePath 1 2 0 0) = 5 := by
    have he := card_sidePath ℕ (n := 1) 2 0 0
    rw [Nat.cast_id] at he
    rw [he]
    decide +kernel
  let e := (Fintype.equivFinOfCardEq hc).symm
  have ex (i : Fin 5) := (sidePath_periodic_seed (n := 1) (m := 1) (q := 5)
    (h := 1/262144) (e i) (by decide) (by decide) (by norm_num) (by norm_num)).exists
  choose f hf using ex
  refine ⟨f, ?_, fun i ↦ (hf i).1⟩
  intro i j hij
  obtain ⟨z, hz, hr, he⟩ := (hf i).2
  obtain ⟨w, hw, hs, he'⟩ := (hf j).2
  exact e.injective (sidePath_eq_of_seed_eq hz hw hr hs (he.trans (hij.trans he'.symm)))
```

```lean
import TDCSG
open TDCSG TDCSG.Supercritical TDCSG.CriticalRadius.FixedLens

example : RimTest 1 2 0 := (tangent 1 2 (by decide) (by decide)).1

example : ∃ p ∈ rimSeeds 3 5, (orbit 3 5 (entry p) (entry p) p).Finite ∧
    (orbit 3 5 (firstRadius 3 5) (firstRadius 3 5) p).Infinite := by
  have h : Admissible 3 5 := by unfold Admissible; decide
  obtain ⟨p, hp, he⟩ := (isLeast_firstRadius h).1
  exact ⟨p, hp, finite_orbit_entry (by decide) (by decide) hp, (infinite_iff h).mpr he.le⟩

example {k : ℕ} {B : ℝ} (hB : 2 ≤ B) (hU : overlapSuperRadius 5 10 ≤ B)
    (hk : CriticalRadius.FrameRate.coefficient 10 B * 3 ^ 8 < (k : ℝ) + 2) :
    ∃ b, IsGreatest (approx 5 10 k '' closure (rimSeeds 5 10)) b ∧
      b ≤ overlapSuperRadius 5 10 ∧ overlapSuperRadius 5 10 ≤ b + 1 := by
  obtain ⟨b, hb, hl, hu⟩ := gap_five_ten hB hU (by norm_num : (1 : ℝ) ≤ 3) hk
  exact ⟨b, hb, by linarith, by linarith⟩

example {p : ℂ} (h : entry p < overlapSuperRadius 7 7)
    (hp : value 7 7 p = overlapSuperRadius 7 7) :
    IsLocalMax (CriticalRadius.seedThreshold 7) p :=
  localMax (by unfold Admissible; decide) h hp

example : (2 : ℂ) ∉ rimSeeds 1 2 := by
  intro h
  have ht := (mem_rimSeeds_iff (by decide) (by decide)).mp h
  have hr : TDCSG.rotation 2 rightCenter 2 = 0 := by
    norm_num [TDCSG.rotation, rightCenter, Complex.exp_neg]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
    norm_num
  have hl := ht 2 (Or.inl rfl) 2 (Or.inl (mem_rotOrbit_self ..)) (mem_overlap_entry _)
    0 (Or.inr ⟨1, hr⟩)
  norm_num [entry, leftCenter, rightCenter, dist_eq_norm] at hl
```

</details>

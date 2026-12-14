# Independent review of one interior orbit and tenfold reference spins

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At order five every radius above the first critical value admits
prescribed Penrose crops in the orbit of zero at all sufficiently
deep golden contractions. At order ten, when one classical pixel
allows every slope, exact recovery of the transported qubit requires
at least nine reference spins prepared independently of the data.
Nine suffice. Both results are available through `import TDCSG`.
[Single-seed guide](physics-single-seed.md) ·
[Reference guide](walls-spin-reference.md)

## One orbit, strict tests and the choice of edges

Hearn's observation concerns a single interior orbit just past the
first critical radius. The original seed is unknown. The test here
starts at zero with centers $-1,1$ and clockwise turns on the closed
disks. Put $R=\sqrt{3+\varphi}$, $\zeta=\exp(2\pi i/5)$,
$E=\zeta-\zeta^2$, $\tau=\varphi-1$, $O=\mathbb Z[\zeta]$
and $M=2EO$. In $B(0,r-R)$ the orbit is exactly the restriction
of the five disjoint classes $\zeta^i-1+M$. The unrestricted
affine form gives necessity at every radius. Sufficiency uses
strictly positive slack.
[Local theorem](../../TDCSG/Physics/SingleSeed.lean) ·
[Affine description](physics-cloud.md)

A word acts from left to right. On the critical chord the empty word
at zero has slope one. Closure of the endpoints **with this slope**
gives translations $u$ by $a$ arbitrarily near $-E$. For a
translation by $d\in M$ and $|y|,|y+d|\le\rho<r-R$, the forward
and reverse uses of $u$ cost at most $R+\rho$. At the middle step
the corresponding lens about $-E$ has radius $\rho+|a+E|$.
For an arbitrary affine motion $f$ with $|f(0)|\le\rho$,
$z\mapsto f(z-a)+a$ moves $-E$ by at most $\rho+2|a+E|$.
Choose $t$ between $R+\rho$ and $r$ and take $|a+E|$ smaller
than both $(t-R-\rho)/2$ and $r-t$. The middle word can then
be shifted to $a$ at cost below $t+|a+E|$. Taking the maximum
of the two uniform test bounds in the guide gives one $s<r$.
The [validity predicate](../../TDCSG/CriticalRadius/Basic.lean)
checks both endpoints before each letter. Closed tests at $s$
are strict at $r$.

The [crop theorem](../../TDCSG/Physics/SingleSeedPenrose.lean)
uses both one-sided limits of a four-window selection. Every
tile meeting a crop of radius $L$ has its corners within $L+4$.
For each sufficiently large $k$, scale by $2E\tau^k$.
One word for each directed unit side then works throughout the
enlarged crop at that scale. The radius bound is uniform in $k$,
while the words can change. The downstream examples use
[tiling coverage](../../TDCSG/Walls/PentagridTiling.lean)
to produce a tile even for $L=0$, and test a common word at zero
and at the first translated point. At $R$ no word translating
by $2E\tau^k$ can pass all tests at two **fixed** distinct starts
for sufficiently large $k$, by the
[positive displacement bound](../../TDCSG/Family/WideWord.lean).
This control leaves open what is possible at starts that approach
one another.

The [rhomb obstruction](../../TDCSG/Physics/SingleSeedRhomb.lean)
applies to any translated base and both signs of the ratio
$\zeta^j$ for $1\le j\le4$. Four distinct classes would put a
fifth root in $2O$ by the parallelogram equation. A repeated
class gives an edge or diagonal in $M$. For a diagonal, twice
the first edge is already in $M$ by the affine form, so either
sign leads to $(1+\zeta^j)d\in M$. The inverse is
$-\zeta^j-\zeta^{3j}$. Hence both edges lie in $M$.
The explicit excluded vectors are $\pm\zeta^i E\tau^k$ for
natural $k$. The negative example takes a reversed side and
reversed second direction at arbitrary radius and base.

Every positive ball about zero has infinitely many orbit points
above $R$. Only finitely many prescribed tiles meet the ball.
The [incompatible fan](physics-rhombs.md) gives a further control.
The orbit theorem supplies no markings or intrinsic selector.
A next test is to fix an ordered word budget and compare both
prescribed crops with the incompatible fan at the same scale.
The [exterior observer](walls-observer-penrose.md) uses different
data.

## A transported qubit with a separate reference

The known active seed is fixed, $r\ge U_{10}$, and all the spins
at that site see the same lifted word. No spins are lost. The
decoder receives one joint state and a classical pixel label.
There is no finer position record. The earlier
[projector model](walls-spin-resolution.md) supplies the exact
spin projector classically. In the new model
[`FullPixel`](../../TDCSG/Walls/SpinReference.lean)
demands actual lifts with all ten squared phases in one pixel.
Their endpoints can differ. A relatively open core patch suffices
by density at each slope. With countably many measurable labels
and measurable singletons, the seed's own pixel works almost
everywhere, on one set of full measure for every spin count.

The raw tensor reduction is a written argument. Write $s$ for the
[moving-frame phase](../../TDCSG/Walls/SpinDoublet.lean), $z=s^2$
and $P_j$ for projection onto basis strings with zero count $j$
modulo ten. For a pure reference $u$, put $a_j=\|P_j u\|$.
The occupied vectors $P_j u/a_j$ are orthonormal. For data bit
zero use the reference vector at $j$, and for bit one use the
one at $j+1$. Both total zero counts are $j+1$ modulo ten,
including the wrap from nine to zero. `collective_phase` gives
$\bar s^{m+1}z\,z^j$ on either column. Removing the common
unit factor leaves amplitudes $z^j(a_j v_0,a_{j+1}v_1)$.
Every allowed profile is realized by placing $a_j$ on the string
with $j$ initial zeros for each occupied $j\le m$.

Restrict any raw decoding isometry to the occupied columns.
Conversely a charge decoder specifies an isometry on this same
subspace. In either direction unused orthogonal basis vectors can
be sent to a fixed output bit with distinct fresh environment labels.
The [Gram identity](../../TDCSG/Walls/SpinReferenceBasic.lean)
checks all pairs of columns. Projecting the two outputs at each
environment label onto $v$ gives the amplitude in `score`.
Stacking any finite family of channel operators with
$\sum_e K_e^*K_e=I$ gives precisely such an isometry. The general
channel representation theorem and the raw basis change are outside
the Lean result.

For a fixed pure profile let $C=\sum_j a_j a_{j+1}$.
The [upper bound](../../TDCSG/Walls/SpinReferenceAverage.lean)
uses two equatorial probes common to all references and decoders.
Their global phase in Lean is immaterial. Summing over ten slopes
kills all cross terms between charges. Within a sector the two
probes give at most $(a_j+a_{j+1})^2/2$ after averaging over slopes.
Summing over sectors and averaging the probes gives $(1+C)/2$.
A finite random preparation has the same optimized ceiling because
the bound uses the same lifts and probes for each component, even
if the isometry can depend on the preparation label. This is a
bound on mean fidelity at every input and word. The spin count is
fixed across the mixture.

[Discarding the charge](../../TDCSG/Walls/SpinReferenceDecoder.lean)
keeps populations and scales each coherence by $C$. This attains
the fixed-profile bound. The
[weighted difference identity](../../TDCSG/Walls/SpinReferencePath.lean)
gives maximum $C=\cos(\pi/(m+2))$ through eight spins and one
from nine. The examples verify $1/2$ and $3/4$ fidelity at zero
and one spins, rule out perfect recovery for eight even for a
two-component mixture, and check both off-diagonal units at nine.
A nine-spin reference concentrated in one charge destroys both
coherences. For a finite pure product reference the overlap with
its one-step rotation is, up to phase, a product of nonzero factors
$1-p_i+p_i\exp(2\pi i/10)$. Uniform charge norms would make
the overlap zero. This product-state obstruction is written.
A next test is whether finite word budgets realize all ten slopes
in a specified pixel. Finding the first such budget would turn
the unrestricted converse into a finite experiment.

## Public checks

All eight source modules passed `lake env lean` individually.
`lake build TDCSG` passed 9,920 jobs with 20 existing unused-tactic
warnings in the eightfold and twelvefold critical-radius files.
`lake test` passed 4,654 engine checks. PILean checked all 16 animations
with zero errors and no labels closer than three pixels.
The fifteen downstream examples below passed through `import TDCSG`.
The sources contain no proof placeholders, native decision proofs
or new axioms.

All 77 public declarations including generated ones passed `#check`
and `#print axioms`. The only axioms were `propext`, `Classical.choice`
and `Quot.sound`. Every root matched its expected kind in the
295,526,206-byte export, containing 33,364 theorems, 9,316 definitions,
929 inductive types, 1,028 constructors and 931 recursors.
Lean 4.36.0 accepted the export in the empty default kernel.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TDCSG.Physics.SingleSeed` | 5 | 0 | 0 | 0 | 0 |
| `TDCSG.Physics.SingleSeedPenrose` | 3 | 0 | 0 | 0 | 0 |
| `TDCSG.Physics.SingleSeedRhomb` | 3 | 0 | 0 | 0 | 0 |
| `TDCSG.Walls.SpinReference` | 10 | 1 | 0 | 0 | 0 |
| `TDCSG.Walls.SpinReferenceAverage` | 3 | 0 | 0 | 0 | 0 |
| `TDCSG.Walls.SpinReferenceBasic` | 10 | 21 | 2 | 2 | 2 |
| `TDCSG.Walls.SpinReferenceDecoder` | 5 | 3 | 0 | 0 | 0 |
| `TDCSG.Walls.SpinReferencePath` | 7 | 0 | 0 | 0 | 0 |

## Reproducing the replay

Follow the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and its [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
with the following selector. Add a `#check` for each name before
the axiom checks. Prefix each Lake invocation with
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2`.
Run the example block in a fresh scratch file using `lake env lean`.

```lean
  let selected (m : Name) := [
    `TDCSG.Physics.SingleSeed, `TDCSG.Physics.SingleSeedPenrose,
    `TDCSG.Physics.SingleSeedRhomb, `TDCSG.Walls.SpinReference,
    `TDCSG.Walls.SpinReferenceAverage, `TDCSG.Walls.SpinReferenceBasic,
    `TDCSG.Walls.SpinReferenceDecoder, `TDCSG.Walls.SpinReferencePath].contains m
```

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open Filter Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped Classical Topology ComplexConjugate

section Seed
open TDCSG.Five TDCSG.Five.Label
local notation "R" => criticalRadius 5

example {r : ℝ} (hr : R < r) (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧
      gridRhomb z i j ∈ rhombTiles (penroseSide m) ∧ 0 ∈ gridRhomb z i j ∧
      ∀ x ∈ rhombVertices z i j, chordScale k * x ∈ orbit 5 5 r r 0 := by
  obtain ⟨T, hT, hz⟩ := (penroseSide_rhombTiling m).covers 0
  obtain ⟨s, hs, hk⟩ := eventually_penrose_crop_zero hr m 0
  filter_upwards [hk] with k h
  obtain ⟨z, i, j, hij, rfl, hv⟩ := h.1 T hT ⟨0, hz, mem_closedBall_self le_rfl⟩
  exact ⟨z, i, j, hij, hT, hz, fun x hx ↦ orbit_mono 5 5 hs.le hs.le 0 (hv x hx)⟩

example {r : ℝ} (hr : R < r) :
    ∃ s < r, ∀ᶠ k : ℕ in atTop, ∃ w, WordValid 5 s w 0 0 ∧
      WordValid 5 s w (chordScale k) (chordScale k) ∧
      applyWord 5 r w 0 = chordScale k ∧
      applyWord 5 r w (chordScale k) = chordScale k + chordScale k := by
  obtain ⟨s, hs, hk⟩ := eventually_penrose_crop_zero hr 1 1
  refine ⟨s, hs, ?_⟩
  filter_upwards [hk] with k h
  obtain ⟨w, hg, hv⟩ := h.2 0 true
  simp only [ite_true, dir_zero, mul_one] at hg hv
  have h₀ := hv 0 (by norm_num) (by norm_num)
  have h₁ := hv 1 (by norm_num) (by norm_num)
  simp only [mul_zero] at h₀
  simp only [mul_one] at h₁
  refine ⟨w, h₀, h₁, ?_, ?_⟩
  · rw [IntervalWalk.applyWord_eq_globalWord_of_valid (h₀.mono hs.le), hg, zero_add]
  · rw [IntervalWalk.applyWord_eq_globalWord_of_valid (h₁.mono hs.le), hg]

example (k : ℕ) (r : ℝ) (z : ℂ) :
    let d := -(dir 3 * (chordScale k / 2))
    let e := -(dir 2 * d)
    ¬ ({z, z + d, z + e, z + d + e} : Set ℂ) ⊆ orbit 5 5 r r 0 :=
  half_chordScale_rhomb_not_subset_orbit_zero k 3 false (j := 2) (by decide) (.inr rfl)

example {p : ℂ} (hp : p ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ¬ ∃ w, WordValid 5 R w 0 0 ∧ WordValid 5 R w p p ∧
      ∀ z, globalWord 5 w z = z + chordScale k := by
  obtain ⟨s, hs, δ, hδ, hd⟩ :=
    exists_pos_le_norm_of_wide_translation_word
      (infiniteRadii_nonempty_iff.mpr (.inl (rfl : 5 = 5))) (dist_pos.mpr hp.symm)
  filter_upwards [tendsto_chordScale.norm.eventually_lt_const
    (show ‖(0 : ℂ)‖ < δ by simpa using hδ)] with k hk
  rintro ⟨w, h₀, h₁, hg⟩
  exact hk.not_ge (hd hs.le le_rfl h₀ h₁ (chordScale_ne_zero k) hg)

example {r : ℝ} (hr : R < r) :
    (orbit 5 5 r r 0 ∩ ball 0 (r - R)).Infinite ∧
      {T ∈ rhombTiles (penroseSide 0) | (T ∩ closedBall 0 (r - R)).Nonempty}.Finite :=
  ⟨orbit_zero_inter_ball_infinite hr (sub_pos.mpr hr), (penroseSide_rhombTiling 0).finite _⟩

example {x y : ℂ} (hx : x ∈ Algebra.adjoin ℤ ({zeta} : Set ℂ))
    (hy : y ∈ Algebra.adjoin ℤ ({zeta} : Set ℂ)) :
    dir 1 - 1 + 2 * pointE.embed * x ≠ dir 4 - 1 + 2 * pointE.embed * y :=
  affine_classes_zero_ne (by decide) hx hy

example :
    ∃ s < R + 1 / 100, ∀ w : List Letter, ‖globalWord 5 w 0‖ ≤ 1 / 200 →
      ∃ v, WordValid 5 s v 0 0 ∧ ∀ z, globalWord 5 v z = globalWord 5 w z :=
  strict_word_of_near_zero (by linarith)

end Seed

section Spin
open TDCSG.SpinDoublet TDCSG.SpinDoublet.Reference
local notation "U" => overlapSuperRadius 10 10
local notation "B" => ball (0 : ℂ) (1 / 2)

private theorem lower : 1 < U := by
  rw [overlapSuperRadius_ten]
  exact (by norm_num : (1 : ℝ) < 1.64).trans TenCover.radius_bounds.1

private noncomputable def pixel (p : ℂ) : Bool := decide (p ∈ B)

private theorem full : FullPixel U 0 pixel true := by
  have h : (0 : ℂ) ∈ activeCore 10 10 U := by
    apply overlap_subset_activeCore
    simp [overlap, leftDisk, rightDisk, leftCenter, rightCenter, lower.le]
  apply fullPixel_of_patch le_rfl h
  exact ⟨B, isOpen_ball, ⟨0, by simp, h⟩, fun p hp ↦ decide_eq_true hp.1⟩

private theorem pos : 0 < U := zero_lt_one.trans lower

example (b : ℝ) :
    (∃ (A : Profile 0) (D : Bool → Decoder), Guarantees U 0 pixel A D b) ↔ b ≤ 1 / 2 := by
  rw [fidelity_iff pos full]
  norm_num [optimum, Real.cos_pi_div_two]

example (b : ℝ) :
    (∃ (A : Profile 1) (D : Bool → Decoder), Guarantees U 0 pixel A D b) ↔ b ≤ 3 / 4 := by
  rw [fidelity_iff pos full]
  norm_num [optimum, Real.cos_pi_div_three]

example : ¬∃ (A : Profile 8) (D : Bool → Decoder), Guarantees U 0 pixel A D 1 := by
  rw [perfect_iff pos full]
  decide

example (A : Bool → Profile 8) (D : Bool → Bool → Decoder) :
    ¬ ∀ (G : spinLiftGroup 10 U) (v : SpinFiber), IsPure v →
      1 ≤ ∑ i : Fin 2, (1 / 2 : ℝ) * score (A (i == 0)) (D (i == 0) (pixel (G.val.1 0)))
        (spinLiftPhase G.val 0 ^ 2) v := by
  intro h
  have hb := mixture_bound full (fun _ : Fin 2 ↦ 1 / 2) (by intro; norm_num)
    (by norm_num [Fin.sum_univ_two]) (fun i ↦ A (i == 0)) (fun i ↦ D (i == 0)) h
  exact (by decide : ¬9 ≤ 8) ((perfect_iff pos full 8).mp ((fidelity_iff pos full 8 1).mpr hb))

example : ∃ A : Profile 9, ∀ G : spinLiftGroup 10 U,
    entry A keep (spinLiftPhase G.val 0 ^ 2) 0 1 0 1 = 1 ∧
    entry A keep (spinLiftPhase G.val 0 ^ 2) 1 0 1 0 = 1 ∧
    entry A keep (spinLiftPhase G.val 0 ^ 2) 0 1 1 0 = 0 := by
  obtain ⟨A, hA⟩ := exists_identity pos 0 (le_refl 9)
  exact ⟨A, fun G ↦ by simp [hA]⟩

example (G : spinLiftGroup 10 U) :
    let s := spinLiftPhase G.val 0
    s ^ 10 = conj s ^ 10 := by
  have h := collective_phase (m := 9) pos G 0 (w := 10) le_rfl 9 (by decide)
  have h' := collective_phase (m := 9) pos G 0 (w := 0) (by decide) 9 (by decide)
  simpa using h.trans h'.symm

private noncomputable def oneCharge : Profile 9 where
  a j := if j = 0 then 1 else 0
  nonneg j := by split <;> norm_num
  unit := by simp
  support j h := by omega

example : ¬∃ D, Guarantees U 0 pixel oneCharge D 1 := by
  rw [fixed_perfect_iff pos full]
  intro h
  have he := h 0
  norm_num [oneCharge] at he

example (G : spinLiftGroup 10 U) :
    entry oneCharge keep (spinLiftPhase G.val 0 ^ 2) 0 1 0 1 = 0 := by
  have hz : ‖spinLiftPhase G.val 0 ^ 2‖ = 1 := by
    rw [norm_pow, norm_phase (by decide) pos G.property, one_pow]
  rw [keep_entry oneCharge hz]
  have hc : oneCharge.overlap = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h : i = 0 <;> simp [oneCharge, h]
  simp [hc]

end Spin
```

</details>

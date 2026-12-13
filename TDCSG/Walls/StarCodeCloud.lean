/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarCodeEdges
import TDCSG.Walls.PenrosePeriods
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.CriticalRadius.Five

/-!
# Uniform Penrose edge words above the fivefold critical radius

For every `r > criticalRadius 5` there exist `s < r` and `ρ > 0` such that at every
sufficiently deep golden deflation.

* `starCloud n` injects each `penroseSide k` into the orbit of `-E` at radius `s`.
* A single word per signed direction works on the entire graph and at all common
  offsets of norm at most `ρ`. In fact a single word works per directed difference.
* At radius 11/5 the depth 16 and tolerance 1/100 suffice.
* Conversely, even an injection into one orbit at some `s < r` forces `criticalRadius 5 < r`.
-/

@[expose] public section

open Set Filter Topology TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.Five

open Cyc

local notation "E" => embed pointE
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)
local notation "R" => criticalRadius 5

namespace Label

/-- Internal coordinate of a physical module point, extended by zero off the module. -/
noncomputable def starInternal : ℂ → ℂ := Function.extend proj internal 0

/-- Encoding of a vertex at the nth golden deflation about the critical seed. -/
noncomputable def starCloud (n : ℕ) (x : ℂ) : ℂ := -E + chordScale n * starInternal x

@[simp] theorem starInternal_proj (a : Label) : starInternal (proj a) = internal a := by
  have hf : Function.FactorsThrough internal proj := by
    intro a b h
    rw [← sub_eq_zero, ← internal_sub, internal_eq_zero_iff_proj_eq_zero, map_sub, h, sub_self]
  exact hf.extend_apply 0 a

@[simp] theorem starCloud_proj (n : ℕ) (a : Label) :
    starCloud n (proj a) = -E + chordScale n * internal a := by
  rw [starCloud, starInternal_proj]

/-- Deflation at any fixed depth retains all physical vertices. -/
theorem starCloud_injOn (n k : ℕ) : InjOn (starCloud n) (penroseSide k) := by
  intro x hx y hy he
  obtain ⟨a, rfl, -⟩ := exists_label_of_penroseSide hx
  obtain ⟨b, rfl, -⟩ := exists_label_of_penroseSide hy
  rwa [starCloud_proj, starCloud_proj, add_right_inj, mul_right_inj' (chordScale_ne_zero _),
    ← sub_eq_zero, ← internal_sub, internal_eq_zero_iff_proj_eq_zero, map_sub, sub_eq_zero] at he

/-- All internal coordinates of the one-sided vertices lie in one bounded slice of ℤ[ζ]. -/
theorem starInternal_mem {k : ℕ} {x : ℂ} (hx : x ∈ penroseSide k) :
    starInternal x ∈ O ∧ ‖starInternal x‖ ≤ 3 := by
  obtain ⟨a, rfl, -, -, ha⟩ := exists_label_of_penroseSide hx
  rw [starInternal_proj]
  refine ⟨?_, ha⟩
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  change (∑ i, (a i : ℂ) * dir i ^ 2) ∈ O
  exact sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (pow_mem (pow_mem hz _) _)

end Label

/-- A quantitative uniform translation bound for all layers of deflation at once. -/
theorem bounded_cyclotomic_words {r ρ : ℝ} (hρ : 0 < ρ) (hρr : 4 * ρ < r - R) :
    ∃ s < r, ∀ (n : ℕ) (B : ℝ), ‖chordScale n‖ * B ≤ ρ →
      ∀ d ∈ O, ‖d‖ ≤ B → ‖chordScale n * d‖ ≤ ρ ∧
        ∃ w, (∀ z, globalWord 5 w z = z + chordScale n * d) ∧
          ∀ y : ℂ, ‖y‖ ≤ 2 * ρ → WordValid 5 s w (-E + y) (-E + y) := by
  obtain ⟨s, hs, hw⟩ := cyclotomic_words (show 2 * (2 * ρ) < r - R by linarith)
  have ht : ((φ - 1 : ℝ) : ℂ) ∈ O := by
    have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← zeta_add_zeta_pow_four]
    exact add_mem hz (pow_mem hz _)
  refine ⟨s, hs, fun n B hn d hd hb ↦ ?_⟩
  have hsmall : ‖chordScale n * d‖ ≤ ρ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans hn
  refine ⟨hsmall, ?_⟩
  have he : chordScale n * d = 2 * E * (((φ - 1 : ℝ) : ℂ) ^ n * d) := by
    rw [chordScale, mul_comm _ (2 * E), mul_assoc]
  rw [he] at hsmall ⊢
  exact hw _ (mul_mem (pow_mem ht _) hd) (by linarith)

/-- Uniformly on an arbitrary bounded slice of the cyclotomic ring, every deflated
translation acts on the same ball by a single strict word. -/
theorem eventually_bounded_cyclotomic_words {r : ℝ} (hr : R < r) (B : ℝ) :
    ∃ s < r, ∃ ρ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ d ∈ O, ‖d‖ ≤ B → ‖chordScale n * d‖ ≤ ρ ∧
        ∃ w, (∀ z, globalWord 5 w z = z + chordScale n * d) ∧
          ∀ y : ℂ, ‖y‖ ≤ 2 * ρ → WordValid 5 s w (-E + y) (-E + y) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_between (show 0 < (r - R) / 4 by linarith)
  obtain ⟨s, hs, hw⟩ := bounded_cyclotomic_words hρ (r := r) (by linarith)
  refine ⟨s, hs, ρ, hρ, ?_⟩
  filter_upwards [(tendsto_chordScale.norm.mul_const B).eventually_lt_const
    (show ‖(0 : ℂ)‖ * B < ρ by simpa using hρ)] with n hn
  exact hw n B hn.le

namespace Label

/-- One word for each bounded displacement, valid on the whole bounded internal patch
and with a common tolerance for physical offsets. -/
def StarCloudWords (s ρ : ℝ) (n : ℕ) : Prop :=
  ∀ d ∈ O, ‖d‖ ≤ 6 → ∃ w, (∀ z, globalWord 5 w z = z + chordScale n * d) ∧
    ∀ a : ℂ, ‖a‖ ≤ 3 → ∀ u : ℂ, ‖u‖ ≤ ρ →
      WordValid 5 s w (-E + chordScale n * a + u) (-E + chordScale n * a + u)

private theorem starCloudWords_of_ball {s ρ : ℝ} {n : ℕ}
    (hn : ∀ d ∈ O, ‖d‖ ≤ 6 → ‖chordScale n * d‖ ≤ ρ ∧
      ∃ w, (∀ z, globalWord 5 w z = z + chordScale n * d) ∧
        ∀ y : ℂ, ‖y‖ ≤ 2 * ρ → WordValid 5 s w (-E + y) (-E + y)) :
    StarCloudWords s ρ n := by
  intro d hd hb
  obtain ⟨w, he, hv⟩ := (hn d hd hb).2
  refine ⟨w, he, fun a ha u hu ↦ ?_⟩
  have hl := (hn 3 (ofNat_mem _ _) (by rw [Complex.norm_ofNat]; norm_num)).1
  rw [norm_mul, Complex.norm_ofNat] at hl
  have hsmall : ‖chordScale n * a‖ ≤ ρ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans hl
  rw [add_assoc]
  exact hv _ (by linarith [norm_add_le (chordScale n * a) u])

/-- All sufficiently deep deflations work at a common smaller radius with uniform slack. -/
theorem eventually_starCloudWords {r : ℝ} (hr : R < r) :
    ∃ s < r, ∃ ρ > 0, ∀ᶠ n : ℕ in atTop, StarCloudWords s ρ n := by
  obtain ⟨s, hs, ρ, hρ, hh⟩ := eventually_bounded_cyclotomic_words hr 6
  refine ⟨s, hs, ρ, hρ, ?_⟩
  exact hh.mono fun _ hn ↦ starCloudWords_of_ball hn

/-- The sixteenth deflation already allows offsets up to 1/100 at radius 11/5,
where the finite necklace orbit still coexists with infinite orbits. -/
theorem starCloudWords_eleven_fifths :
    R < 11 / 5 ∧ (11 : ℝ) / 5 < Supercritical.necklaceRadius 5 ∧
      ∃ s < (11 : ℝ) / 5, StarCloudWords s (1 / 100) 16 := by
  have ht : φ - 1 ≤ 5 / 8 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hR : R < 54 / 25 := by
    rw [criticalRadius_five]
    apply (Real.sqrt_lt' (by norm_num)).mpr
    linarith
  have hS : (11 : ℝ) / 5 < Supercritical.necklaceRadius 5 := by
    rw [Supercritical.necklaceRadius_five]
    have h : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h' : 11 / 10 < Real.sqrt (4 - Real.sqrt 5) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  obtain ⟨s, hs, hw⟩ := bounded_cyclotomic_words (r := 11 / 5) (ρ := 1 / 100)
    (by norm_num) (by linarith)
  refine ⟨by linarith, hS, s, hs, starCloudWords_of_ball (hw 16 6 ?_)⟩
  have hE : ‖E‖ ≤ 5 / 4 := by
    rw [show E = zeta * (1 - zeta) by simp [pointE, embed, mul_add, sq, sub_eq_add_neg],
      norm_mul, norm_zeta, one_mul]
    change shortChord ≤ 5 / 4
    nlinarith [shortChord_sq, Real.one_lt_goldenRatio, Real.goldenRatio_sq]
  rw [chordScale, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio), norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ (5 / 8 : ℝ) ^ 16 * (2 * (5 / 4)) * 6 := by
      gcongr
      exact sub_nonneg.mpr Real.one_lt_goldenRatio.le
    _ ≤ 1 / 100 := by norm_num

variable {s ρ r : ℝ} {n k : ℕ} {x y u : ℂ}

/-- Vertices with a common offset lie in the orbit of the correspondingly shifted seed. -/
theorem StarCloudWords.add_mem_orbit (h : StarCloudWords s ρ n) (hs : s ≤ r)
    (hx : x ∈ penroseSide k) (hu : ‖u‖ ≤ ρ) :
    starCloud n x + u ∈ orbit 5 5 r r (-E + u) := by
  obtain ⟨hd, hb⟩ := starInternal_mem hx
  obtain ⟨w, he, hv⟩ := h _ hd (by linarith)
  have hw := (hv 0 (by norm_num) u hu).mono hs
  rw [mul_zero, add_zero] at hw
  rw [starCloud, add_right_comm, ← he, ← IntervalWalk.applyWord_eq_globalWord_of_valid hw]
  exact applyWord_mem_orbit _ (mem_orbit_self ..)

theorem StarCloudWords.mem_orbit (h : StarCloudWords s ρ n) (hs : s ≤ r)
    (hρ : 0 ≤ ρ) (hx : x ∈ penroseSide k) :
    starCloud n x ∈ orbit 5 5 r r (-E) := by
  simpa only [add_zero] using h.add_mem_orbit hs hx (u := 0) (by simpa using hρ)

/-- A single word for each directed difference, also valid at every other vertex
of either side, throughout the allowed offsets. -/
theorem StarCloudWords.difference (h : StarCloudWords s ρ n)
    (hx : x ∈ penroseSide k) (hy : y ∈ penroseSide k) :
    ∃ w, (∀ z, globalWord 5 w z = z + (starCloud n y - starCloud n x)) ∧
      ∀ (j : ℕ) (p : ℂ), p ∈ penroseSide j → ∀ u : ℂ, ‖u‖ ≤ ρ →
        WordValid 5 s w (starCloud n p + u) (starCloud n p + u) := by
  obtain ⟨ha, ha'⟩ := starInternal_mem hx
  obtain ⟨hb, hb'⟩ := starInternal_mem hy
  obtain ⟨w, he, hv⟩ := h _ (sub_mem hb ha)
    (by linarith [norm_sub_le (starInternal y) (starInternal x)])
  refine ⟨w, ?_, fun _ _ hp ↦ hv _ (starInternal_mem hp).2⟩
  intro z
  rw [starCloud, starCloud, add_sub_add_left_eq_sub, ← mul_sub, he]

/-- Each directed basis step has one prescribed word for all sources, all common offsets,
both sides and every larger radius. -/
theorem StarCloudWords.step (h : StarCloudWords s ρ n) (a : Label)
    (ha : ∃ i, a = basis i ∨ a = -basis i) :
    ∃ w, (∀ z, globalWord 5 w z = z + chordScale n * internal a) ∧
      ∀ (k : ℕ) (x : ℂ), x ∈ penroseSide k → ∀ u : ℂ, ‖u‖ ≤ ρ →
        ∀ r ≥ s, WordValid 5 r w (starCloud n x + u) (starCloud n x + u) ∧
          applyWord 5 r w (starCloud n x + u) = starCloud n (x + proj a) + u := by
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  have hm : internal a ∈ O := by
    change (∑ i, (a i : ℂ) * dir i ^ 2) ∈ O
    exact sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (pow_mem (pow_mem hz _) _)
  have hb : ‖internal a‖ ≤ 6 := by
    obtain ⟨i, rfl | rfl⟩ := ha <;> norm_num [internal_neg, internal_basis, norm_pow]
  obtain ⟨w, he, hv⟩ := h _ hm hb
  refine ⟨w, he, fun k x hx u hu r hr ↦ ?_⟩
  have hw := (hv _ (starInternal_mem hx).2 u hu).mono hr
  change WordValid 5 r w (starCloud n x + u) (starCloud n x + u) at hw
  refine ⟨hw, ?_⟩
  obtain ⟨b, rfl, -⟩ := exists_label_of_penroseSide hx
  rw [IntervalWalk.applyWord_eq_globalWord_of_valid hw, he, ← map_add, starCloud_proj,
    starCloud_proj, internal_add]
  ring

/-- A single word implements every occurrence of the same directed edge. -/
theorem StarCloudWords.edge (h : StarCloudWords s ρ n) (d : ℂ)
    (hd : ∃ i, d = dir i ∨ d = -dir i) :
    ∃ w, ∀ (k : ℕ) (x : ℂ), x ∈ penroseSide k → ∀ u : ℂ, ‖u‖ ≤ ρ →
      ∀ r ≥ s, WordValid 5 r w (starCloud n x + u) (starCloud n x + u) ∧
        applyWord 5 r w (starCloud n x + u) = starCloud n (x + d) + u := by
  obtain ⟨i, rfl | rfl⟩ := hd
  · obtain ⟨w, -, hw⟩ := h.step (basis i) ⟨i, Or.inl rfl⟩
    exact ⟨w, by rwa [proj_basis] at hw⟩
  · obtain ⟨w, -, hw⟩ := h.step (-basis i) ⟨i, Or.inr rfl⟩
    exact ⟨w, by rwa [map_neg, proj_basis] at hw⟩

/-- An infinite vertex set is needed for the converse radius bound. -/
theorem penroseSide_infinite (k : ℕ) : (penroseSide k).Infinite := by
  intro hf
  obtain ⟨B, hb, hB⟩ := hf.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  obtain ⟨t, ht, hd⟩ := (penroseSide_delone_meyer k).1.1
  let z := ((B + t + 1 : ℝ) : ℂ)
  obtain ⟨p, hp, h⟩ := hd z
  have hp' := Metric.mem_closedBall.mp (hB hp)
  rw [dist_zero_right] at hp'
  have he : ‖z‖ = B + t + 1 := Complex.norm_of_nonneg (by positivity)
  linarith [norm_sub_norm_le z p]

/-- Even an arbitrary injection of one side into one orbit with a common smaller
test radius forces strict inequality at the critical radius. -/
theorem penrose_orbit_embedding_iff (k : ℕ) (r : ℝ) :
    (∃ s < r, ∃ p : ℂ, ∃ f : ℂ → ℂ, InjOn f (penroseSide k) ∧
      MapsTo f (penroseSide k) (orbit 5 5 s s p)) ↔ R < r := by
  constructor
  · rintro ⟨s, hs, p, f, hi, hm⟩
    have hinf := (infinite_image_iff hi).mpr (penroseSide_infinite k)
    exact (criticalRadius_le (infinite_GG_of_infinite_orbit
      (hinf.mono hm.image_subset))).trans_lt hs
  · intro hr
    obtain ⟨s, hs, ρ, hρ, hh⟩ := eventually_starCloudWords hr
    obtain ⟨n, hn⟩ := hh.exists
    exact ⟨s, hs, -E, starCloud n, starCloud_injOn n k, fun _ hx ↦
      hn.mem_orbit le_rfl hρ.le hx⟩

/-- The threshold remains the same when requiring all sufficiently deep golden
deflations and a single word per directed difference with uniform offset tolerance. -/
theorem starCloudWords_iff (r : ℝ) :
    (∃ s < r, ∃ ρ > 0, ∀ᶠ n : ℕ in atTop, StarCloudWords s ρ n) ↔ R < r := by
  refine ⟨?_, eventually_starCloudWords⟩
  rintro ⟨s, hs, ρ, hρ, hh⟩
  obtain ⟨n, hn⟩ := hh.exists
  exact (penrose_orbit_embedding_iff 0 r).mp ⟨s, hs, -E, starCloud n, starCloud_injOn n 0,
    fun _ hx ↦ hn.mem_orbit le_rfl hρ.le hx⟩

end Label

end TDCSG.Five

end

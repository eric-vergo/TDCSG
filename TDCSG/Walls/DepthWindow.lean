/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DepthRounding
public import TDCSG.Walls.StarCodeCloud
import TDCSG.Walls.StarLowerAffine
import TDCSG.CriticalRadius.ChordReach
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# The signed word budget of the interior fivefold orbit of zero

The internal norm grows at most linearly with word length at every radius.
Conversely on any smaller closed central patch above criticality, every orbit
point has a word of length at most a constant times one plus its internal norm.
The proof uses a finite set of actual translation words on the patch.
-/

@[expose] public section

open Filter Set TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.Five

open Label

local notation "R" => criticalRadius 5

/-- Every endpoint of at most n signed interior turns of zero, including zero itself. -/
def depthImage (r : ℝ) (n : ℕ) : Set ℂ :=
  {x | ∃ w : List Letter, w.length ≤ n ∧ applyWord 5 r w 0 = x}

variable {r ρ : ℝ} {n : ℕ} {x y : ℂ}

theorem depthImage_subset_orbit (r : ℝ) (n : ℕ) :
    depthImage r n ⊆ orbit 5 5 r r 0 := by
  rintro _ ⟨w, -, rfl⟩
  exact applyWord_mem_orbit _ (mem_orbit_self ..)

/-- The outer window uses the long chord in the internal plane, even with idle turns. -/
theorem depthImage_internal_le (hx : x ∈ depthImage r n) :
    ‖starInternal x‖ ≤ longChord * n := by
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨v, hv, -, he⟩ := exists_short_globalWord r w 0
  obtain ⟨_, a, _, hg, -, hb⟩ := globalWord_affine_bound v
  rw [← he, hg, mul_zero, zero_add, starInternal_proj]
  exact hb.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv.trans hw) longChord_pos.le)

/-- Inverse-depth separation holds globally, even below the critical radius. -/
theorem depthImage_separation (hx : x ∈ depthImage r n) (hy : y ∈ depthImage r n)
    (hne : x ≠ y) : shortChord ≤ 2 * n * dist x y := by
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    simp only [Nat.le_zero, List.length_eq_zero_iff] at hw hv
    exact hne (by rw [hw, hv])
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (show 1 ≤ 2 * (n : ℝ) by linarith)
    Real.one_lt_goldenRatio
  obtain ⟨a, ⟨ha, rfl⟩, -⟩ := orbit_zero_lift (depthImage_subset_orbit r n hx)
  obtain ⟨b, ⟨hb, rfl⟩, -⟩ := orbit_zero_lift (depthImage_subset_orbit r n hy)
  have hi := depthImage_internal_le hx
  have hj := depthImage_internal_le hy
  rw [starInternal_proj] at hi hj
  have hd : shortChord * (φ - 1) ^ k ≤ dist (proj a) (proj b) := by
    rw [dist_eq_norm, ← map_sub]
    by_contra! h
    have he := internal_lower_of_proj_lt k (a := a - b) (by rw [map_sub, ha, hb, sub_zero])
      (sub_ne_zero.mpr (fun he ↦ hne (congrArg proj he))) h
    rw [internal_sub] at he
    linarith [mul_lt_mul_of_pos_left hk' longChord_pos,
      norm_sub_le (internal a) (internal b)]
  have he : φ ^ k * (φ - 1) ^ k = 1 := by
    rw [← mul_pow, show φ * (φ - 1) = 1 by nlinarith [Real.goldenRatio_sq], one_pow]
  calc
    _ = φ ^ k * (shortChord * (φ - 1) ^ k) := by rw [mul_left_comm, he, mul_one]
    _ ≤ _ := mul_le_mul hk hd (mul_nonneg shortChord_pos.le
      (pow_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le) _)) (by positivity)

private theorem terminal_budget (r ρ B : ℝ) :
    ∀ᶠ C : ℕ in atTop, ∀ x ∈ orbit 5 5 r r 0, ‖x‖ ≤ ρ →
      ‖starInternal x‖ ≤ B → x ∈ depthImage r C := by
  have h : ∀ᶠ C : ℕ in atTop, ∀ a ∈ {a : Label | weight a = 0 ∧ ‖proj a‖ ≤ ρ ∧
      ‖internal a‖ ≤ B}, proj a ∈ orbit 5 5 r r 0 → proj a ∈ depthImage r C := by
    rw [eventually_all_finite (finite_window 0 ρ B)]
    intro a _
    by_cases ha : proj a ∈ orbit 5 5 r r 0
    · obtain ⟨g, hg, he⟩ := ha
      obtain ⟨w, hw⟩ := exists_applyWord_eq hg
      exact (eventually_ge_atTop w.length).mono fun _ hC _ ↦ ⟨w, hC, (hw 0).trans he⟩
    · exact Eventually.of_forall fun _ h' ↦ (ha h').elim
  filter_upwards [h] with C hC x hx hp hi
  obtain ⟨a, ⟨ha, rfl⟩, -⟩ := orbit_zero_lift hx
  rw [starInternal_proj] at hi
  exact hC a ⟨ha, hp, hi⟩ hx

private theorem translation_budget (hr : ρ < r - R) (B : ℝ) :
    ∀ᶠ C : ℕ in atTop, ∀ a ∈ {a : Label | weight a = 0 ∧ ‖proj a‖ ≤ ρ ∧ ‖internal a‖ ≤ B},
      ∃ w : List Letter, w.length ≤ C ∧ ∀ y : ℂ, ‖y‖ ≤ ρ → ‖y + 2 * proj a‖ ≤ ρ →
        applyWord 5 r w y = y + 2 * proj a := by
  obtain ⟨s, hs, h⟩ := cyclotomic_lens_zero hr
  rw [eventually_all_finite (finite_window 0 ρ B)]
  intro a ha
  obtain ⟨u, hu, he⟩ := proj_eq_pointE_mul ha.1
  obtain ⟨w, hw, hv⟩ := h _ hu
  filter_upwards [eventually_ge_atTop w.length] with C hC
  refine ⟨w, hC, ?_⟩
  rw [he, ← mul_assoc]
  exact fun y hy hy' ↦ (IntervalWalk.applyWord_eq_globalWord_of_valid
    ((hv y hy hy').mono hs.le)).trans (hw y)

private theorem reduce_internal {B : ℝ} (hB : 0 < B)
    (h : ∀ x z : ℂ, ∃ a : Label, weight a = 0 ∧
      ‖x - 2 * proj a‖ ≤ ρ ∧ ‖z - 2 * internal a‖ ≤ B)
    (hx : x ∈ orbit 5 5 r r 0) (hp : ‖x‖ ≤ ρ) (hi : B + 1 < ‖starInternal x‖) :
    ∃ a : Label, weight a = 0 ∧ ‖proj a‖ ≤ ρ ∧ ‖internal a‖ ≤ B + 1 ∧
      ‖x - 2 * proj a‖ ≤ ρ ∧ ‖starInternal (x - 2 * proj a)‖ ≤ ‖starInternal x‖ - 1 := by
  let t := (B + 1) / ‖starInternal x‖
  have hx' : 0 < ‖starInternal x‖ := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one hx').mpr hi.le
  have he : t * ‖starInternal x‖ = B + 1 := div_mul_cancel₀ _ hx'.ne'
  obtain ⟨a, ha, hpa, hia⟩ := h x (t • starInternal x)
  refine ⟨a, ha, ?_, ?_, hpa, ?_⟩
  · have h' := norm_sub_norm_le (2 * proj a) x
    rw [norm_sub_rev, norm_mul, Complex.norm_two] at h'
    linarith
  · have h' := norm_sub_norm_le (2 * internal a) (t • starInternal x)
    rw [norm_sub_rev, norm_mul, Complex.norm_two, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      he] at h'
    linarith
  · have he' : starInternal (x - 2 * proj a) = starInternal x - 2 * internal a := by
      obtain ⟨b, ⟨-, rfl⟩, -⟩ := orbit_zero_lift hx
      rw [two_mul, ← map_add, ← map_sub, starInternal_proj, starInternal_proj, internal_sub,
        internal_add, two_mul]
    rw [he']
    refine (norm_sub_le_norm_sub_add_norm_sub _ (t • starInternal x) _).trans ?_
    rw [show starInternal x - t • starInternal x = (1 - t) • starInternal x by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht')]
    linarith

/-- On the whole patch, an internal budget n costs at most C(n+1) signed turns.
All five affine classes use the same constant. -/
theorem mem_depthImage_of_internal_le (hρ : 0 < ρ) (hr : ρ < r - R) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∀ x ∈ orbit 5 5 r r 0, ‖x‖ ≤ ρ →
      ‖starInternal x‖ ≤ n → x ∈ depthImage r (C * (n + 1)) := by
  obtain ⟨B, hB, h⟩ := depth_rounding_pair hρ
  obtain ⟨C, hC, ht, hw⟩ := ((eventually_gt_atTop 0).and
    ((terminal_budget r ρ (B + 1)).and (translation_budget hr (B + 1)))).exists
  refine ⟨C, hC, ?_⟩
  intro n
  induction n with
  | zero =>
    intro x hx hp hi
    rw [zero_add, mul_one]
    exact ht x hx hp (hi.trans (by rw [Nat.cast_zero]; positivity))
  | succ n ih =>
    intro x hx hp hi
    by_cases hb : ‖starInternal x‖ ≤ B + 1
    · obtain ⟨w, hl, he⟩ := ht x hx hp hb
      exact ⟨w, hl.trans (Nat.le_mul_of_pos_right _ (by omega)), he⟩
    obtain ⟨a, ha, hap, hai, hp', hi'⟩ := reduce_internal hB h hx hp (lt_of_not_ge hb)
    obtain ⟨w, hl, he⟩ := hw a ⟨ha, hap, hai⟩
    have hy : x - 2 * proj a ∈ orbit 5 5 r r 0 := by
      obtain ⟨i, u, hu, hu'⟩ := exists_affine_of_mem_orbit_zero hx
      obtain ⟨v, hv, hv'⟩ := proj_eq_pointE_mul ha
      exact (mem_orbit_zero_iff_cyclotomic (hp'.trans_lt hr)).mpr
        ⟨i, u - v, sub_mem hu hv, by rw [hu', hv']; ring⟩
    rw [Nat.cast_succ] at hi
    obtain ⟨v, hv, hv'⟩ := ih _ hy hp' (by linarith)
    refine ⟨v ++ w, ?_, ?_⟩
    · rw [List.length_append, Nat.mul_succ]
      exact Nat.add_le_add hv hl
    · rw [applyWord_append, hv', he _ hp' (by rwa [sub_add_cancel]), sub_add_cancel]

/-- A single smaller radius suffices for all the short representatives, with every turn
active. Their unrestricted motions therefore give the same endpoints at all larger radii. -/
theorem strict_depthImage_words (hρ : 0 < ρ) (hr : ρ < r - R) :
    ∃ s < r, ∃ C : ℕ, ∀ n : ℕ, ∀ x ∈ orbit 5 5 r r 0, ‖x‖ ≤ ρ →
      ‖starInternal x‖ ≤ n → ∃ w : List Letter, w.length ≤ C * (n + 1) ∧
        WordValid 5 s w 0 0 ∧ globalWord 5 w 0 = x := by
  obtain ⟨s, hs, hsr⟩ := exists_between (show R + ρ < r by linarith)
  have hρs : ρ < s - R := by linarith
  obtain ⟨C, -, h⟩ := mem_depthImage_of_internal_le hρ hρs
  refine ⟨s, hsr, C, fun n x hx hp hi ↦ ?_⟩
  have hx' := (mem_orbit_zero_iff_cyclotomic (hp.trans_lt hρs)).mpr
    (exists_affine_of_mem_orbit_zero hx)
  obtain ⟨w, hw, he⟩ := h n x hx' hp hi
  obtain ⟨v, hv, hv', hv''⟩ := exists_short_globalWord s w 0
  exact ⟨v, hv.trans hw, hv', hv''.trans he⟩

/-- A finite set of physical sites, counting an endpoint only once. -/
theorem finite_depthImage (r : ℝ) (n : ℕ) : (depthImage r n).Finite := by
  refine (finite_orbit_window r (longChord * n)).subset ?_
  intro x hx
  have ho := depthImage_subset_orbit r n hx
  obtain ⟨a, ⟨ha, rfl⟩, -⟩ := orbit_zero_lift ho
  exact ⟨ho, a, ha, rfl, by simpa using depthImage_internal_le hx⟩

/-- The translation class alone gives inverse-depth coverage on each smaller central patch. -/
theorem depthImage_coverage (hρ : 0 ≤ ρ) (hr : ρ < r - R) :
    ∃ D > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ x : ℂ, ‖x‖ ≤ ρ →
      ∃ a : Label, weight a = 0 ∧ 2 * proj a ∈ depthImage r n ∧
        dist x (2 * proj a) ≤ D / n := by
  obtain ⟨σ, hσ, hs⟩ := exists_between hr
  obtain ⟨C, hC, hc⟩ := mem_depthImage_of_internal_le (hρ.trans_lt hσ) hs
  obtain ⟨D, hD, hd⟩ := depth_rounding
  let A : ℝ := 4 * C
  have hA : 0 < A := by unfold A; positivity
  refine ⟨D * A, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D * A / (σ - ρ)))]
    with n hn hn' x hx
  have hn₀ : 0 < (n : ℝ) := hA.trans_le hn
  let t : ℝ := n / A
  have ht : 1 ≤ t := (one_le_div hA).mpr hn
  obtain ⟨a, ha, hp, hi⟩ := hd t ht x
  have he : D / t = D * A / n := by unfold t; rw [div_div_eq_mul_div]
  rw [he] at hp
  have hp' : ‖2 * proj a‖ ≤ σ := by
    have hb : D * A / n ≤ σ - ρ := by
      rw [div_le_iff₀ hn₀, mul_comm (σ - ρ)]
      exact (div_le_iff₀ (sub_pos.mpr hσ)).mp hn'
    have hh := norm_sub_norm_le (2 * proj a) x
    rw [norm_sub_rev] at hh
    linarith
  have ho : 2 * proj a ∈ orbit 5 5 r r 0 := by
    obtain ⟨v, hv, hv'⟩ := proj_eq_pointE_mul ha
    apply (mem_orbit_zero_iff_cyclotomic (hp'.trans_lt hs)).mpr
    exact ⟨0, v, hv, by simp [hv', mul_assoc]⟩
  have hi' : ‖starInternal (2 * proj a)‖ ≤ (⌈2 * t⌉₊ : ℝ) := by
    rw [two_mul, ← map_add, starInternal_proj, internal_add, ← two_mul]
    exact hi.trans (Nat.le_ceil _)
  obtain ⟨w, hw, hw'⟩ := hc _ _ ho hp' hi'
  have hl : C * (⌈2 * t⌉₊ + 1) ≤ n := by
    have hb : (⌈2 * t⌉₊ : ℝ) + 1 ≤ 4 * t := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * t by linarith)]
    have he' : (C : ℝ) * (4 * t) = n := by
      rw [← mul_assoc, mul_comm _ (4 : ℝ)]
      exact mul_div_cancel₀ _ hA.ne'
    exact_mod_cast (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C)).trans_eq he'
  exact ⟨a, ha, ⟨w, hw.trans hl, hw'⟩, by rwa [dist_eq_norm]⟩

end TDCSG.Five

end

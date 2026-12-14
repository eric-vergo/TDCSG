/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenPairZero
import all TDCSG.Walls.StarCode
import TDCSG.Walls.StarCodeLens

/-!
# Bounded translations of Penrose inflations

A common correction works on nearby four-window models, including their
one-sided limits. The doubled embedding also gives a finite-depth error margin.
-/

@[expose] public section

open Set Filter
open scoped goldenRatio Topology Pointwise

namespace TDCSG.Five.GoldenPair

open Label

local notation "F" => (φ : ℂ) ^ 4
local notation "T" => (1 - (φ : ℂ)) ^ 4

private def factor : Label := basis 0 + goldenStep (basis 0)
private def fourth : Label := convolution (convolution factor factor) (convolution factor factor)

private theorem fourth_data :
    proj fourth = F ∧ internal fourth = T ∧ weight fourth = 81 := by
  unfold fourth factor
  simp only [proj_convolution, internal_convolution, weight_convolution, map_add,
    proj_goldenStep, internal_add, internal_goldenStep, weight_goldenStep, internal_basis,
    weight_basis, proj_basis, dir_zero]
  constructor
  · ring
  constructor <;> ring

private theorem estimates : ‖F‖ ≤ 7 ∧ ‖T‖ ≤ 3 / 20 ∧ 8 / 5 < φ ∧ φ ≤ 13 / 8 := by
  have hu : φ ≤ 13 / 8 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hl : 8 / 5 < φ := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have ht : φ - 1 ≤ 62 / 100 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos,
    norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_neg (by linarith : 1 - φ < 0)]
  exact ⟨(pow_le_pow_left₀ Real.goldenRatio_pos.le hu 4).trans (by norm_num),
    (pow_le_pow_left₀ (by linarith : 0 ≤ -(1 - φ)) (by linarith : -(1 - φ) ≤ 62 / 100)
      4).trans (by norm_num), hl, hu⟩

private def Layer (a : Label) : Prop :=
  weight a = 1 ∨ weight a = 2 ∨ weight a = -2 ∨ weight a = -1

private theorem outer {u x : ℂ} (hx : x ∈ penroseWindow u) :
    ∃ a : Label, proj a = x ∧ Layer a ∧ ‖internal a + u‖ ≤ 13 / 8 := by
  have h {c z : ℂ} (hc : ‖c‖ ≤ 13 / 8) (hz : z ∈ c • convexHull ℝ (range dir)) :
      ‖z‖ ≤ 13 / 8 := by
    obtain ⟨w, hw, rfl⟩ := mem_smul_set.mp hz
    rw [← cubeSlice_one] at hw
    rw [smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_cubeSlice_one hw)).trans hc
  obtain ⟨a, rfl, ha⟩ := hx
  have hu : ‖(φ : ℂ)‖ ≤ 13 / 8 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
    exact estimates.2.2.2
  refine ⟨a, rfl, ?_⟩
  rcases ha with ⟨hw, ha⟩ | ⟨hw, ha⟩ | ⟨hw, ha⟩ | ⟨hw, ha⟩
  · rw [← cubeSlice_one] at ha
    exact ⟨.inl hw, (norm_le_one_of_cubeSlice_one ha).trans (by norm_num)⟩
  · exact ⟨.inr (.inl hw), h (by rwa [norm_neg]) ha⟩
  · exact ⟨.inr (.inr (.inl hw)), h hu ha⟩
  · exact ⟨.inr (.inr (.inr hw)), h (by norm_num) ha⟩

private theorem inner {u : ℂ} {a : Label} (ha : Layer a) (hb : ‖internal a + u‖ ≤ 3 / 4) :
    proj a ∈ penroseWindow u := by
  have h (c : ℂ) (hc : 1 ≤ ‖c‖) : internal a + u ∈ c • convexHull ℝ (range dir) := by
    have hp : 0 < ‖c‖ := by linarith
    refine mem_smul_set.mpr ⟨_, mem_pentagon_iff.mpr ?_,
      mul_div_cancel₀ _ (norm_pos_iff.mp hp)⟩
    intro j
    apply (abs_le.mp _).1
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_dir, mul_one, norm_div, div_le_iff₀ hp]
    nlinarith [estimates.2.2.1]
  have hφ : 1 ≤ ‖(φ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
    exact Real.one_lt_goldenRatio.le
  refine ⟨a, rfl, ?_⟩
  rcases ha with hw | hw | hw | hw
  · exact .inl ⟨hw, by simpa using h 1 (by simp)⟩
  · exact .inr (.inl ⟨hw, h _ (by rwa [norm_neg])⟩)
  · exact .inr (.inr (.inl ⟨hw, h _ hφ⟩))
  · exact .inr (.inr (.inr ⟨hw, h _ (by simp)⟩))

private theorem correction (w t : ℂ) : ∃ a : Label, weight a = 0 ∧ ‖proj a - t‖ ≤ 9 ∧
    ‖internal a - w‖ ≤ 49 / 100 := by
  let v := convolution fourth (goldenRoot 0 1)
  have hv : weight v = 0 := by rw [show v = convolution _ _ from rfl,
    weight_convolution, weight_goldenRoot, mul_zero]
  have hp : ‖proj v‖ ≤ 14 := by
    unfold v
    rw [proj_convolution, fourth_data.1, norm_mul, norm_proj_goldenRoot, pow_zero, mul_one]
    exact (mul_le_mul estimates.1 (by nlinarith [shortChord_sq, Real.goldenRatio_pos] :
      shortChord ≤ 2) shortChord_pos.le (by norm_num)).trans (by norm_num)
  have hn : proj v ≠ 0 := by
    unfold v
    rw [proj_convolution, fourth_data.1]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.goldenRatio_pos.ne'))
      (norm_pos_iff.mp (by rw [norm_proj_goldenRoot, pow_zero, mul_one]; exact shortChord_pos))
  have hi : ‖internal v‖ ≤ 3 / 10 := by
    unfold v
    rw [internal_convolution, fourth_data.2.1, norm_mul, norm_internal_goldenRoot,
      pow_zero, mul_one]
    exact (mul_le_mul estimates.2.1 (by nlinarith [longChord_sq, Real.goldenRatio_lt_two] :
      longChord ≤ 2) longChord_pos.le (by norm_num)).trans (by norm_num)
  let u := ((3 : ℕ) : ℂ)⁻¹
  obtain ⟨_, ⟨a, ha, rfl⟩, hu⟩ := (dense_internal_weight 0).exists_dist_lt
    (w + internal v * u) (by norm_num : (0 : ℝ) < 1 / 400)
  obtain ⟨_, hx, hx'⟩ := (genericShift_inv_natCast (N := 3) le_rfl).cover ((t - proj a) / proj v)
  obtain ⟨b, rfl, -, hb⟩ := outer hx
  refine ⟨a + convolution v b, by rw [map_add, weight_convolution, ha, hv]; ring, ?_, ?_⟩
  · rw [map_add, proj_convolution, norm_sub_rev, show t - (proj a + proj v * proj b) =
        proj v * ((t - proj a) / proj v - proj b) by rw [mul_sub, mul_div_cancel₀ _ hn]; ring,
      norm_mul]
    exact (mul_le_mul hp (hx'.trans (by linarith [estimates.2.2.2] : φ - 1 ≤ 5 / 8))
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [dist_eq_norm, norm_sub_rev] at hu
    rw [internal_add, internal_convolution, show internal a + internal v * internal b - w =
      internal a - (w + internal v * u) + internal v * (internal b + u) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    change ‖internal b + u‖ ≤ 13 / 8 at hb
    linarith [mul_le_mul hi hb (norm_nonneg _) (by norm_num)]

private theorem nearby (u t : ℂ) : ∃ a : ℂ, ‖a - t‖ ≤ 9 ∧
    ∀ v : ℂ, ‖v - u‖ ≤ 1 / 100 → ∀ x ∈ penroseWindow v, a + F * x ∈ penroseWindow v := by
  obtain ⟨a, ha, hp, hi⟩ := correction ((T - 1) * u) t
  refine ⟨proj a, hp, fun v hv x hx ↦ ?_⟩
  obtain ⟨b, rfl, hb, hj⟩ := outer hx
  let m := 16 * weight b
  let l : Label := fun _ ↦ m
  have hl : proj l = 0 := (proj_zero_iff_const _).mpr ⟨m, fun _ ↦ rfl⟩
  let c := a + convolution fourth b - l
  have he : proj c = proj a + F * proj b := by
    unfold c
    rw [map_sub, map_add, proj_convolution, fourth_data.1, hl, sub_zero]
  rw [← he]
  apply inner
  · have hw : weight c = weight b := by
      unfold c
      rw [map_sub, map_add, weight_convolution, fourth_data.2.2, ha]
      simp [l, m, weight_apply (fun _ ↦ m : Label)]
      ring
    unfold Layer
    rwa [hw]
  · unfold c
    rw [internal_sub, internal_add, internal_convolution,
      (internal_eq_zero_iff_proj_eq_zero _).mpr hl,
      sub_zero, fourth_data.2.1, show internal a + T * internal b + v =
        internal a - (T - 1) * u + T * (internal b + v) - (T - 1) * (v - u) by ring]
    have ht : ‖T - 1‖ ≤ 23 / 20 :=
      (norm_sub_le ..).trans (by rw [norm_one]; linarith [estimates.2.1])
    have hr : ‖T * (internal b + v)‖ ≤ 3 / 20 * (13 / 8) := by
      rw [norm_mul]
      exact mul_le_mul estimates.2.1 hj (norm_nonneg _) (by norm_num)
    have hs : ‖(T - 1) * (v - u)‖ ≤ 23 / 20 * (1 / 100) := by
      rw [norm_mul]
      exact mul_le_mul ht hv (norm_nonneg _) (by norm_num)
    exact (norm_sub_le_of_le (norm_add_le_of_le hi hr) hs).trans (by norm_num)

/-- Every prescribed translation is within nine units of a valid inflation translation. -/
theorem inflate_window (u t : ℂ) :
    ∃ a : ℂ, ‖a - t‖ ≤ 9 ∧ ∀ x ∈ penroseWindow u, a + F * x ∈ penroseWindow u := by
  obtain ⟨a, hp, h⟩ := nearby u t
  exact ⟨a, hp, h u (by simp)⟩

/-- The same bounded translation statement holds with the actual one-sided tie rule. -/
theorem inflate_side (k : ℕ) (t : ℂ) :
    ∃ a : ℂ, ‖a - t‖ ≤ 9 ∧ ∀ x ∈ penroseSide k, a + F * x ∈ penroseSide k := by
  obtain ⟨a, hp, h⟩ := nearby 0 t
  refine ⟨a, hp, fun x hx ↦ ?_⟩
  have ht : Tendsto (fun ε : ℝ ↦ (-1 : ℂ) ^ k * ε - 0) (𝓝[>] 0) (𝓝 0) := by
    simp only [sub_zero]
    have he := Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)
    simpa using he.tendsto.const_mul ((-1 : ℂ) ^ k)
  filter_upwards [hx, ht.norm.eventually_lt_const (by norm_num : ‖(0 : ℂ)‖ < 1 / 100)]
    with ε he hu
  exact h _ hu.le _ he

variable {r : ℝ} {N j : ℕ} {x y : ℂ}

private theorem endpoint (hx : x ∈ depthImage r N) :
    ∃ a : Label, proj a = x ∧ ‖internal a‖ ≤ 2 * N := by
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := orbit_zero_lift (depthImage_subset_orbit r N hx)
  have h := depthImage_internal_le hx
  rw [starInternal_proj] at h
  exact ⟨a, rfl, h.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [longChord_sq, Real.goldenRatio_lt_two]) (by positivity))⟩

/-- The separation from the forbidden displacement is quantitative at finite depth. -/
theorem forbidden_margin (hb : diagonal j ∈ depthImage r N)
    (hx : x ∈ depthImage r N) (hy : y ∈ depthImage r N) :
    1 ≤ ‖y - x - F * diagonal j‖ * (5 * N) := by
  obtain ⟨a, rfl, ha⟩ := endpoint hx
  obtain ⟨b, rfl, hb'⟩ := endpoint hy
  obtain ⟨c, hc, hi⟩ := endpoint hb
  let l := b - a - convolution fourth c
  have he : proj l = proj b - proj a - F * diagonal j := by
    unfold l
    rw [map_sub, map_sub, proj_convolution, fourth_data.1, hc]
  have hn : proj l ≠ 0 := by
    rw [he]
    exact sub_ne_zero.mpr (forbidden (depthImage_subset_orbit r N hx)
      (depthImage_subset_orbit r N hy) j).2
  rw [← he]
  apply (norm_product hn).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold l
  rw [internal_sub, internal_sub, internal_convolution, fourth_data.2.1]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  linarith [norm_sub_le_of_le hb' ha, mul_le_mul estimates.2.1 hi (norm_nonneg _)
    (by norm_num), Nat.cast_nonneg (α := ℝ) N]

private theorem enlarged {S : Set ℂ} (hs : CommonWindow S)
    (hi : ∀ t : ℂ, ∃ a : ℂ, ‖a - t‖ ≤ 9 ∧ ∀ x ∈ S, a + F * x ∈ S)
    (t d : ℂ) {p q : ℂ} (hp : p ∈ (fun x ↦ t + d * x) '' S)
    (hq : q ∈ (fun x ↦ t + d * x) '' S) :
    ∃ u ∈ (fun x ↦ t + d * x) '' S, ∃ v ∈ (fun x ↦ t + d * x) '' S,
      v - u = F * (q - p) ∧ ‖u - p‖ ≤ 36 * ‖q - p‖ ∧ ‖v - p‖ ≤ 43 * ‖q - p‖ := by
  by_cases he : q = p
  · subst q
    exact ⟨p, hp, p, hp, by simp⟩
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  obtain ⟨_, hh⟩ := hs.differences hx
  obtain ⟨b, hb, hb', -⟩ := hh y hy
  have hn : proj b ≠ 0 := by
    rw [hb, sub_ne_zero]
    exact fun h ↦ he (by rw [h])
  have hl : ‖d‖ ≤ 4 * ‖t + d * y - (t + d * x)‖ := by
    have h := (norm_product hn).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← hb, norm_mul]
    linarith [mul_le_mul_of_nonneg_left h (norm_nonneg d)]
  obtain ⟨a, ha, hh⟩ := hi ((1 - F) * x)
  refine ⟨_, ⟨_, hh x hx, rfl⟩, _, ⟨_, hh y hy, rfl⟩, ?_⟩
  dsimp only
  have hu : ‖t + d * (a + F * x) - (t + d * x)‖ ≤ 36 * ‖t + d * y - (t + d * x)‖ := by
    rw [show t + d * (a + F * x) - (t + d * x) = d * (a - (1 - F) * x) by ring, norm_mul]
    linarith [mul_le_mul_of_nonneg_left ha (norm_nonneg d)]
  refine ⟨by ring, hu, ?_⟩
  rw [show t + d * (a + F * y) - (t + d * x) = t + d * (a + F * x) - (t + d * x) +
    F * (t + d * y - (t + d * x)) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_right estimates.1 (norm_nonneg (t + d * y - (t + d * x)))]

/-- A single observed diagonal and a reverse search in a ball of radius 45 times
its length exclude even noisy matches. No lower bound on the proposed scale is needed. -/
theorem pair_test (hb : diagonal j ∈ depthImage r N) {S : Set ℂ} (hs : CommonWindow S)
    (hi : ∀ t : ℂ, ∃ a : ℂ, ‖a - t‖ ≤ 9 ∧ ∀ x ∈ S, a + F * x ∈ S)
    (t d : ℂ) {η : ℝ} (hη : η * N ≤ 1 / 100) :
    ¬ Matches (depthImage r N) ((fun x ↦ t + d * x) '' S) (45 * ‖diagonal j‖) η := by
  intro hm
  have h₀ : 0 ∈ depthImage r N := ⟨[], Nat.zero_le _, rfl⟩
  obtain ⟨p, hp, hp'⟩ := hm.1 0 h₀ (by rw [norm_zero]; positivity)
  rw [sub_zero] at hp'
  obtain ⟨q, hq, hq'⟩ := hm.1 _ hb (by linarith [norm_nonneg (diagonal j)])
  obtain ⟨u, hu, v, hv, he, hu', hv'⟩ := enlarged hs hi t d hp hq
  have hbound := norm_sub_le_of_le hq' hp'
  rw [sub_right_comm, ← two_mul] at hbound
  have hlen := (norm_le_norm_sub_add (q - p) (diagonal j)).trans (add_le_add_left hbound _)
  have hsep : 87 * η ≤ 2 * ‖diagonal j‖ := by
    obtain ⟨a, ha, ha'⟩ := endpoint hb
    have hn : proj a ≠ 0 := by
      rw [ha]
      intro hz
      have h := (forbidden (depthImage_subset_orbit r N h₀)
        (depthImage_subset_orbit r N h₀) j).2
      rw [hz, mul_zero, sub_zero] at h
      exact h rfl
    have hh := (norm_product hn).trans (mul_le_mul_of_nonneg_left ha' (norm_nonneg _))
    rw [ha] at hh
    have hN : (0 : ℝ) < N := by
      by_contra! hn'
      have : (N : ℝ) = 0 := le_antisymm hn' (by positivity)
      rw [this] at hh
      norm_num at hh
    apply le_of_mul_le_mul_right _ hN
    linarith
  obtain ⟨x, hx, hx'⟩ := hm.2 u hu (by
    linarith [norm_le_norm_sub_add u p, norm_nonneg (diagonal j), norm_nonneg p])
  obtain ⟨y, hy, hy'⟩ := hm.2 v hv (by linarith [norm_le_norm_sub_add v p])
  have hh := norm_sub_le_of_le hy' hx'
  rw [sub_sub_sub_comm, he, norm_sub_rev, ← two_mul] at hh
  have hres : ‖y - x - F * diagonal j‖ ≤ 16 * η := by
    rw [show y - x - F * diagonal j = y - x - F * (q - p) +
      F * (q - p - diagonal j) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul estimates.1 hbound (norm_nonneg _) (by norm_num)]
  linarith [forbidden_margin hb hx hy,
    mul_le_mul_of_nonneg_right hres (Nat.cast_nonneg (α := ℝ) N)]

end TDCSG.Five.GoldenPair

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarException
import TDCSG.Walls.StarMeterGap
import TDCSG.Walls.Observer
import TDCSG.CriticalRadius.SturmianPlacement
import TDCSG.Smoothing.Circle

/-!
# Two contact centres in the fivefold module

The pulled centres all lie in the two layers of weights zero and one.
The half-chord of two contacts is bounded in both projections, independently
of the lengths of the words used in the finite threshold test.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Walls.FiniteCut

namespace TDCSG.Walls.StarModel

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r s : ℝ} {p z : ℂ} {a : Label} {A : Set Label}

/-- The radius measured after exchanging the two planes. Only the squared
radius has to belong to the field. -/
def ConjugateRadius (r s : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ a : Label, ‖proj a‖ = n * r ∧ ‖internal a‖ = n * s

private theorem internal_norm_eq {a b : Label} (h : ‖proj a‖ = ‖proj b‖) :
    ‖internal a‖ = ‖internal b‖ := by
  obtain ⟨c, -, hc, hc'⟩ := StarMeter.exchange a
  obtain ⟨d, -, hd, hd'⟩ := StarMeter.exchange b
  rw [← hc, ← hd]
  by_contra hn
  have he := StarMeter.one_gap c d hn
  norm_num [hc', hd', h] at he

theorem conjugateRadius_of_label {n : ℕ} (hn : 0 < n) (h : ‖proj a‖ = n * r) :
    ConjugateRadius r (‖internal a‖ / n) := by
  exact ⟨n, hn, a, h, by rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]⟩

theorem ConjugateRadius.norm (hs : ConjugateRadius r s) (m : ℕ) (_ : 0 < m) (b : Label)
    (hb : ‖proj b‖ = m * r) : ‖internal b‖ = m * s := by
  obtain ⟨n, hn, a, h, hi⟩ := hs
  have he : ‖proj (n • b)‖ = ‖proj (m • a)‖ := by
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, norm_mul, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, h, hb, mul_left_comm]
  have hj := internal_norm_eq he
  rw [internal_nsmul, internal_nsmul, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, hi, mul_left_comm (m : ℝ)] at hj
  exact mul_left_cancel₀ (by positivity : (n : ℝ) ≠ 0) hj

theorem conjugateRadius_natCast (n : ℕ) : ConjugateRadius n n := by
  have h : ‖proj (n • basis 0)‖ = (↑(1 : ℕ) : ℝ) * n := by
    rw [map_nsmul, nsmul_eq_mul, proj_basis, dir_zero, mul_one, Complex.norm_natCast]
    simp
  simpa only [internal_nsmul, internal_basis, dir_zero, one_pow, mul_one, Nat.cast_one,
    div_one, Complex.norm_natCast] using
    conjugateRadius_of_label (Nat.zero_lt_succ 0) h

private theorem clear_denominator (hz : z ∈ cyclotomicField 5) :
    ∃ (n : ℕ), 0 < n ∧ ∃ b : Label, proj b = n * z := by
  have hm : 2 * z - 1 ∈ cyclotomicField 5 := sub_mem (mul_mem (ofNat_mem _ _) hz) (one_mem _)
  obtain ⟨n, hn, -, b, -, he⟩ := (Exterior.mem_cyclotomicField_iff_denominator _).mp hm
  exact ⟨n, hn, b, by rw [← he]; ring⟩

/-- The projections of every half-chord satisfy the two simultaneous bounds. -/
theorem ConjugateRadius.chord (hs : ConjugateRadius r s) (hz : z ∈ cyclotomicField 5)
    (h₀ : ‖z‖ = r) (h₁ : ‖z - 2 * proj a‖ = r) :
    ‖proj a‖ ≤ r ∧ ‖internal a‖ ≤ s := by
  have hp := norm_sub_le z (z - 2 * proj a)
  rw [sub_sub_cancel, norm_mul, Complex.norm_two, h₀, h₁] at hp
  refine ⟨by linarith, ?_⟩
  obtain ⟨n, hn, b, hb⟩ := clear_denominator hz
  have h := hs.norm n hn b (by rw [hb, norm_mul, Complex.norm_natCast, h₀])
  have h' := hs.norm n hn (b - n • (a + a)) (by
    rw [map_sub, hb, map_nsmul, map_add, nsmul_eq_mul, ← mul_sub, ← two_mul,
      norm_mul, Complex.norm_natCast, h₁])
  have hi := norm_sub_le (internal b) (internal (b - n • (a + a)))
  rw [h, h', internal_sub, sub_sub_cancel, internal_nsmul, internal_add, ← two_mul,
    norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_two] at hi
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  linarith

/-- Every centre pulled back through a prefix is a global image of a disk centre. -/
private theorem centre_word {w : List Letter} (hz : z ∈ Sturmian.prefixTests 5 w) :
    ∃ (u : List Letter) (l : Letter), z = globalWord 5 u l.center := by
  induction w generalizing z with
  | nil => exact (notMem_empty _ hz).elim
  | cons l w ih =>
    rw [Sturmian.prefixTests] at hz
    rcases hz with rfl | ⟨y, hy, rfl⟩
    · exact ⟨[], l, rfl⟩
    obtain ⟨u, e, rfl⟩ := ih hy
    exact ⟨u ++ [Family.inverseLetter l], e, by rw [Family.globalWord_append]; rfl⟩

private theorem prefix_layer {w : List Letter} (hz : z ∈ Sturmian.prefixTests 5 w) :
    ∃ b : Label, (weight b = 0 ∨ weight b = 1) ∧ z = -1 + 2 * proj b := by
  obtain ⟨u, l, rfl⟩ := centre_word hz
  obtain ⟨i, b, hb, he⟩ := globalWord_endpoint u
  have hc : l.center = -1 ∨ l.center = 1 := by cases l <;> first | left; rfl | right; rfl
  rcases hc with hc | hc
  · exact ⟨b, Or.inl hb, by simp [he, endpoint, hc]⟩
  · exact ⟨basis i + b, Or.inr (by simp [hb]), by rw [he, endpoint, hc, map_add, proj_basis]; ring⟩

private theorem prefix_menu (hr : R < r) :
    ∃ C : Set ℂ, C.Finite ∧
      (∀ z ∈ C, ∃ b : Label, (weight b = 0 ∨ weight b = 1) ∧ z = -1 + 2 * proj b) ∧
      ∀ {A : Set Label}, A.Finite → IsLeast (placementRadii A) r →
      ∀ p : ℂ, (∀ a ∈ A, T (p + 2 * proj a) ≤ r) →
        ∃ z ∈ (⋃ a ∈ A, (fun c ↦ c - 2 * proj a) '' C) ∩ sphere p r,
        ∃ y ∈ (⋃ a ∈ A, (fun c ↦ c - 2 * proj a) '' C) ∩ sphere p r, z ≠ y := by
  obtain ⟨t, ht, htr⟩ := exists_between hr
  obtain ⟨F, hf, -, hw, test⟩ := exists_finite_word_test_five ht
  let C := ⋃ W ∈ F, ⋃ w ∈ W, Sturmian.prefixTests 5 w
  have hc : C.Finite := hf.biUnion fun W hW ↦
    (hw W hW).1.biUnion fun w _ ↦ Sturmian.finite_prefixTests 5 w
  refine ⟨C, hc, ?_, ?_⟩
  · intro z hz
    obtain ⟨W, -, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨w, -, hz⟩ := mem_iUnion₂.mp hz
    exact prefix_layer hz
  intro A ha hmin p hp
  let B := ⋃ a ∈ A, (fun c ↦ c - 2 * proj a) '' C
  let D := B ∩ closedBall p r
  have hd : D.Finite := (ha.biUnion fun a _ ↦ hc.image _).inter_of_left _
  have ht₀ := (zero_lt_one.trans_le (one_le_criticalRadius five_radii)).trans ht
  have hr₀ := ht₀.trans htr
  have he (z y : ℂ) (a : Label) : dist (z - 2 * proj a) y = dist z (y + 2 * proj a) := by
    rw [dist_eq_norm, dist_eq_norm, sub_right_comm, sub_add_eq_sub_sub]
  have hm : IsLeast {s : ℝ | ∃ q : ℂ, D ⊆ closedBall q s} r := by
    refine ⟨⟨p, inter_subset_right⟩, ?_⟩
    rintro s ⟨q, hq⟩
    suffices r ≤ max t s from (le_max_iff.mp this).resolve_left htr.not_ge
    refine hmin.2 ⟨q, fun a hA ↦ ?_⟩
    obtain ⟨W, hW, hcost⟩ := (test r htr.le _).mp (hp a hA)
    refine (test _ (le_max_left ..) _).mpr ⟨W, hW, fun w hw ↦ ?_⟩
    rw [Sturmian.wordCost_le_iff_prefixTests (ht₀.le.trans (le_max_left ..))]
    intro z hz
    have hzC : z ∈ C := mem_iUnion₂.mpr ⟨W, hW, mem_iUnion₂.mpr ⟨w, hw, hz⟩⟩
    have hzD : z - 2 * proj a ∈ D := by
      refine ⟨mem_iUnion₂.mpr ⟨a, hA, mem_image_of_mem _ hzC⟩, ?_⟩
      rw [mem_closedBall, he]
      exact mem_closedBall.mp ((Sturmian.wordCost_le_iff_prefixTests hr₀.le w _).mp
        (hcost w hw) hz)
    rw [mem_closedBall, ← he]
    exact (mem_closedBall.mp (hq hzD)).trans (le_max_right ..)
  have htwo : ∃ z ∈ D ∩ sphere p r, ∃ y ∈ D ∩ sphere p r, z ≠ y := by
    rcases exists_antipodal_pair_or_three_contacts_of_isLeast_enclosing_radius
        hd.isCompact hr₀ inter_subset_right hm with
      ⟨z, hz, y, hy, hant⟩ | ⟨z, hz, y, hy, _, _, hne, -⟩
    · refine ⟨z, hz, y, hy, ?_⟩
      rintro rfl
      have heq : z = p := by linear_combination hant / 2
      have h := mem_sphere.mp hz.2
      rw [heq, dist_self] at h
      exact hr₀.ne h
    · exact ⟨z, hz, y, hy, hne⟩
  obtain ⟨z, hz, y, hy, hne⟩ := htwo
  exact ⟨z, ⟨hz.1.1, hz.2⟩, y, ⟨hy.1.1, hy.2⟩, hne⟩

/-- Possible contact offsets in the two planes. The half-chord is oriented
from the lower to the higher weight when the two layers differ. -/
noncomputable def contactOffsets (r s : ℝ) : Set ℂ :=
  ⋃ a ∈ {a : Label | (weight a = 0 ∨ weight a = 1) ∧ proj a ≠ 0 ∧
    ‖proj a‖ ≤ r ∧ ‖internal a‖ ≤ s}, (sphere (0 : ℂ) r ∩ sphere (2 * proj a) r) ∩ cyclotomicField 5

theorem finite_contactOffsets (r s : ℝ) : (contactOffsets r s).Finite := by
  have hf := (finite_window 0 r s).union (finite_window 1 r s)
  unfold contactOffsets
  refine Set.Finite.biUnion (hf.subset ?_) fun a ha ↦
    (Smoothing.sphere_inter_sphere_finite (Ne.symm
      (mul_ne_zero (by norm_num) ha.2.1)) r r).inter_of_left _
  rintro a ⟨h | h, -, h'⟩
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩

/-- Each fixed pattern has only finitely many minimizing physical placements,
even before taking the quotient by translations. -/
theorem finite_minimizers (hr : R < r) (hf : A.Finite)
    (hm : IsLeast (placementRadii A) r) :
    {p : ℂ | ∀ a ∈ A, T (p + 2 * proj a) ≤ r}.Finite := by
  obtain ⟨C, hc, -, h⟩ := prefix_menu hr
  let B := ⋃ a ∈ A, (fun c ↦ c - 2 * proj a) '' C
  have hb : B.Finite := hf.biUnion fun _ _ ↦ hc.image _
  refine (hb.biUnion (t := fun z ↦ ⋃ y ∈ B \ {z}, sphere z r ∩ sphere y r)
    fun z _ ↦ (hb.sdiff).biUnion fun y hy ↦
      Smoothing.sphere_inter_sphere_finite (Ne.symm hy.2) r r).subset ?_
  intro p hp
  obtain ⟨z, hz, y, hy, hne⟩ := h hf hm p hp
  exact mem_iUnion₂.mpr ⟨z, hz.1, mem_iUnion₂.mpr ⟨y, ⟨hy.1, hne.symm⟩,
    mem_sphere.mpr ((dist_comm ..).trans (mem_sphere.mp hz.2)),
    mem_sphere.mpr ((dist_comm ..).trans (mem_sphere.mp hy.2))⟩⟩

/-- Every minimizing base, modulo the weight-zero translation module, lies
in one of the two translates of the explicit set of contact offsets. -/
theorem minimizing_offset (hr : R < r) (hs : ConjugateRadius r s)
    (hf : A.Finite) (hw : ∀ a ∈ A, weight a = 0)
    (hm : IsLeast (placementRadii A) r) (hp : ∀ a ∈ A, T (p + 2 * proj a) ≤ r) :
    ∃ (z : ℂ), z ∈ contactOffsets r s ∧
      ∃ b : Label, weight b = 0 ∧ (p + 2 * proj b = z - 1 ∨ p + 2 * proj b = z + 1) := by
  obtain ⟨C, -, hC, h⟩ := prefix_menu hr
  have hk := (placement_field hr hf hm hp).2.1
  let B := ⋃ a ∈ A, (fun c ↦ c - 2 * proj a) '' C
  have layer {z : ℂ} (hz : z ∈ B) :
      ∃ b : Label, (weight b = 0 ∨ weight b = 1) ∧ z = -1 + 2 * proj b := by
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_iUnion₂.mp hz
    obtain ⟨b, hb, rfl⟩ := hC c hc
    exact ⟨b - a, by rwa [map_sub, hw a ha, sub_zero], by rw [map_sub]; ring⟩
  obtain ⟨c, hc, d, hd, hne⟩ := h hf hm p hp
  obtain ⟨b, hb, rfl⟩ := layer hc.1
  obtain ⟨a, ha, rfl⟩ := layer hd.1
  have order : ∃ b a : Label, (weight b = 0 ∨ weight b = 1) ∧
      (weight (a - b) = 0 ∨ weight (a - b) = 1) ∧
      -1 + 2 * proj b ∈ sphere p r ∧ -1 + 2 * proj a ∈ sphere p r ∧
      -1 + 2 * proj b ≠ -1 + 2 * proj a := by
    rcases le_total (weight b) (weight a) with h | h
    · exact ⟨b, a, hb, by rw [map_sub]; omega, hc.2, hd.2, hne⟩
    · exact ⟨a, b, ha, by rw [map_sub]; omega, hd.2, hc.2, hne.symm⟩
  obtain ⟨b, a, hb, hab, hc, hd, hne⟩ := order
  let z := p - (-1 + 2 * proj b)
  have hz : z ∈ cyclotomicField 5 :=
    sub_mem hk (add_mem (neg_mem (one_mem _)) (mul_mem (ofNat_mem _ _)
      (Exterior.proj_mem_cyclotomicField b)))
  have h₀ : ‖z‖ = r := (dist_eq_norm ..).symm.trans ((dist_comm ..).trans (mem_sphere.mp hc))
  have h₁ : ‖z - 2 * proj (a - b)‖ = r := by
    rw [show z - 2 * proj (a - b) = p - (-1 + 2 * proj a) by dsimp [z]; rw [map_sub]; ring,
      ← dist_eq_norm, dist_comm, mem_sphere.mp hd]
  have hne' : proj (a - b) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    exact fun he ↦ hne (by rw [he])
  refine ⟨z, mem_iUnion₂.mpr ⟨a - b, ⟨hab, hne', hs.chord hz h₀ h₁⟩,
    ⟨mem_sphere_zero_iff_norm.mpr h₀, mem_sphere.mpr ((dist_eq_norm ..).trans h₁)⟩, hz⟩, ?_⟩
  rcases hb with hb | hb
  · exact ⟨-b, by simp [hb], Or.inl (by dsimp [z]; rw [map_neg]; ring)⟩
  · exact ⟨basis 0 - b, by simp [hb],
      Or.inr (by dsimp [z]; rw [map_sub, proj_basis, dir_zero]; ring)⟩

/-- A minimizing placement supplies a field vector of norm `r`, hence a
well-defined radius in the second embedding. -/
theorem Exceptional.exists_conjugateRadius (h : Exceptional r) :
    ∃ s, ConjugateRadius r s := by
  obtain ⟨A, hf, -, -, hm⟩ := (exceptional_iff_minimum h.1).mp h
  obtain ⟨p, hp⟩ := hm.1
  obtain ⟨D, hd, hk, hsub, hleast⟩ := placement_enclosing h.1 hf hm hp
  obtain ⟨z, ⟨hz, he⟩, hpk⟩ := exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius
    hd.isCompact hsub hk hleast
  obtain ⟨n, hn, a, ha⟩ := clear_denominator (sub_mem (hk hz) hpk)
  exact ⟨_, conjugateRadius_of_label (a := a) hn
    (by rw [ha, norm_mul, Complex.norm_natCast, ← dist_eq_norm, mem_sphere.mp he])⟩

/-- Projection separation rules out all exceptional radii with too small
a conjugate. -/
theorem Exceptional.one_le_mul (h : Exceptional r) (hs : ConjugateRadius r s) :
    1 ≤ r * s := by
  obtain ⟨A, hf, -, hw, hm⟩ := (exceptional_iff_minimum h.1).mp h
  obtain ⟨p, hp⟩ := hm.1
  obtain ⟨z, hz, -⟩ := minimizing_offset h.1 hs hf hw hm hp
  obtain ⟨a, ⟨-, ha, h₁, h₂⟩, -⟩ := mem_iUnion₂.mp hz
  exact (GoldenPair.norm_product ha).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

end TDCSG.Walls.StarModel

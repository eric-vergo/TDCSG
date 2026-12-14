/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.DepthWindow
public import TDCSG.CriticalRadius.Five
import TDCSG.Walls.StarLowerAffine

/-!
# Finite-depth freezing above the fivefold critical radius

The squared disk tests on the critical orbit of zero have an inverse-square gap
above the critical squared radius. Below that gap the entire finite itinerary persists.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.Five

open Label

local notation "R" => criticalRadius 5

private def Cyc.starEmbedInput (v : Cyc) : Cyc :=
  ⟨v.c0 - v.c2, v.c3 - v.c2, v.c1 - v.c2, -v.c2⟩

private theorem normSq_conjugates (a : Label) :
    ∃ A B : ℤ, ‖Label.proj a‖ ^ 2 = A + B * φ ∧ ‖Label.internal a‖ ^ 2 = A + B * ψ := by
  let v : Cyc := ⟨a 0 - a 4, a 1 - a 4, a 2 - a 4, a 3 - a 4⟩
  have hp : Cyc.embed v = Label.proj a := by
    simp only [v, Cyc.embed, Label.proj_apply, Fin.sum_univ_five, Five.dir]
    norm_num
    linear_combination -(a 4 : ℂ) * one_add_zeta_add
  have hi : Cyc.embed (Cyc.starEmbedInput v) = Label.internal a := by
    change _ = ∑ i, (a i : ℂ) * Five.dir i ^ 2
    rw [Fin.sum_univ_five]
    simp only [v, Cyc.embed, Cyc.starEmbedInput, Five.dir, ← pow_mul]
    norm_num
    linear_combination -(a 2 : ℂ) * one_add_zeta_add -
      ((a 3 : ℂ) * zeta + (a 4 : ℂ) * zeta ^ 3) * zeta_pow_five
  let y := Cyc.mul v v.conj
  let z := Cyc.mul (Cyc.starEmbedInput v) (Cyc.starEmbedInput v).conj
  have hy₁ : y.c1 = 0 := by
    simp [y, Cyc.mul, Cyc.conj, Cyc.mulZeta, Cyc.add_def, Cyc.smul_def]
    ring
  have hy₃ : y.c3 = y.c2 := by
    simp [y, Cyc.mul, Cyc.conj, Cyc.mulZeta, Cyc.add_def, Cyc.smul_def]
    ring
  have hz₁ : z.c1 = 0 := by
    simp [z, Cyc.mul, Cyc.conj, Cyc.mulZeta, Cyc.add_def, Cyc.smul_def]
    ring
  have hz₃ : z.c3 = z.c2 := by
    simp [z, Cyc.mul, Cyc.conj, Cyc.mulZeta, Cyc.add_def, Cyc.smul_def]
    ring
  have hz₀ : z.c0 = y.c0 - y.c2 := by
    simp [z, y, Cyc.starEmbedInput, Cyc.mul, Cyc.conj, Cyc.mulZeta, Cyc.add_def, Cyc.smul_def]
    ring
  have hz₂ : z.c2 = -y.c2 := by
    simp [z, y, Cyc.starEmbedInput, Cyc.mul, Cyc.conj, Cyc.mulZeta, Cyc.add_def, Cyc.smul_def]
    ring
  refine ⟨y.c0, -y.c2, ?_, ?_⟩
  · rw [← hp, Cyc.norm_embed_sq hy₁ hy₃]
    push_cast
    ring
  · rw [← hi, Cyc.norm_embed_sq hz₁ hz₃]
    change (z.c0 : ℝ) - (z.c2 : ℝ) * φ = (y.c0 : ℝ) + ((-y.c2 : ℤ) : ℝ) * ψ
    rw [hz₀, hz₂, ← Real.one_sub_goldenConj]
    push_cast
    ring

private theorem sq_gap_of_internal_le {a : Label} {T : ℝ} (hT : 0 ≤ T)
    (hin : ‖Label.internal a‖ ≤ T) (hout : R < ‖Label.proj a‖) :
    1 ≤ (T ^ 2 + 3) * (‖Label.proj a‖ ^ 2 - R ^ 2) := by
  have hR : 0 ≤ R := by rw [criticalRadius_five]; positivity
  have hR₂ : R ^ 2 = 3 + φ := by rw [criticalRadius_five, Real.sq_sqrt (by positivity)]
  obtain ⟨A, B, hA, hB⟩ := normSq_conjugates a
  have hsmall : 0 < ‖Label.proj a‖ ^ 2 - R ^ 2 := by nlinarith
  have hprod : (‖Label.proj a‖ ^ 2 - R ^ 2) * (‖Label.internal a‖ ^ 2 - (3 + ψ)) =
      (((A - 3) ^ 2 + (A - 3) * (B - 1) - (B - 1) ^ 2 : ℤ) : ℝ) := by
    rw [hA, hB, hR₂]
    push_cast
    linear_combination ((A : ℝ) - 3) * ((B : ℝ) - 1) * Real.goldenRatio_add_goldenConj +
      ((B : ℝ) - 1) ^ 2 * Real.goldenRatio_mul_goldenConj
  have hz : (A - 3) ^ 2 + (A - 3) * (B - 1) - (B - 1) ^ 2 ≠ 0 := by
    intro h
    have hzero : ‖Label.internal a‖ ^ 2 - (3 + ψ) = 0 := by
      rw [h, Int.cast_zero, mul_eq_zero] at hprod
      exact hprod.resolve_left hsmall.ne'
    have hu : ((A - 3 : ℤ) : ℝ) + ((B - 1 : ℤ) : ℝ) * ψ = 0 := by
      push_cast
      linarith
    rw [← Real.one_sub_goldenConj] at hu
    have heg : ((A + B - 4 : ℤ) : ℝ) + ((1 - B : ℤ) : ℝ) * φ = 0 := by
      push_cast
      push_cast at hu
      linarith
    obtain ⟨ha, hb⟩ := eq_zero_of_add_mul_phi_eq_zero heg
    have hb' : B = 1 := by omega
    have ha' : A = 3 := by omega
    rw [hA, hb', ha', hR₂] at hsmall
    norm_num at hsmall
  have hnorm : 1 ≤ |(‖Label.proj a‖ ^ 2 - R ^ 2) *
      (‖Label.internal a‖ ^ 2 - (3 + ψ))| := by
    rw [hprod]
    have hi : (1 : ℤ) ≤ |(A - 3) ^ 2 + (A - 3) * (B - 1) - (B - 1) ^ 2| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa using hz)
    exact_mod_cast hi
  rw [abs_mul, abs_of_pos hsmall, mul_comm] at hnorm
  have hψ₁ : -1 < ψ := by
    rw [← Real.one_sub_goldenConj]
    linarith [Real.goldenRatio_lt_two]
  have hψ₂ : ψ ≤ 0 := by
    rw [← Real.one_sub_goldenConj]
    linarith [Real.one_lt_goldenRatio]
  refine hnorm.trans (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hsmall.le)
  · nlinarith [sq_nonneg ‖Label.internal a‖, sq_nonneg T]
  · nlinarith [sq_le_sq₀ (norm_nonneg (Label.internal a)) hT |>.2 hin]

/-- A disk test that fails at the critical radius is separated in squared radius by an
inverse-square gap in the depth of its pre-letter site at any radius. -/
theorem critical_test_sq_gap {s : ℝ} {n : ℕ} {x : ℂ} (hx : x ∈ depthImage s n) (l : Letter)
    (hout : R < dist x l.center) :
    1 ≤ ((2 * (n : ℝ) + 1) ^ 2 + 3) * (dist x l.center ^ 2 - R ^ 2) := by
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨v, hv, -, he⟩ := Label.exists_short_globalWord s w 0
  obtain ⟨_, a, _, ha, -, hb⟩ := Label.globalWord_affine_bound v
  rw [ha, mul_zero, zero_add] at he
  have hlong : longChord ≤ 2 := by
    nlinarith [longChord_sq, Real.goldenRatio_lt_two, longChord_pos]
  have hin : ‖Label.internal a‖ ≤ 2 * (n : ℝ) := hb.trans
    (mul_le_mul hlong (by exact_mod_cast hv.trans hw) (by positivity) (by norm_num))
  have hc : ∃ b : Label, Label.proj b = l.center ∧ ‖Label.internal b‖ = 1 := by
    cases l
    · exact ⟨-Label.basis 0, by simp [Letter.center, leftCenter], by
        simp [Label.internal_neg, Label.internal_basis]⟩
    · exact ⟨-Label.basis 0, by simp [Letter.center, leftCenter], by
        simp [Label.internal_neg, Label.internal_basis]⟩
    · exact ⟨Label.basis 0, by simp [Letter.center, rightCenter], by
        simp [Label.internal_basis]⟩
    · exact ⟨Label.basis 0, by simp [Letter.center, rightCenter], by
        simp [Label.internal_basis]⟩
  obtain ⟨b, hb, hb'⟩ := hc
  rw [← he, ← hb, dist_eq_norm, ← map_sub] at hout ⊢
  apply sq_gap_of_internal_le (by positivity) _ hout
  rw [Label.internal_sub]
  exact (norm_sub_le ..).trans (add_le_add hin hb'.le)

/-- Below the squared gap every word of depth at most `n` has the same endpoint,
and every next disk test, including equality on the rim, agrees. -/
theorem critical_itinerary_freeze {n : ℕ} {r : ℝ} (hr : R ≤ r)
    (hgap : ((2 * (n : ℝ) + 1) ^ 2 + 3) * (r ^ 2 - R ^ 2) < 1) :
    (∀ w : List Letter, w.length ≤ n → applyWord 5 r w 0 = applyWord 5 R w 0) ∧
    (∀ (w : List Letter) (l : Letter), w.length ≤ n →
      (applyWord 5 r w 0 ∈ closedBall l.center r ↔
        applyWord 5 R w 0 ∈ closedBall l.center R)) := by
  have ht (x : ℂ) (hx : x ∈ depthImage R n) (l : Letter) :
      x ∈ closedBall l.center r ↔ x ∈ closedBall l.center R := by
    rw [mem_closedBall, mem_closedBall]
    refine ⟨fun hd ↦ ?_, fun hd ↦ hd.trans hr⟩
    by_contra! h
    have hg := critical_test_sq_gap hx l h
    have hh : dist x l.center ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ dist_nonneg (dist_nonneg.trans hd)).2 hd
    exact (hg.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hh _) (by positivity))).not_gt hgap
  have he (w : List Letter) (hw : w.length ≤ n) :
      applyWord 5 r w 0 = applyWord 5 R w 0 := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w l ih =>
      have hw' : w.length ≤ n := by
        simp only [List.length_append, List.length_singleton] at hw
        omega
      rw [applyWord_append, applyWord_append, ih hw']
      change l.perm 5 r (applyWord 5 R w 0) = l.perm 5 R (applyWord 5 R w 0)
      let x := applyWord 5 R w 0
      have htest := ht x ⟨w, hw', rfl⟩ l
      by_cases hx : x ∈ closedBall l.center R
      · rw [Letter.perm_apply_of_mem (htest.mpr hx), Letter.perm_apply_of_mem hx]
      · have hfix (s : ℝ) (hs : x ∉ closedBall l.center s) : l.perm 5 s x = x := by
          have hf : diskPerm 5 l.center s x = x := diskRotation_of_notMem hs
          cases l
          · exact hf
          · exact Equiv.Perm.inv_eq_iff_eq.mpr hf.symm
          · exact hf
          · exact Equiv.Perm.inv_eq_iff_eq.mpr hf.symm
        exact (hfix r (fun h ↦ hx (htest.mp h))).trans (hfix R hx).symm
  refine ⟨he, fun w l hw ↦ ?_⟩
  rw [he w hw]
  exact ht _ ⟨w, hw, rfl⟩ l

/-- The whole depth image is constant in an explicit inverse-square right neighbourhood. -/
theorem critical_depthImage_freeze {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε * ((n : ℝ) + 1) ^ 2 < 1 / 28) :
    depthImage (R + ε) n = depthImage R n := by
  have hn : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hε' : ε < 1 :=
    lt_of_le_of_lt (le_mul_of_one_le_right hε (one_le_pow₀ hn)) (hsmall.trans (by norm_num))
  have hR : R < 3 := by
    rw [criticalRadius_five, Real.sqrt_lt' (by norm_num)]
    linarith [Real.goldenRatio_lt_two]
  have hR' : 0 ≤ R := by rw [criticalRadius_five]; positivity
  have hq : (R + ε) ^ 2 - R ^ 2 ≤ 7 * ε := by
    rw [show (R + ε) ^ 2 - R ^ 2 = (2 * R + ε) * ε by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hε
  have hg : ((2 * (n : ℝ) + 1) ^ 2 + 3) ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hgap : ((2 * (n : ℝ) + 1) ^ 2 + 3) * ((R + ε) ^ 2 - R ^ 2) < 1 := calc
    _ ≤ (4 * ((n : ℝ) + 1) ^ 2) * (7 * ε) :=
      mul_le_mul hg hq (by nlinarith [mul_nonneg hR' hε]) (by positivity)
    _ = 28 * (ε * ((n : ℝ) + 1) ^ 2) := by ring
    _ < 1 := by linarith
  have he := (critical_itinerary_freeze (le_add_of_nonneg_right hε) hgap).1
  ext x
  constructor <;> rintro ⟨w, hw, h⟩
  · exact ⟨w, hw, (he w hw).symm.trans h⟩
  · exact ⟨w, hw, (he w hw).trans h⟩

/-- At every radius the central depth image is a singleton below the inverse-depth
separation scale. -/
theorem depthImage_central_eq_singleton {r ρ : ℝ} {n : ℕ} (hρ : 0 ≤ ρ)
    (hsmall : 2 * (n : ℝ) * ρ < shortChord) :
    depthImage r n ∩ closedBall 0 ρ = {0} := by
  have hzero : (0 : ℂ) ∈ depthImage r n := ⟨[], Nat.zero_le n, rfl⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr
    ⟨hzero, mem_closedBall_self hρ⟩)
  apply Set.mem_singleton_iff.mpr
  by_contra hne
  have h := depthImage_separation hx.1 hzero hne
  exact (h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx.2) (by positivity))).not_gt hsmall

end TDCSG.Five

end

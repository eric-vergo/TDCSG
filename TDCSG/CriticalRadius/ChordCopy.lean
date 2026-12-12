/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SliceOrders
import TDCSG.CriticalRadius.FoldedWalk

/-!
# Scaled copies of algebraic chords

A group element that realizes one generator on its scaled disk, together with its conjugate
by negation, gives a finite family of target words for each model word. These families transport
all return parameters of an algebraic chord to its scaled copy.
-/

@[expose] public section

open Complex Equiv Metric Relation Set

namespace TDCSG.CriticalRadius

private theorem neg_leftCenter : -leftCenter = rightCenter := by simp [leftCenter, rightCenter]

private theorem permB_neg (n : ℕ) (r : ℝ) (z : ℂ) : permB n r (-z) = -permA n r z := by
  simpa only [neg_leftCenter, permA, permB] using (FoldedWalk.neg_diskPerm n r leftCenter z).symm

private theorem permA_neg (n : ℕ) (r : ℝ) (z : ℂ) : permA n r (-z) = -permB n r z := by
  simpa only [neg_neg] using (congrArg Neg.neg (permB_neg n r (-z))).symm

/-- Conjugation by negation preserves the matching two-disk group. -/
theorem exists_neg_conjugate_mem_GG {n : ℕ} {r : ℝ} {g : Perm ℂ} (hg : g ∈ GG n n r r) :
    ∃ f ∈ GG n n r r, ∀ z : ℂ, f (-z) = -g z := by
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact ⟨permB n r, permB_mem_GG n n r r, permB_neg n r⟩
    · exact ⟨permA n r, permA_mem_GG n n r r, permA_neg n r⟩
  | one => exact ⟨1, one_mem _, fun _ ↦ rfl⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨f, hf, hfg⟩ := ihg
    obtain ⟨k, hk, hkh⟩ := ihh
    exact ⟨f * k, mul_mem hf hk, fun z ↦ by rw [Perm.mul_apply, hkh, hfg, Perm.mul_apply]⟩
  | inv g _ ih =>
    obtain ⟨f, hf, hfg⟩ := ih
    refine ⟨f⁻¹, inv_mem hf, fun z ↦ ?_⟩
    rw [Perm.inv_eq_iff_eq, hfg]
    exact congrArg Neg.neg (g.apply_symm_apply z).symm

private theorem applyWord_append (n : ℕ) (r : ℝ) (w v : List Letter) (z : ℂ) :
    applyWord n r (w ++ v) z = applyWord n r v (applyWord n r w z) := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih => exact ih (l.perm n r z)

private def inverseLetter : Letter → Letter
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b

private theorem perm_inverseLetter (n : ℕ) (r : ℝ) (l : Letter) :
    (inverseLetter l).perm n r = (l.perm n r)⁻¹ := by
  cases l <;> simp [inverseLetter, Letter.perm]

private theorem applyWord_reverse_inverse (n : ℕ) (r : ℝ) (w : List Letter) (z : ℂ) :
    applyWord n r (w.reverse.map inverseLetter) (applyWord n r w z) = z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, applyWord_append]
    change (inverseLetter l).perm n r
      (applyWord n r (w.reverse.map inverseLetter) (applyWord n r w (l.perm n r z))) = z
    rw [ih, perm_inverseLetter]
    exact (l.perm n r).symm_apply_apply z

private theorem exists_applyWord_eq {n : ℕ} {r : ℝ} {g : Perm ℂ} (hg : g ∈ GG n n r r) :
    ∃ w, ∀ z, applyWord n r w z = g z := by
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact ⟨[.a], fun _ ↦ rfl⟩
    · exact ⟨[.b], fun _ ↦ rfl⟩
  | one => exact ⟨[], fun _ ↦ rfl⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨w, hw⟩ := ihg
    obtain ⟨v, hv⟩ := ihh
    exact ⟨v ++ w, fun z ↦ by rw [applyWord_append, hv, hw, Perm.mul_apply]⟩
  | inv g _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w.reverse.map inverseLetter, fun z ↦ ?_⟩
    have h := applyWord_reverse_inverse n r w (g⁻¹ z)
    rw [hw, show g (g⁻¹ z) = z from g.apply_symm_apply z] at h
    exact h

private theorem exists_perm_eq_applyWord (n : ℕ) (r : ℝ) (w : List Letter) :
    ∃ g ∈ GG n n r r, ∀ z, g z = applyWord n r w z := by
  induction w with
  | nil => exact ⟨1, one_mem _, fun _ ↦ rfl⟩
  | cons l w ih =>
    obtain ⟨g, hg, hw⟩ := ih
    exact ⟨g * l.perm n r, mul_mem hg (l.perm_mem_GG n r), fun z ↦ hw (l.perm n r z)⟩

private theorem exists_finite_simulators {n : ℕ} {r R : ℝ} {C : ℂ} {fA fB g : Perm ℂ}
    (hfA : fA ∈ GG n n r r) (hfB : fB ∈ GG n n r r)
    (hA : ∀ z ∈ leftDisk R, fA (C * z) = C * permA n R z)
    (hB : ∀ z ∈ rightDisk R, fB (C * z) = C * permB n R z) (hg : g ∈ GG n n R R) :
    ∃ T : Set (Perm ℂ), T.Finite ∧ T ⊆ GG n n r r ∧
      ∀ z, ∃ f ∈ T, f (C * z) = C * g z := by
  have hgen {c : ℂ} {f : Perm ℂ} (hf : f ∈ GG n n r r)
      (h : ∀ z ∈ closedBall c R, f (C * z) = C * diskPerm n c R z) :
      ∃ T : Set (Perm ℂ), T.Finite ∧ T ⊆ GG n n r r ∧
        ∀ z, ∃ k ∈ T, k (C * z) = C * diskPerm n c R z := by
    refine ⟨{f, 1}, (finite_singleton 1).insert f, ?_, fun z ↦ ?_⟩
    · rintro k (rfl | rfl)
      · exact hf
      · exact one_mem _
    · by_cases hz : z ∈ closedBall c R
      · exact ⟨f, mem_insert _ _, h z hz⟩
      · exact ⟨1, mem_insert_of_mem _ rfl, by rw [diskPerm_apply, diskRotation_of_notMem hz]; rfl⟩
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact hgen hfA hA
    · exact hgen hfB hB
  | one =>
    exact ⟨{1}, finite_singleton 1, singleton_subset_iff.2 (one_mem _), fun z ↦ ⟨1, rfl, rfl⟩⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨T, hT, hTsub, hTsim⟩ := ihg
    obtain ⟨U, hU, hUsub, hUsim⟩ := ihh
    refine ⟨image2 (· * ·) T U, hT.image2 _ hU, ?_, fun z ↦ ?_⟩
    · rintro _ ⟨f, hf, k, hk, rfl⟩
      exact mul_mem (hTsub hf) (hUsub hk)
    · obtain ⟨k, hk, hkz⟩ := hUsim z
      obtain ⟨f, hf, hfw⟩ := hTsim (h z)
      exact ⟨f * k, mem_image2_of_mem hf hk, by rw [Perm.mul_apply, hkz, hfw, Perm.mul_apply]⟩
  | inv g _ ih =>
    obtain ⟨T, hT, hTsub, hTsim⟩ := ih
    refine ⟨Inv.inv '' T, hT.image _, ?_, fun z ↦ ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact inv_mem (hTsub hf)
    · obtain ⟨f, hf, hfw⟩ := hTsim (g⁻¹ z)
      rw [show g (g⁻¹ z) = z from g.apply_symm_apply z] at hfw
      exact ⟨f⁻¹, mem_image_of_mem _ hf, Perm.inv_eq_iff_eq.mpr hfw.symm⟩

private theorem exists_list_simulators {n : ℕ} {r R : ℝ} {C : ℂ} {fA fB : Perm ℂ}
    (hfA : fA ∈ GG n n r r) (hfB : fB ∈ GG n n r r)
    (hA : ∀ z ∈ leftDisk R, fA (C * z) = C * permA n R z)
    (hB : ∀ z ∈ rightDisk R, fB (C * z) = C * permB n R z) (w : List Letter) :
    ∃ U : List (List Letter), ∀ z, ∃ v ∈ U, applyWord n r v (C * z) = C * applyWord n R w z := by
  obtain ⟨g, hg, hw⟩ := exists_perm_eq_applyWord n R w
  obtain ⟨T, hT, hTsub, hTsim⟩ := exists_finite_simulators hfA hfB hA hB hg
  let := hT.fintype
  choose v hv using fun f : T ↦ exists_applyWord_eq (hTsub f.2)
  refine ⟨Finset.univ.toList.map v, fun z ↦ ?_⟩
  obtain ⟨f, hf, hfz⟩ := hTsim z
  exact ⟨v ⟨f, hf⟩, List.mem_map.2 ⟨⟨f, hf⟩, by simp, rfl⟩,
    (hv ⟨f, hf⟩ _).trans (hfz.trans (congrArg (C * ·) (hw z)))⟩

/-- A scaled copy of the right disk generator transfers an algebraic chord to the target radius. -/
theorem HasAlgebraicChord.of_scaled_right {n : ℕ} {r R : ℝ} {C : ℂ} {g : Perm ℂ}
    (h : HasAlgebraicChord n R) (hC : C ≠ 0) (hCa : IsAlgebraic ℚ C) (hg : g ∈ GG n n r r)
    (himpl : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z) : HasAlgebraicChord n r := by
  obtain ⟨f, hf, hfg⟩ := exists_neg_conjugate_mem_GG hg
  have hleft (z : ℂ) (hz : z ∈ leftDisk R) : f (C * z) = C * permA n R z := by
    have hneg : -z ∈ rightDisk R := by
      simpa only [leftDisk, rightDisk, ← neg_leftCenter, mem_closedBall, dist_neg_neg] using hz
    calc
      _ = -g (C * -z) := by simpa only [mul_neg, neg_neg] using hfg (C * -z)
      _ = -(C * permB n R (-z)) := congrArg Neg.neg (himpl (-z) hneg)
      _ = _ := by rw [permB_neg, mul_neg, neg_neg]
  obtain ⟨p, V, W, hV, hp, hVa, hreach⟩ := h
  choose U hU using exists_list_simulators hf hg hleft himpl
  refine ⟨C * p, C * V, W.flatMap U, mul_ne_zero hC hV, hCa.mul hp, hCa.mul hVa, hreach.mono ?_⟩
  intro s hs
  apply ReflTransGen.mono _ 0 s hs
  intro t u htu
  obtain ⟨w, hw, hwu⟩ := htu
  obtain ⟨v, hv, hvz⟩ := hU w (p + (t : ℂ) * V)
  refine ⟨v, List.mem_flatMap.2 ⟨w, hw, hv⟩, ?_⟩
  simpa only [hwu, mul_add, mul_left_comm C (t : ℂ), mul_left_comm C (u : ℂ)] using hvz

end TDCSG.CriticalRadius

end

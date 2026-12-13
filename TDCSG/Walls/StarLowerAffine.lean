/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarCode
public import TDCSG.Walls.GoldenStep

/-!
# Affine bounds for fivefold words

Every unrestricted word of length `L` acts by `z ↦ dir d * z + proj a`, with
`proj a = dir d - 1 + 2 * proj b` for some integral label `b` and
`‖internal a‖ ≤ longChord * L`. An actual word at a specified point agrees
with an unrestricted word of no greater length.

A base point is nonresonant if every unrestricted word fixing it acts as the
identity everywhere. Both `0` and the critical seed `-embed pointE` are
nonresonant, as detected by the coordinate parities of their labels.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius

namespace TDCSG.Five.Label

open Cyc

/-- The only unrestricted affine transformation fixing the seed is the identity. -/
def StarNonresonant (t : ℂ) : Prop :=
  ∀ w, globalWord 5 w t = t → ∀ z, globalWord 5 w z = z

private theorem turn_index (d : Fin 5) (l : Letter) :
    ∃ j : Fin 5, dir j = dir d * l.factor 5 ∧
      ‖internal (basis d - basis j)‖ = longChord := by
  have h (i : Fin 5) : ‖internal (basis i - basis (i + 1))‖ = longChord := by
    simpa [goldenRoot] using norm_internal_goldenRoot 0 i
  have hf : l.factor 5 = zeta ^ 4 ∨ l.factor 5 = zeta := by
    cases l <;> simp [Letter.factor, exp_rotationAngle_five, exp_two_pi_I_div_five]
  rcases hf with hf | hf
  · refine ⟨d - 1, ?_, ?_⟩
    · simpa only [hf, sub_add_cancel] using (dir_add_one_mul_zeta_pow_four (d - 1)).symm
    · rw [internal_sub, norm_sub_rev, ← internal_sub]
      simpa only [sub_add_cancel] using h (d - 1)
  · exact ⟨d + 1, by rw [hf, dir_add_one, mul_comm], h d⟩

/-- An unrestricted word has a translation label with a controlled internal
projection and a prescribed congruence in the left-centred frame. -/
theorem globalWord_affine_bound (w : List Letter) :
    ∃ (d : Fin 5) (a b : Label), (∀ z, globalWord 5 w z = dir d * z + proj a) ∧
      proj a = dir d - 1 + 2 * proj b ∧ ‖internal a‖ ≤ longChord * w.length := by
  induction w with
  | nil =>
    refine ⟨0, 0, 0, ?_⟩
    simp [globalWord, internal, Lattice.mode]
  | cons l w ih =>
    obtain ⟨d, a, b, hg, hp, hi⟩ := ih
    obtain ⟨j, hj, hroot⟩ := turn_index d l
    have hc : l.center = -1 ∨ l.center = 1 := by cases l <;> first | left; rfl | right; rfl
    rcases hc with hc | hc
    · refine ⟨j, a - (basis d - basis j), b, ?_, ?_, ?_⟩
      · intro z
        rw [globalWord, hg, Letter.glob, hc, map_sub, map_sub, proj_basis, proj_basis, hj]
        ring
      · rw [map_sub, map_sub, proj_basis, proj_basis, hp]
        ring
      · rw [internal_sub, List.length_cons, Nat.cast_succ]
        exact (norm_sub_le ..).trans (by rw [hroot]; linarith)
    · refine ⟨j, a + (basis d - basis j), b + (basis d - basis j), ?_, ?_, ?_⟩
      · intro z
        rw [globalWord, hg, Letter.glob, hc, map_add, map_sub, proj_basis, proj_basis, hj]
        ring
      · rw [map_add, map_add, map_sub, proj_basis, proj_basis, hp]
        ring
      · rw [internal_add, List.length_cons, Nat.cast_succ]
        exact (norm_add_le ..).trans (by rw [hroot]; linarith)

/-- Delete each inactive turn along the actual trajectory. -/
theorem exists_short_globalWord (r : ℝ) (w : List Letter) (x : ℂ) :
    ∃ v : List Letter, v.length ≤ w.length ∧ WordValid 5 r v x x ∧
      globalWord 5 v x = applyWord 5 r w x := by
  induction w generalizing x with
  | nil => exact ⟨[], le_rfl, trivial, rfl⟩
  | cons l w ih =>
    obtain ⟨v, hv, hvalid, he⟩ := ih (l.perm 5 r x)
    rw [applyWord, ← he]
    by_cases hx : x ∈ closedBall l.center r
    · rw [Letter.perm_apply_of_mem hx] at hvalid ⊢
      exact ⟨l :: v, Nat.succ_le_succ hv, ⟨hx, hx, hvalid⟩, rfl⟩
    · have hf : diskPerm 5 l.center r x = x := diskRotation_of_notMem hx
      have hfix : l.perm 5 r x = x := by
        cases l
        · exact hf
        · exact Equiv.Perm.inv_eq_iff_eq.mpr hf.symm
        · exact hf
        · exact Equiv.Perm.inv_eq_iff_eq.mpr hf.symm
      rw [hfix] at hvalid ⊢
      exact ⟨v, hv.trans (Nat.le_succ _), hvalid, rfl⟩

private theorem const_of_proj_zero {a : Label} (ha : proj a = 0) (i j : Fin 5) : a i = a j := by
  have hs : (fun k ↦ a (k + (j - i)) : Label) = a := by
    apply eq_of_weight_proj (weight_shift a _)
    rw [← proj_mul_conj_dir, ha, zero_mul]
  simpa only [add_sub_cancel] using (congrFun hs i).symm

private theorem nonresonant_of_parity {t : ℂ} (a : Label) (ha : proj a = t + 1)
    (hp : ∀ d : Fin 5, d ≠ 0 → ∃ i j : Fin 5,
      (a i - a (i + -d)) % 2 ≠ (a j - a (j + -d)) % 2) : StarNonresonant t := by
  intro w hw z
  obtain ⟨d, u, b, hg, hu, -⟩ := globalWord_affine_bound w
  rw [hg] at hw
  have hd : d = 0 := by
    by_contra hn
    obtain ⟨i, j, hij⟩ := hp d hn
    let v : Label := fun k ↦ a (k + -d)
    have hdir : (starRingEnd ℂ) (dir (-d)) = dir d := by
      simpa using dir_mul_conj_dir (-d) 0
    have hzero : proj (a - v - (b + b)) = 0 := by
      rw [map_sub, map_sub, map_add, show proj v = proj a * dir d by
        rw [← hdir, proj_mul_conj_dir], ha]
      linear_combination -hw + hu
    have hc := const_of_proj_zero hzero i j
    simp only [Pi.sub_apply, Pi.add_apply, v] at hc
    omega
  rw [hg, hd, dir_zero, one_mul]
  rw [hd, dir_zero, one_mul] at hw
  rw [add_left_cancel (hw.trans (add_zero t).symm), add_zero]

/-- No nonidentity unrestricted affine transformation fixes zero. -/
theorem starNonresonant_zero : StarNonresonant 0 := by
  apply nonresonant_of_parity (basis 0) (by simp)
  decide

/-- The critical seed also has trivial affine stabilizer. -/
theorem starNonresonant_neg_pointE : StarNonresonant (-embed pointE) := by
  apply nonresonant_of_parity (basis 0 - basis 1 + basis 2)
  · simp [pointE, embed, dir]
    ring
  · decide

end TDCSG.Five.Label

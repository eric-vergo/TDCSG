/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.OrbitRowBasic
public import TDCSG.Walls.OrbitMeterWindow

/-!
# Changes in occupation along a short horizontal family

At or above the fivefold necklace radius the physical window is the closed
union of the two disks. A fixed site switches occupation at most twice
along any ordered horizontal family of offsets of span less than two.
-/

public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow

namespace TDCSG.Walls.AdaptiveReadout

private def diskSlice (p : ℂ) (r x : ℝ) : Prop := ‖p - (x : ℂ)‖ ≤ r

private def unionSlice (p : ℂ) (r x : ℝ) : Prop :=
  diskSlice p r (x - 1) ∨ diskSlice p r (x + 1)

private def alternates (P : ℝ → Prop) (x y z w : ℝ) : Prop :=
  (¬ P x ∧ P y ∧ ¬ P z ∧ P w) ∨ (P x ∧ ¬ P y ∧ P z ∧ ¬ P w)

variable {r x y z w : ℝ} {p : ℂ}

private theorem diskSlice_of_between (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : diskSlice p r x) (hz : diskSlice p r z) : diskSlice p r y := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  simp only [diskSlice, ← sq_le_sq₀ (norm_nonneg _) hr, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im] at hx hz ⊢
  rcases le_total p.re y with h | h <;> nlinarith

private theorem not_alternates_unionSlice (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w)
    (hspan : w - x < 2) : ¬ alternates (unionSlice p r) x y z w := by
  rintro (⟨hx, hy, hz, hw⟩ | ⟨hx, hy, hz, hw⟩)
  -- The same disk cannot see two hits with a miss between them. In the
  -- crossed cases the span forces another hit before or after the pair.
  · rcases hy with hy | hy <;> rcases hw with hw | hw
    · exact hz (.inl (diskSlice_of_between (by linarith) (by linarith) hy hw))
    · exact hz (.inr (diskSlice_of_between (by linarith) (by linarith) hy hw))
    · exact hx (.inr (diskSlice_of_between (by linarith) (by linarith) hw hy))
    · exact hz (.inr (diskSlice_of_between (by linarith) (by linarith) hy hw))
  · rcases hx with hx | hx <;> rcases hz with hz | hz
    · exact hy (.inl (diskSlice_of_between (by linarith) (by linarith) hx hz))
    · exact hy (.inl (diskSlice_of_between (by linarith) (by linarith) hx hz))
    · exact hw (.inl (diskSlice_of_between (by linarith) (by linarith) hz hx))
    · exact hy (.inr (diskSlice_of_between (by linarith) (by linarith) hx hz))

/-- No four ordered offsets in a segment shorter than two alternate the occupation
of a single internal site. Sites outside the weight-zero module are always empty. -/
theorem not_four_alternating (hr : necklaceRadius 5 ≤ r) (u : ℂ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w) (hspan : w - x < 2) :
    let P := fun s : ℝ ↦ u ∈ row r s
    ¬ ((¬ P x ∧ P y ∧ ¬ P z ∧ P w) ∨ (P x ∧ ¬ P y ∧ P z ∧ ¬ P w)) := by
  change ¬ alternates (fun s ↦ u ∈ row r s) x y z w
  by_cases hu : ∃ a : Label, weight a = 0 ∧ u = internal a
  · obtain ⟨a, ha, rfl⟩ := hu
    have hrow : (fun s : ℝ ↦ internal a ∈ row r s) = unionSlice (2 * proj a) r := by
      ext s
      simp only [internal_mem_row_iff ha,
        (closedSublevel_eq_closedUnion_iff (criticalRadius_five_lt_necklaceRadius.le.trans hr)).mpr
          hr,
        closedUnion, diskUnion, mem_union, leftDisk, rightDisk, mem_closedBall, dist_eq_norm,
        leftCenter, rightCenter, unionSlice, diskSlice, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_one, sub_neg_eq_add, sub_sub_eq_add_sub, sub_add_eq_sub_sub]
      ring_nf
    rw [hrow]
    exact not_alternates_unionSlice hxy hyz hzw hspan
  · have hnone (s : ℝ) : u ∉ row r s := fun ⟨a, ha, he, _⟩ ↦ hu ⟨a, ha, he⟩
    simp [alternates, hnone]

/-- The edges between successive indices at which a target bit changes. -/
noncomputable def changeEdges {n : ℕ} (target : Fin (n + 1) → Prop) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ ¬ (target i.castSucc ↔ target i.succ)

theorem mem_changeEdges {n : ℕ} {target : Fin (n + 1) → Prop} {i : Fin n} :
    i ∈ changeEdges target ↔ ¬ (target i.castSucc ↔ target i.succ) := by
  classical
  simp [changeEdges]

/-- A fixed menu of `m` sites leaves two adjacent inputs with opposite target bits
indistinguishable whenever the target changes more than `2m` times. -/
theorem exists_adjacent_agree_of_lt_changes {n m : ℕ} (hr : necklaceRadius 5 ≤ r)
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) (hspan : ∀ i j, x i - x j < 2)
    (u : Fin m → ℂ) (target : Fin (n + 1) → Prop) (hm : 2 * m < (changeEdges target).card) :
    ∃ i : Fin n, i ∈ changeEdges target ∧
      ∀ l, u l ∈ row r (x i.castSucc) ↔ u l ∈ row r (x i.succ) := by
  classical
  by_contra! h
  let E := changeEdges target
  have hsep (i : E) : ∃ l, ¬ (u l ∈ row r (x i.val.castSucc) ↔ u l ∈ row r (x i.val.succ)) :=
    (h i i.property).imp fun _ hne ↦ by tauto
  choose g hg using hsep
  let P (i : E) := u (g i) ∈ row r (x i.val.castSucc)
  let key (i : E) := (decide (P i), g i)
  have hcard : Fintype.card (Bool × Fin m) < Fintype.card E := by simpa [E] using hm
  have hlt (i j : E) (hij : i.val < j.val) (he : key i = key j) : False := by
    have hu : g i = g j := congrArg Prod.snd he
    have hp : P i ↔ P j := by
      have hb : decide (P i) = decide (P j) := congrArg Prod.fst he
      simpa using hb
    have hi := hg i
    have hj := hg j
    unfold P at hp
    rw [hu] at hp hi
    apply not_four_alternating hr (u (g j)) (hx (Fin.castSucc_le_succ i.val))
      (hx (show i.val.succ ≤ j.val.castSucc from hij)) (hx (Fin.castSucc_le_succ j.val))
      (hspan _ _)
    tauto
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt key hcard
  rcases lt_or_gt_of_ne (fun he' ↦ hij (Subtype.ext he')) with h | h
  · exact hlt i j h he
  · exact hlt j i h he.symm

/-- Any bit decoded by a fixed menu of `m` sites has at most `2m` changes. -/
theorem card_changes_le {n m : ℕ} (hr : necklaceRadius 5 ≤ r)
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) (hspan : ∀ i j, x i - x j < 2)
    (u : Fin m → ℂ) {target : Fin (n + 1) → Prop} {decode : (Fin m → Prop) → Prop}
    (hdecode : ∀ i, target i ↔ decode (fun l ↦ u l ∈ row r (x i))) :
    (changeEdges target).card ≤ 2 * m := by
  by_contra! hm
  obtain ⟨i, hi, he⟩ := exists_adjacent_agree_of_lt_changes hr hx hspan u target hm
  apply mem_changeEdges.mp hi
  rw [hdecode, hdecode, show (fun l ↦ u l ∈ row r (x i.castSucc)) = _ from
    funext fun l ↦ propext (he l)]

theorem changeEdges_even (n : ℕ) : changeEdges (fun i : Fin (n + 1) ↦ Even i.val) = .univ := by
  ext i
  simp only [mem_changeEdges, Fin.val_castSucc, Fin.val_succ, Nat.even_add_one,
    Finset.mem_univ, iff_true]
  tauto

end TDCSG.Walls.AdaptiveReadout

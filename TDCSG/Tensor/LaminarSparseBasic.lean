/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarField
import Mathlib.Tactic.LinearCombination

/-!
# Sparse sampling for triangle wires with two errors
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Sparse

open Finset

noncomputable section

variable {n : ℕ} {J : Type*} [Fintype J]

/-- Three independent wire symbols. -/
abbrev Triple (n : ℕ) := Fin 3 → Fin n

/-- A pair of symbols at each of the three sites. -/
abbrev Addr (n : ℕ) := Fin 3 → Fin n × Fin n

/-- Both ends of each wire read the same value. -/
def triangle (d : Triple n) : Addr n := fun i ↦ (d i, d (i + 1))

open Classical in
/-- Unnormalized triangle tensor, with local ports grouped by site. -/
def target (a : Addr n) : ℂ := if a ∈ Set.range triangle then 1 else 0

theorem triangle_injective : Function.Injective (triangle (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ congrArg Prod.fst (congrFun h i)

theorem mass_target : mass (target (n := n)) = (n : ℝ) ^ 3 := by
  classical
  have h := Fintype.sum_of_injective (triangle (n := n)) triangle_injective
    (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖target a‖ ^ 2) (fun a ha ↦ by simp [target, ha])
    (fun d ↦ by simp [target])
  simp [Triple] at h
  unfold mass
  convert! h.symm using 2
  ext; simp

/-- Clear the remaining power of two in a single coefficient.
The multiplier is integral, although the coefficient need not be. -/
theorem normalize (e : ℂ) (b : ℕ) (hg : ∃ z : ℤ, (2 : ℂ) ^ b * e = z)
    (he : ‖e‖ < 1) : ∃ u z : ℤ, (u : ℂ) * (1 - e) = 2 * (z : ℂ) + 1 := by
  induction b with
  | zero =>
    obtain ⟨z, hz⟩ := hg
    simp only [pow_zero, one_mul] at hz
    have h : |z| < 1 := by
      rw [hz, Complex.norm_intCast] at he
      exact_mod_cast he
    have hz0 : z = 0 := by rw [abs_lt] at h; omega
    exact ⟨1, 0, by simp [hz, hz0]⟩
  | succ b ih =>
    obtain ⟨z, hz⟩ := hg
    rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
    · apply ih
      refine ⟨k, mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) ?_⟩
      rw [← mul_assoc, ← pow_succ', hz, hk, Int.cast_add, two_mul]
    · refine ⟨2 ^ (b + 1), 2 ^ b - k - 1, ?_⟩
      push_cast
      rw [mul_sub, hz, hk]
      push_cast
      ring

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Local substitutions followed by multiplication at site zero. -/
def pull (g : Fin 3 → α → β) (u : α → ℤ) (T : (Fin 3 → β) → ℂ)
    (a : Fin 3 → α) : ℂ := u (a 0) * T (fun i ↦ g i (a i))

open Classical in
theorem rank_pull (g : Fin 3 → α → β) (u : α → ℤ) (T : (Fin 3 → β) → ℂ)
    (U : Set (Fin 3)) : (flatten (pull g u T) U).rank ≤ (flatten T U).rank := by
  let r := fun (x : U → α) (i : U) ↦ g i (x i)
  let c := fun (x : ↥Uᶜ → α) (i : ↥Uᶜ) ↦ g i (x i)
  let M := (flatten T U).submatrix r c
  have hm (x : U → α) (y : ↥Uᶜ → α) :
      flatten (pull g u T) U x y = (u (merge (D := fun _ ↦ α) U x y 0) : ℂ) * M x y := by
    change _ * T _ = _ * T _
    congr 2
    funext i
    by_cases hi : i ∈ U <;> simp [merge, r, c, hi]
  refine le_trans ?_ (Matrix.rank_submatrix_le (flatten T U) r c)
  by_cases h : 0 ∈ U
  · let d := fun x : U → α ↦ (u (x ⟨0, h⟩) : ℂ)
    have hM : flatten (pull g u T) U = Matrix.diagonal d * M := by
      ext x y
      rw [hm, Matrix.diagonal_mul]
      simp [merge, h, d]
    rw [hM]
    exact Matrix.rank_mul_le_right ..
  · let d := fun x : ↥Uᶜ → α ↦ (u (x ⟨0, h⟩) : ℂ)
    have hM : flatten (pull g u T) U = M * Matrix.diagonal d := by
      ext x y
      rw [hm, Matrix.mul_diagonal, mul_comm]
      simp [merge, h, d]
    rw [hM]
    exact Matrix.rank_mul_le_left ..

private theorem card_instances {X : Type*} (a b : Fintype X) :
    @Fintype.card X a = @Fintype.card X b := by rw [Subsingleton.elim a b]

private theorem rank_instances {X Y : Type*} (M : Matrix X Y ℂ) (a b : Fintype Y) :
    @Matrix.rank X Y ℂ a _ M ≤ @Matrix.rank X Y ℂ b _ M := by rw [Subsingleton.elim a b]

open Classical in
private theorem diagonal [Nonempty α] (T : J → (Fin 3 → α) → ℂ) (c : J → Fin 3)
    (hm : ∀ a, ∃ z : ℤ,
      (shared ℂ (fun _ : Fin 3 ↦ ()) (fun _ ↦ α) - ∑ j, T j) a = 2 * (z : ℂ)) :
    (Fintype.card α : ℝ) ≤ ∑ j, ((flatten (T j) {c j}).rank : ℝ) := by
  let S := fun j ↦ ({c j} : Set (Fin 3))
  have hs : Compatible S := by
    intro j k
    by_cases h : c j = c k
    · left; simp [S, h]
    · right; right; simpa [S]
  have h := Arithmetic.assigned_mod (fun _ : Fin 3 ↦ ()) (fun _ ↦ α) T 2 le_rfl hs (by
    simpa using hm)
  have hc (j : J) : Fintype.card (Crossing (fun _ : Fin 3 ↦ ()) (fun _ ↦ α) (S j)) =
      Fintype.card α := by
    obtain ⟨k, hk⟩ := exists_ne (c j)
    let _ : Unique {x // Split (fun _ : Fin 3 ↦ ()) (S j) x} :=
      { default := ⟨(), ⟨c j, rfl, rfl⟩, k, hk, rfl⟩,
        uniq := fun _ ↦ Subsingleton.elim .. }
    exact Fintype.card_congr (Equiv.piUnique (fun _ ↦ α))
  rw [← one_mul (Fintype.card α : ℝ), ← le_div_iff₀ (by positivity), sum_div]
  refine h.trans (sum_le_sum fun j _ ↦ ?_)
  have hc' (b : Fintype (Crossing (fun _ : Fin 3 ↦ ()) (fun _ ↦ α) (S j))) :
      @Fintype.card _ b = Fintype.card α := by
    exact (card_instances b _).trans (hc j)
  rw [hc']
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (rank_instances _ _ _)) (by positivity)

open Classical in
/-- An induced collection avoiding off-support errors charges one unit per
retained triangle, even with different orders of two on the diagonal. -/
theorem clean_bound (T : J → Addr n → ℂ) (b : ℕ) (E : Addr n → ℂ)
    (he : ∀ a, ∃ z : ℤ, (target (n := n) - (∑ j, T j) - E) a = 2 * (z : ℂ))
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ b * E a = z)
    (D : Finset (Triple n)) (hd : ∀ d ∈ D, ‖E (triangle d)‖ < 1)
    (ho : ∀ x : Fin 3 → D, ¬(∀ i, x 0 = x i) →
      let a := fun i ↦ triangle (x i).val i
      a ∉ Set.range triangle ∧ E a = 0)
    (c : J → Fin 3) :
    (#D : ℝ) ≤ ∑ j, ((flatten (T j) {c j}).rank : ℝ) := by
  rcases D.eq_empty_or_nonempty with hD | hD
  · rw [hD, card_empty, Nat.cast_zero]
    exact sum_nonneg fun _ _ ↦ by positivity
  let _ : Nonempty D := hD.to_subtype
  choose u z hz using fun d : D ↦ normalize _ b (hg (triangle d.val)) (hd _ d.property)
  let g := fun (i : Fin 3) (d : D) ↦ triangle d.val i
  let V := fun j ↦ pull g u (T j)
  have hm (x : Fin 3 → D) : ∃ w : ℤ,
      (shared ℂ (fun _ : Fin 3 ↦ ()) (fun _ ↦ ↥D) - ∑ j, V j) x = 2 * (w : ℂ) := by
    let a := fun i ↦ g i (x i)
    obtain ⟨w, hw⟩ := he a
    simp only [Pi.sub_apply] at hw
    have hv : (∑ j, V j) x = u (x 0) * ((∑ j, T j) a) := by
      rw [Finset.sum_apply, Finset.sum_apply, mul_sum]
      rfl
    rw [Pi.sub_apply, hv]
    by_cases hx : ∀ i, x 0 = x i
    · have ha : a = triangle (x 0).val := funext fun i ↦ by simp [a, g, ← hx i]
      have hs : ∃ d : Unit → D, ∀ i, d () = x i := ⟨fun _ ↦ x 0, hx⟩
      rw [ha] at hw ⊢
      simp only [target, Set.mem_range_self, ite_true] at hw
      refine ⟨u (x 0) * w - z (x 0), ?_⟩
      rw [shared, ite_eq_left hs]
      push_cast
      linear_combination (u (x 0) : ℂ) * hw - hz (x 0)
    · have hs : ¬∃ d : Unit → D, ∀ i, d () = x i := by
        rintro ⟨d, hd'⟩
        exact hx fun i ↦ (hd' 0).symm.trans (hd' i)
      obtain ⟨ha, h0⟩ := ho x hx
      change a ∉ Set.range triangle at ha
      change E a = 0 at h0
      rw [target, ite_eq_right ha, h0] at hw
      refine ⟨u (x 0) * w, ?_⟩
      rw [shared, ite_eq_right hs]
      push_cast
      linear_combination (u (x 0) : ℂ) * hw
  have h := diagonal V c hm
  rw [Fintype.card_coe] at h
  refine h.trans (sum_le_sum fun j _ ↦ Nat.cast_le.mpr ?_)
  exact (rank_instances _ _ _).trans ((rank_pull g u (T j) {c j}).trans (rank_instances _ _ _))

end

end TDCSG.Tensor.Laminar.Sparse

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.AnonymousGraphNine

/-!
# Exact coloured queries under a uniform hidden permutation

For a specified transcript the strategy fixes all queried addresses.
A response indicator is affine on the two possible values of a projection
entry. Expand its product over subsets of the queries.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.AnonymousGraph

open Fintype TorsionGraph TorsionSigned
open Tetrahedron (Colour State projection)

variable {E X : Type*} [Fintype E] [Fintype X] [DecidableEq X]

/-- Probability of a given answer vector at fixed addresses. The same
uniform permutation is used on both axes and at every query. -/
def probability (P : Colour → Matrix X X ℚ) (q : E → Colour × X × X) (a : E → ℚ) : ℚ :=
  (∑ σ : Equiv.Perm X, ∏ i,
    if P (q i).1 (σ (q i).2.1) (σ (q i).2.2) = a i then (1 : ℚ) else 0) /
      card (Equiv.Perm X)

private def slope (m a : ℚ) : ℚ :=
  ((if m = a then 1 else 0) - (if 0 = a then 1 else 0)) / m

/-- Entries are either zero or the same known nonzero constant. -/
def Binary (P : Colour → Matrix X X ℚ) (m : ℚ) : Prop :=
  ∀ k x y, P k x y = 0 ∨ P k x y = m

omit [Fintype X] [DecidableEq X] in
private theorem affine {P : Colour → Matrix X X ℚ} {m : ℚ} (hm : m ≠ 0) (hp : Binary P m)
    (a : ℚ) (k : Colour) (x y : X) :
    (if P k x y = a then (1 : ℚ) else 0) =
      slope m a * P k x y + (if 0 = a then 1 else 0) := by
  rcases hp k x y with h | h
  · simp [h]
  rw [h, slope, div_mul_cancel₀ _ hm, sub_add_cancel]

private theorem expand [DecidableEq E] {P : Colour → Matrix X X ℚ} {m : ℚ}
    (hm : m ≠ 0) (hp : Binary P m) (q : E → Colour × X × X) (a : E → ℚ) :
    probability P q a =
      (∑ s : Finset E, (∏ i ∈ s, slope m (a i)) *
        distinct (fun i : s => (q i).2) (fun i => P (q i).1) *
        (∏ i ∈ sᶜ, if 0 = a i then 1 else 0)) / card (Equiv.Perm X) := by
  simp only [probability, affine hm hp, Fintype.prod_add, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← permutation_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  exact (Finset.prod_coe_sort s (fun i => P (q i).1 (σ (q i).2.1) (σ (q i).2.2))).symm

variable (H : Type*) [Fintype H] [Nonempty H]
  (e : X ≃ State (ZMod 49) H) (f : X ≃ State (ZMod 7 × ZMod 7) H)

omit [DecidableEq X] in
private theorem moment (q : E → Colour × X × X) (he : card E < 16) :
    distinct (fun i => (q i).2)
      (fun i => (projection (ZMod 49) H (q i).1).submatrix e e) =
    distinct (fun i => (q i).2)
      (fun i => (projection (ZMod 7 × ZMod 7) H (q i).1).submatrix f f) := by
  classical
  let t (i : E) := (q i).1
  let d (i : E) := (q i).2
  rw [distinct_submatrix d (fun i => projection (ZMod 49) H (t i)) e,
    distinct_submatrix d (fun i => projection (ZMod 7 × ZMod 7) H (t i)) f]
  symm
  apply (ordinary_iff _ _ (card X)).mp _ X le_rfl d
  intro W _ _ hw g
  by_contra h
  have hc : coeff g H t ≠ 0 := by
    rw [coeff_ordinary]
    exact mul_ne_zero (scale_ne_zero H) (sub_ne_zero.mpr h)
  exact he.not_ge (sixteen (colour g t) H (Ne.symm (sub_ne_zero.mp hc)))

private theorem positive : ((49 * (card H : ℚ))⁻¹) ≠ 0 := by
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact inv_ne_zero (mul_ne_zero (by norm_num) hh)

omit [Fintype X] [DecidableEq X] in
private theorem binary (A : Type*) [AddGroup A] [Fintype A] [DecidableEq A]
    (ha : card A = 49) (g : X ≃ State A H) :
    Binary (fun k => (projection A H k).submatrix g g) (49 * (card H : ℚ))⁻¹ := by
  intro k x y
  simp only [Matrix.submatrix_apply, projection, Matrix.of_apply, card_prod, ha,
    Nat.cast_mul, Nat.cast_ofNat]
  split <;> simp

/-- Every individual transcript has the same probability below sixteen
coloured queries, allowing repetitions, loops and impossible answers. -/
theorem probability_eq (q : E → Colour × X × X) (a : E → ℚ) (he : card E < 16) :
    probability (fun k => (projection (ZMod 49) H k).submatrix e e) q a =
    probability (fun k => (projection (ZMod 7 × ZMod 7) H k).submatrix f f) q a := by
  classical
  rw [expand (positive H) (binary H _ (by simp [ZMod.card]) e),
    expand (positive H) (binary H _ (by norm_num [ZMod.card]) f)]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [moment H e f (fun i : s => q i) (by rw [card_coe]; exact (Finset.card_le_univ s).trans_lt he)]

/-- An adaptive strategy uses only earlier replies at each step. -/
abbrev Policy (E X : Type*) [LinearOrder E] :=
  (k : E) → ({j : E // j < k} → ℚ) → Colour × X × X

/-- A proposed transcript selects one branch of the strategy. -/
def transcript [LinearOrder E] (P : Colour → Matrix X X ℚ) (q : Policy E X) (a : E → ℚ) :=
  probability P (fun i => q i (fun j => a j.val)) a

/-- Adaptive strategies have equal transcript laws below sixteen queries. -/
theorem transcript_eq [LinearOrder E] (q : Policy E X) (a : E → ℚ) (he : card E < 16) :
    transcript (fun k => (projection (ZMod 49) H k).submatrix e e) q a =
    transcript (fun k => (projection (ZMod 7 × ZMod 7) H k).submatrix f f) q a :=
  probability_eq H e f _ _ he

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Summing all-hit probabilities over address assignments recovers the
ordinary moment, with one known nonzero factor per edge. -/
theorem all_hits {P : Colour → Matrix X X ℚ} {m : ℚ} (hp : Binary P m)
    (d : E → V × V) (t : E → Colour) :
    m ^ card E * ∑ q : V → X,
      probability P (fun i => (t i, q (d i).1, q (d i).2)) (fun _ => m) =
    ordinary d (fun i => P (t i)) := by
  have ha (k x y) : m * (if P k x y = m then 1 else 0) = P k x y := by
    split
    · simp_all
    · exact (mul_zero m).trans (hp k x y |>.resolve_right (by assumption)).symm
  simp only [probability, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← mul_assoc, Finset.sum_comm, Finset.mul_sum]
  have he (σ : Equiv.Perm X) :
      m ^ card E * ∑ q : V → X, ∏ i, (if P (t i) (σ (q (d i).1)) (σ (q (d i).2)) = m
        then (1 : ℚ) else 0) = ordinary d (fun i => P (t i)) := by
    rw [← ordinary_submatrix d (fun i => P (t i)) σ, Finset.mul_sum, ordinary]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => ha _ _ _
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    inv_mul_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

/-- A fixed list of sixteen addresses gives different all-hit probabilities.
This asserts a difference of laws, without claiming disjoint supports. -/
theorem probability_gap :
    card (DoublingTensor.Edge 2) = 16 ∧
    ∃ q : DoublingTensor.Edge 2 → Colour × X × X,
      probability (fun k => (projection (ZMod 49) H k).submatrix e e) q
        (fun _ => (49 * (card H : ℚ))⁻¹) ≠
      probability (fun k => (projection (ZMod 7 × ZMod 7) H k).submatrix f f) q
        (fun _ => (49 * (card H : ℚ))⁻¹) := by
  refine ⟨(sharp H).1, ?_⟩
  by_contra! h
  let t (i : DoublingTensor.Edge 2) := (DoublingTensor.edge (DoublingTensor.doubling 2) i).1
  have hc : coeff wiring H t ≠ 0 := by
    change contraction (DoublingTensor.edge (DoublingTensor.doubling 2))
        (projection (ZMod 7 × ZMod 7) H) -
      contraction (DoublingTensor.edge (DoublingTensor.doubling 2))
        (projection (ZMod 49) H) ≠ 0
    rw [(sharp H).2.2, (sharp H).2.1]
    norm_num
  apply hc
  rw [coeff_ordinary, ← ordinary_submatrix wiring (fun i => projection (ZMod 7 × ZMod 7) H (t i)) f,
    ← ordinary_submatrix wiring (fun i => projection (ZMod 49) H (t i)) e,
    ← all_hits (binary H _ (by norm_num [ZMod.card]) f) wiring t,
    ← all_hits (binary H _ (by simp [ZMod.card]) e) wiring t]
  simp_rw [h]
  simp

end TDCSG.Physics.AnonymousGraph

/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.HingeFrames
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod

/-! # Editing a fixed disk word at arbitrary registered points -/

@[expose] public section

open Equiv Metric TDCSG.Family

namespace TDCSG.Physics.LiftSpan

open SpinMask

variable {ι : Type*} {N M : ℕ} {R : ℝ}

/-- Each signed exponent can change by any multiple of its disk order. -/
inductive Edited (N M : ℕ) : Word → Word → Prop
  | nil : Edited N M [] []
  | cons {u w : Word} {b : Bool} {j k : ℤ}
      (hk : k ≡ j [ZMOD ↑(if b then M else N)]) (h : Edited N M u w) :
      Edited N M ((b, j) :: u) ((b, k) :: w)

variable {u v w : Word}

theorem Edited.refl (N M : ℕ) (w : Word) : Edited N M w w := by
  induction w with
  | nil => exact .nil
  | cons c w ih => exact .cons Int.ModEq.rfl ih

theorem Edited.trans (h : Edited N M u v) (g : Edited N M v w) : Edited N M u w := by
  induction h generalizing w with
  | nil => exact g
  | cons hk _ ih =>
    cases g with
    | cons hj hg => exact .cons (hj.trans hk) (ih hg)

theorem Edited.symm (h : Edited N M u w) : Edited N M w u := by
  induction h with
  | nil => exact .nil
  | cons hk _ ih => exact .cons hk.symm ih

theorem Edited.length (h : Edited N M u w) : u.length = w.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

noncomputable section

/-- Evaluate the disk test on each input after the blocks to its right. -/
def column (N M : ℕ) (R : ℝ) (site : ι → ℂ) (b : Bool) (w : Word) : ι → ZMod 2 := by
  classical
  exact fun i ↦ if (eval N M R w).1 (site i) ∈ closedBall (center b) R then 1 else 0

def columns (N M : ℕ) (R : ℝ) (site : ι → ℂ) : Word → List (ι → ZMod 2)
  | [] => []
  | (b, _) :: w => column N M R site b w :: columns N M R site w

/-- Compare full spin fibres by negating inputs selected by a binary vector. -/
def Relative (N M : ℕ) (R : ℝ) (site : ι → ℂ) (u w : Word) (x : ι → ZMod 2) : Prop :=
  ∀ i (v : SpinFiber), (eval N M R u).2 (site i, v) =
    (eval N M R w).2 (site i, if x i = 0 then v else -v)

private theorem unique {site : ι → ℂ} {x y : ι → ZMod 2}
    (h : Relative N M R site u w x) (g : Relative N M R site u w y) : x = y := by
  funext i
  have he := (eval N M R w).2.injective ((h i ![1, 0]).symm.trans (g i ![1, 0]))
  have hf := congrArg (fun a : SpinBundle ↦ a.2 0) he
  have hz : x i = 0 ↔ y i = 0 := by
    by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;> simp [hx, hy] <;> norm_num [hx, hy] at hf
  exact (by decide +kernel : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b) _ _ hz

private theorem sign_pow (S : Set ℂ) (a : ℤ) :
    ((1, signPerm S) : Lift) ^ a = if (a : ZMod 2) = 0 then 1 else (1, signPerm S) := by
  have h : ((1, signPerm S) : Lift) ^ (2 : ℤ) = 1 := by
    norm_cast
    exact Prod.ext (one_pow _) (signPerm_sq S)
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num only [Nat.cast_ofNat]
  split_ifs with ha
  · obtain ⟨j, rfl⟩ := ha
    rw [zpow_mul, h, one_zpow]
  have ho : a = 2 * (a / 2) + 1 := by omega
  conv => lhs; arg 2; rw [ho]
  rw [zpow_add, zpow_one, zpow_mul, h, one_zpow, one_mul]

variable (site : ι → ℂ) (hR : 0 < R) (hn : ∀ b : Bool, (if b then M else N) ≠ 0)

include hR hn in
private theorem step {x : ι → ZMod 2} (h : Relative N M R site u w x)
    (b : Bool) (k a : ℤ) :
    Relative N M R site ((b, k + ↑(if b then M else N) * a) :: u) ((b, k) :: w)
      ((a : ZMod 2) • column N M R site b w + x) := by
  classical
  let S := {z | (eval N M R w).1 z ∈ closedBall (center b) R}
  have ht : gate N M R b ^ (if b then M else N) * eval N M R w =
      eval N M R w * (1, signPerm S) := by
    have he := eval_test (N := N) (M := M) hR b (hn b) w
    rw [test, eval_append, eval_append, eval_undo, eval_single, zpow_natCast, mul_assoc,
      inv_mul_eq_iff_eq_mul] at he
    exact he
  have ha : (gate N M R b ^ (if b then M else N)) ^ a * eval N M R w =
      eval N M R w * ((1, signPerm S) : Lift) ^ a := by
    have hs : SemiconjBy (eval N M R w) (1, signPerm S)
        (gate N M R b ^ (if b then M else N)) := ht.symm
    exact (hs.zpow_right a).eq.symm
  intro i v
  simp only [eval, zpow_add, zpow_mul, zpow_natCast, Prod.snd_mul, Perm.mul_apply, h i v]
  apply congrArg (gate N M R b ^ k).2
  rw [← Perm.mul_apply, ← Prod.snd_mul, ha, sign_pow, Prod.snd_mul, Perm.mul_apply]
  by_cases hs : site i ∈ S
  · have hc : column N M R site b w i = 1 := ite_eq_left hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, mul_one]
    have he := (by decide +kernel :
      ∀ r s : ZMod 2, (r + s = 0) ↔ (r = 0 ↔ s = 0)) (a : ZMod 2) (x i)
    by_cases ha' : (a : ZMod 2) = 0 <;> by_cases hx : x i = 0 <;>
      simp [he, ha', hx, signPerm_apply, hs]
  have hc : column N M R site b w i = 0 := ite_eq_right hs
  by_cases ha' : (a : ZMod 2) = 0 <;> simp [ha', hc, signPerm_apply, hs]

include hR hn in
/-- Full-turn edits realize precisely the span of the transported active supports.
The input family need not be closed under the disk action. -/
theorem edited_iff (w : Word) (x : ι → ZMod 2) :
    (∃ u, Edited N M u w ∧ Relative N M R site u w x) ↔
      x ∈ Submodule.span (ZMod 2) {v | v ∈ columns N M R site w} := by
  induction w generalizing x with
  | nil =>
    have h : Relative N M R site [] [] 0 := by intro i v; simp
    simp only [columns, List.not_mem_nil, Set.ofPred_false, Submodule.span_empty,
      Submodule.mem_bot]
    constructor
    · rintro ⟨u, hu, hr⟩
      cases hu
      exact unique hr h
    rintro rfl
    exact ⟨_, .nil, h⟩
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    have he : {v | v ∈ columns N M R site ((b, k) :: w)} =
        insert (column N M R site b w) {v | v ∈ columns N M R site w} := by
      ext
      simp [columns]
    rw [he, Submodule.mem_span_insert]
    constructor
    · rintro ⟨u, hu, hr⟩
      cases hu with
      | @cons u _ _ j _ hk hu =>
        obtain ⟨a, ha⟩ := hk.dvd
        rw [sub_eq_iff_eq_add'.mp ha] at hr
        have hex : ∃ y, Relative N M R site u w y := by
          clear hr ih he
          induction hu with
          | nil => exact ⟨0, fun i v ↦ by simp⟩
          | @cons _ _ b j k h _ ih' =>
            obtain ⟨y, hy⟩ := ih'
            obtain ⟨r, hr⟩ := h.dvd
            rw [sub_eq_iff_eq_add'.mp hr]
            exact ⟨_, step site hR hn hy b k r⟩
        obtain ⟨y, hy⟩ := hex
        exact ⟨a, y, (ih y).mp ⟨u, hu, hy⟩, unique hr (step site hR hn hy b k a)⟩
    rintro ⟨a, y, hy, rfl⟩
    obtain ⟨u, hu, hr⟩ := (ih y).mpr hy
    have ha : ((a.val : ℤ) : ZMod 2) = a := by simp
    rw [← ha]
    refine ⟨_, .cons ?_ hu, step site hR hn hr b k a.val⟩
    rw [Int.modEq_iff_dvd, add_sub_cancel_left]
    exact dvd_mul_right _ _

variable [Fintype ι] [DecidableEq ι]

/-- Each transported active support has even total color. -/
def Compatible (vs : List (ι → ZMod 2)) (c : ι → ZMod 2) : Prop :=
  ∀ v ∈ vs, ∑ i, v i * c i = 0

private theorem dual_apply (f : Module.Dual (ZMod 2) (ι → ZMod 2)) (x : ι → ZMod 2) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  have h : x = ∑ i, x i • Pi.single i (1 : ZMod 2) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [h, map_sum]
  simp

omit [DecidableEq ι] in
private theorem span_iff (vs : List (ι → ZMod 2)) (x : ι → ZMod 2) :
    x ∈ Submodule.span (ZMod 2) {v | v ∈ vs} ↔
      ∀ c, Compatible vs c → ∑ i, x i * c i = 0 := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
    (Submodule.span (ZMod 2) {v | v ∈ vs}) x]
  constructor
  · intro h c hc
    let f : Module.Dual (ZMod 2) (ι → ZMod 2) := ∑ i, c i • LinearMap.proj i
    have hf (v : ι → ZMod 2) : f v = ∑ i, v i * c i := by
      simp [f, LinearMap.sum_apply, mul_comm]
    rw [← hf]
    apply h
    rw [Submodule.mem_dualAnnihilator]
    have hle : Submodule.span (ZMod 2) {v | v ∈ vs} ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun v hv ↦ LinearMap.mem_ker.mpr ((hf v).trans (hc v hv))
    exact fun _ hv ↦ hle hv
  intro h f hf
  rw [dual_apply]
  apply h
  intro v hv
  rw [← dual_apply]
  rw [Submodule.mem_dualAnnihilator] at hf
  exact hf _ (Submodule.subset_span hv)

open HingeSpin

/-- The annihilator test for one prescribed lift on a strict hinge. -/
theorem coloring_iff (P : Register ι N M R) (w : Word) (S : Finset ι) :
    (∃ u, Edited N M u w ∧ P.relativeSign u w S) ↔
      ∀ c, Compatible (columns N M R P.site w) c → ∑ i ∈ S, c i = 0 := by
  let x : ι → ZMod 2 := fun i ↦ if i ∈ S then 1 else 0
  have h (u : Word) : P.relativeSign u w S ↔ Relative N M R P.site u w x := by
    simp [Register.relativeSign, Register.restriction, Relative, x]
  simp only [h, edited_iff P.site P.radius_pos (N := N) (M := M) P.order_ne_zero, span_iff]
  simp [x]

/-- Every spin restriction over the same positional permutation is an edit of this word. -/
def Spans (P : Register ι N M R) (w : Word) : Prop :=
  ∀ u, (∀ i, (eval N M R u).1 (P.site i) = (eval N M R w).1 (P.site i)) →
    ∃ v, Edited N M v w ∧ P.restriction v = P.restriction u

theorem spans_iff_masks (P : Register ι N M R) (w : Word) :
    Spans P w ↔ ∀ S : Finset ι, Odd N ∨ Odd M ∨ Even S.card →
      ∃ u, Edited N M u w ∧ P.relativeSign u w S := by
  constructor
  · intro h S hs
    obtain ⟨u, hu⟩ := (relative_masks P w S).mpr hs
    obtain ⟨v, hv, hvu⟩ := h u (fun i ↦ by
      simpa only [eval_fst] using congrArg Prod.fst (hu i 0))
    refine ⟨v, hv, fun i a ↦ ?_⟩
    rw [hvu]
    exact hu i a
  intro h u hu
  obtain ⟨S, ⟨hs, hp⟩, _⟩ := P.relativeSign_existsUnique hu
  obtain ⟨v, hv, hvw⟩ := h S hp
  exact ⟨v, hv, funext fun i ↦ funext fun a ↦ (hvw i a).trans (hs i a).symm⟩

omit [DecidableEq ι] in
/-- At two even orders only constant colorings may survive. With an odd order
only the zero coloring may survive. -/
theorem spans_iff (P : Register ι N M R) (w : Word) :
    Spans P w ↔ ∀ c, Compatible (columns N M R P.site w) c →
      (∀ i j, c i = c j) ∧ (Odd N ∨ Odd M → c = 0) := by
  classical
  rw [spans_iff_masks]
  simp only [coloring_iff]
  constructor
  · intro h c hc
    constructor
    · intro i j
      by_cases hij : i = j
      · rw [hij]
      have he := h {i, j} (.inr (.inr (by simp [hij]))) c hc
      rw [Finset.sum_pair hij] at he
      exact (by decide +kernel : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ he
    intro ho
    funext i
    simpa using h {i} (ho.imp_right Or.inl) c hc
  intro h S he c hc
  by_cases ho : Odd N ∨ Odd M
  · rw [(h c hc).2 ho]
    simp
  have hS := (he.resolve_left (not_or.mp ho).1).resolve_left (not_or.mp ho).2
  have hz : (S.card : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp hS)
  calc
    _ = ∑ _i ∈ S, c P.joint := Finset.sum_congr rfl (fun i _ ↦ (h c hc).1 i P.joint)
    _ = 0 := by rw [Finset.sum_const, nsmul_eq_mul, hz, zero_mul]

end
end TDCSG.Physics.LiftSpan
end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.OffLineLocality
import TDCSG.Tiling.PatternRigidityParity


/-! # Dimension costs with a common block of omitted switches -/

@[expose] public noncomputable section

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.CriticalRadius
open scoped ComplexConjugate

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {m k : ℕ} {z : Fin m × Site → ℂ}

namespace OffLine

open Walls.SwitchTable SwitchCode Physics.Code

variable {d : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

namespace Candidate

theorem zero (H : Candidate T e V d) {x : Fin (2 * m)} (hx : d < x.val) : amp T V x = 0 := by
  funext i
  by_contra hn
  obtain ⟨y, hy, he⟩ := H.covers i (T x) hn
  exact hx.not_ge (H.injective he ▸ hy)

/-- Charge a live position once, and once more when its successor is empty.
All charges lie in the available prefix or its immediate successor. -/
theorem budget (H : Candidate T e V d) : ∑ r : Ray T V, Ray.cost r ≤ d + 2 := by
  classical
  have hs := H.short
  have hm := H.width
  let w := (live T V).filter fun x ↦ amp T V (next x) = 0
  let a : Fin (2 * m) := ⟨d + 1, by omega⟩
  have ha (x : Fin (2 * m)) (hx : x ∈ live T V) : x.val ≤ d :=
    le_of_not_gt fun hn ↦ (Finset.mem_filter.mp hx).2 (H.zero hn)
  have sub : live T V ∪ w.image next ⊆ Finset.Iic a := by
    intro i hi
    rw [Finset.mem_Iic, Fin.le_def]
    rcases Finset.mem_union.mp hi with h | h
    · exact (ha i h).trans (Nat.le_succ _)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    have := ha x (Finset.mem_filter.mp hx).1
    simp only [next, a, show x.val + 1 < 2 * m by omega, ↓reduceDIte]
    omega
  have dis : Disjoint (live T V) (w.image next) := by
    rw [Finset.disjoint_left]
    intro i hi hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hx).2
  have hu := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ next_injective,
    Fin.card_Iic] at hu
  let f := fun x ↦ 1 + if amp T V (next x) = 0 then 1 else (0 : ℕ)
  have he (r : Ray T V) : Ray.cost r = ∑ x ∈ Ray.fiber r, f x := by
    simp only [Ray.cost, f, Finset.card_filter, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, mul_one]
  simp_rw [he]
  rw [Ray.sum_fibers]
  simp only [f, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter]
  exact hu

theorem no_large (H : Candidate T e V d) (hk : 3 ≤ k) : False := by
  have : NeZero k := ⟨by omega⟩
  have hd := fun t ↦ (H.correct t).detects
  have hq (r : Ray T V) : 2 ≤ Ray.cost r := by
    have := Finset.card_pos.mpr (Ray.nonempty r)
    have := Ray.cost_lower H.walk H.injective H.local_bit H.supported H.active H.code hd hk r
    omega
  have hb := Ray.budget H.supported H.injective H.active H.code hd Ray.cost hq
    (Ray.constant_of_cost_lt H.walk H.injective H.local_bit H.supported H.active H.code hd hk)
  exact H.short.not_ge (hb.trans H.budget)

private def permute (p : Equiv.Perm (Fin m)) (u : Word m) : Equiv.Perm (Word m) where
  toFun w j := w (p.symm j) ^^ u j
  invFun w j := w (p j) ^^ u (p j)
  left_inv w := by funext j; simp
  right_inv w := by funext j; simp

private theorem transport (H : Candidate T e V d) (p : Equiv.Perm (Fin m)) (u : Word m)
    [NeZero k] :
    IsCode (fun i ↦ V i ∘ permute p u) ∧
      ∀ t, Recoverable (fun i ↦ V i ∘ permute p u) {t} := by
  let P := permute p u
  let W := fun i ↦ V i ∘ P
  have hc : IsCode W := by
    intro i j
    rw [← H.code i j]
    exact Fintype.sum_equiv P _ _ fun _ ↦ rfl
  refine ⟨hc, fun t ↦ hc.recoverable_iff.mpr (detects_iff.mpr ?_)⟩
  intro a b
  let t' : ({t} : Finset (Fin m)) := ⟨t, by simp⟩
  have hconst (v : ({t} : Finset (Fin m)) → Bool) : v = fun _ ↦ v t' :=
    funext fun l ↦ congrArg v (Subtype.ext (Finset.mem_singleton.mp l.property))
  have he : unitGram W {t} a b =
      unitGram V {p t} (fun _ ↦ a t' ^^ u (p t)) (fun _ ↦ b t' ^^ u (p t)) := by
    funext i j
    conv_lhs => rw [hconst a, hconst b]
    rw [gram_update, gram_update]
    apply Fintype.sum_equiv P
    intro w
    have hp : P (Function.update w t (b t')) =
        Function.update (P w) (p t) (b t' ^^ u (p t)) := by
      funext l
      obtain ⟨x, rfl⟩ := p.surjective l
      by_cases hx : x = t
      · subst x
        simp [P, permute]
      simp [P, permute, hx]
    have hv : P w (p t) = (w t ^^ u (p t)) := by simp [P, permute]
    simp only [W, Function.comp_apply, hp, hv]
    simp only [(by decide : ∀ x y b : Bool, ((x ^^ b) = (y ^^ b)) ↔ x = y)]
  rw [he]
  exact detects_iff.mp (H.correct _).detects _ _

private theorem four (H : Candidate T e V d) (hk : k = 2) : m = 4 ∧ d = 5 := by
  have hs := H.short
  have hm := H.width
  let p : Fin (2 * m) := ⟨d, by omega⟩
  let q : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hl : ∀ a b : Fin (2 * m), d ≤ a.val → a ≤ b →
      (mate e a).val + b.val ≤ (mate e b).val + a.val := by
    intro a b ha hb
    obtain ⟨x, hx⟩ := a
    obtain ⟨y, hy⟩ := b
    change x ≤ y at hb
    change d ≤ x at ha
    induction y, hb using Nat.le_induction with
    | base => exact le_rfl
    | succ y h ih =>
      have h₁ := ih (by omega)
      have h₂ := H.end_order (x := ⟨y, by omega⟩) (y := ⟨y+1, hy⟩)
        (by simp; omega) (by simp)
      simp only [Fin.lt_def] at h₁ h₂ ⊢
      omega
  have h₁ := hl p q (by simp [p]) (by simp [p, q]; omega)
  have h₂ := H.end_mate p le_rfl
  have h₃ := H.end_mate q (by simp [q]; omega)
  simp only [p, q] at h₁ h₂ h₃
  omega

private theorem opposite {T : Fin (2 * 4) → Word 4} {e : Fin 4 × Bool ≃ Fin (2 * 4)}
    {V : Fin 2 → Word 4 → ℂ} (H : Candidate T e V 5) (i : Fin 4) :
    mate e ⟨i.val, by omega⟩ = ⟨i.val + 4, by omega⟩ := by
  have h₁ := H.end_mate 5 (by decide)
  have h₂ := H.end_mate 7 (by decide)
  have h₃ := H.end_order (x := 5) (y := 6) (by decide) (by decide)
  have h₄ := H.end_order (x := 6) (y := 7) (by decide) (by decide)
  have f : mate e 5 = 1 := Fin.ext (by change _ = 1; omega)
  have g : mate e 6 = 2 := Fin.ext (by change _ = 2; omega)
  have h : mate e 7 = 3 := Fin.ext (by change _ = 3; omega)
  have r := mate_involutive e
  have a := r 5
  have b := r 6
  have c := r 7
  rw [f] at a
  rw [g] at b
  rw [h] at c
  have z : mate e 0 = 4 := by
    have hn := mate_ne (e := e) 0
    have he := r 0
    generalize mate e 0 = j at *
    fin_cases j <;> first | rfl | contradiction | simp_all
  fin_cases i
  · exact z
  · exact a
  · exact b
  · exact c

open PatternSynthesis PatternCapacity in
private theorem qubit {T : Fin (2 * 4) → Word 4} {e : Fin 4 × Bool ≃ Fin (2 * 4)}
    {V : Fin 2 → Word 4 → ℂ} (H : Candidate T e V 5) : False := by
  let x (i : Fin 4) : Fin (2 * 4) := ⟨i.val, by omega⟩
  let f := fun i ↦ (e.symm (x i)).1
  have hf : Function.Injective f := by
    intro i j he
    have hg : x i = x j ∨ mate e (x i) = x j := by
      suffices e.symm (x i) = e.symm (x j) ∨
        ((e.symm (x i)).1, !(e.symm (x i)).2) = e.symm (x j) by
        rcases this with h | h
        · exact .inl (e.symm.injective h)
        · exact .inr (e.eq_symm_apply.mp h)
      rcases Bool.eq_or_eq_not (e.symm (x j)).2 (e.symm (x i)).2 with h | h
      · exact .inl (Prod.ext he h.symm)
      · exact .inr (Prod.ext he h.symm)
    rw [show mate e (x i) = _ from H.opposite i] at hg
    simp only [x, Fin.ext_iff] at hg
    exact Fin.ext (by omega)
  let p := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  let P := permute p (T 0)
  have hrow (r : Fin (2 * 4)) : P (row r) = T r := by
    funext u
    obtain ⟨i, rfl⟩ := p.surjective u
    have he : T 0 (p i) ≠ T r (p i) ↔ row r i = true := by
      by_cases hr : r = 0
      · simp [hr]
      let a := (e.symm (x i)).2
      have hx : e (p i, a) = x i := e.apply_symm_apply _
      have hy : e (p i, !a) = ⟨i.val + 4, by omega⟩ := by
        rw [← mate_apply, hx]
        exact H.opposite _
      rw [H.changes (Fin.pos_iff_ne_zero.mpr hr) _ a, hx, hy, row_true]
      simp only [Finset.mem_Ico, x, Fin.le_def, Fin.lt_def, Fin.val_zero]
      omega
    simp only [P, permute, Equiv.coe_fn_mk, p.symm_apply_apply]
    exact (by decide : ∀ a b c : Bool, (a ≠ b ↔ c = true) → (c ^^ a) = b) _ _ _ he
  let W := fun i ↦ V i ∘ P
  obtain ⟨hc, hr⟩ := H.transport p (T 0)
  have hs : PatternCapacity.Supported W := by
    intro i w hw
    obtain ⟨r, _, hr⟩ := H.covers i (P w) hw
    exact ⟨r, P.injective ((hrow r).trans hr)⟩
  obtain ⟨a, ha⟩ := PatternRigidity.parity (m := 4) (by decide) (by decide) hc hs hr
  let t : Fin 4 := ⟨2 + a.val, by omega⟩
  have ht : amplitudes W t ≠ 0 := (ha t).mpr (by simp only [t]; omega)
  obtain ⟨z, _, he⟩ := hs.antipodal (fun t ↦ (hr t).detects) t true
  apply ht
  change (fun i ↦ W i (cut 4 t.val (!true))) = _
  rw [he]
  suffices (fun i ↦ W i (cut 4 t.val true)) = 0 by rw [this, smul_zero]
  rw [cut_row]
  let r : Fin (2 * 4) := ⟨t.val + 4, by omega⟩
  change (fun i ↦ V i (P (row r))) = 0
  rw [hrow]
  exact H.zero (by simp only [r, t]; omega)

theorem impossible (H : Candidate T e V d) : False := by
  rcases H.large.eq_or_lt with rfl | hk
  · obtain ⟨rfl, rfl⟩ := H.four rfl
    exact H.qubit
  exact H.no_large hk

end Candidate

end OffLine

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

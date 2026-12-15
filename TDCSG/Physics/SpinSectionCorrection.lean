/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinSectionSplit

/-! # Removing residual phases using the alternating group -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)} {S : Finset ι} {a : Turn ι} {p : Perm ι} {s : ι → ℂˣ}

theorem Reach.ratio {t : ι → ℂˣ} (hs : Reach T p s) (ht : Reach T p t) :
    Reach T 1 (fun i ↦ s i / t i) := by
  simpa [div_eq_mul_inv, mul_comm] using ht.inv.mul hs

private theorem even_three {x y z : ι} (hy : y ≠ x) (hz : z ≠ x) :
    swap x y * swap x z ∈ alternatingGroup ι := by
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hy.symm, Perm.sign_swap hz.symm]
  simp

private theorem mark_pair (hn : 5 ≤ Fintype.card ι) (halt : alternatingGroup ι ≤ position T)
    (hdiff : ∀ g ∈ alternatingGroup ι, Reach T 1 (fun i ↦ s i / s (g i))) (x r : ι)
    (hr : s r = 1) : Reach T 1 (fun i ↦ (if i = x then s x else 1) /
      (if i = r then s x else 1)) := by
  by_cases hxr : x = r
  · simp only [hxr, div_self']; exact .one
  have aux (S : Finset ι) (h : S.card ≤ 4) : ∃ i, i ∉ S := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := S) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
    exact ⟨i, hi⟩
  obtain ⟨z, hz⟩ := aux {x, r} (by rw [Finset.card_pair hxr]; decide)
  obtain ⟨u, hu⟩ := aux {z, x, r} (by
    rw [Finset.card_insert_of_notMem hz, Finset.card_pair hxr]; decide)
  obtain ⟨v, hv⟩ := aux {u, z, x, r} (by
    rw [Finset.card_insert_of_notMem hu, Finset.card_insert_of_notMem hz, Finset.card_pair hxr])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz hu hv
  let g := swap x z * swap x r
  let f (i : ι) := s i / s (g i)
  have hf : Reach T 1 f := hdiff g (even_three hz.1 (Ne.symm hxr))
  have fx : f x = s x := by
    simp only [f, g, Perm.mul_apply, swap_apply_left,
      swap_apply_of_ne_of_ne (Ne.symm hxr) (Ne.symm hz.2), hr, div_one]
  have fu : f u = 1 := by
    simp only [f, g, Perm.mul_apply, swap_apply_of_ne_of_ne hu.2.1 hu.2.2,
      swap_apply_of_ne_of_ne hu.2.1 hu.1, div_self']
  have fv : f v = 1 := by
    simp only [f, g, Perm.mul_apply, swap_apply_of_ne_of_ne hv.2.2.1 hv.2.2.2,
      swap_apply_of_ne_of_ne hv.2.2.1 hv.2.1, div_self']
  let q := swap x v * swap x u
  have hq : q ∈ position T := halt (even_three hv.2.2.1 hu.2.1)
  have hpair : Reach T 1 (fun i ↦ (if i = x then s x else 1) /
      (if i = v then s x else 1)) := by
    convert hf.ratio (hf.pull hq) using 1
    funext i
    simp only [q, Perm.mul_apply]
    by_cases hix : i = x
    · rw [hix, swap_apply_left, swap_apply_of_ne_of_ne hu.2.1 (Ne.symm hv.1), fx, fu,
        ite_eq_left rfl, ite_eq_right (Ne.symm hv.2.2.1)]
    by_cases hiv : i = v
    · rw [hiv, swap_apply_of_ne_of_ne hv.2.2.1 hv.1, swap_apply_right, fv, fx,
        ite_eq_right hv.2.2.1, ite_eq_left rfl]
    rw [ite_eq_right hix, ite_eq_right hiv, div_self']
    by_cases hiu : i = u
    · rw [hiu, swap_apply_right, swap_apply_left, fu, fv, div_self']
    rw [swap_apply_of_ne_of_ne hix hiu, swap_apply_of_ne_of_ne hix hiv, div_self']
  let k := swap r z * swap r v
  have hk : k ∈ position T := halt (even_three hz.2 hv.2.2.2)
  have kx : k x = x := by
    rw [show k = swap r z * swap r v from rfl, Perm.mul_apply,
      swap_apply_of_ne_of_ne hxr (Ne.symm hv.2.2.1), swap_apply_of_ne_of_ne hxr (Ne.symm hz.1)]
  have kr : k r = v := by
    rw [show k = swap r z * swap r v from rfl, Perm.mul_apply,
      swap_apply_left, swap_apply_of_ne_of_ne hv.2.2.2 hv.2.1]
  have he (i : ι) : k i = x ↔ i = x :=
    ⟨fun hi ↦ k.injective (hi.trans kx.symm), fun hi ↦ hi ▸ kx⟩
  simpa only [he,
    show ∀ i, k i = v ↔ i = r from fun i ↦ by rw [← kr, k.injective.eq_iff]] using
    hpair.pull hk

/-- A cycle with a fixed site can be lifted with zero residual phase, using pure
alternating permutations and arbitrary signs. Two spare sites isolate a pair correction. -/
theorem correct_turn (hn : 5 ≤ Fintype.card ι) (d : ι → ℂˣ)
    (halt : ∀ g ∈ alternatingGroup ι, Reach T g (fun i ↦ d (g i) / d i))
    (hsgn : ∀ v : ι → ℂˣ, (∀ i, v i ^ 2 = 1) → Reach T 1 v)
    (ha : a ∈ T) {r : ι} (hr : a.p r = r) : Reach T a.p (fun i ↦ d (a.p i) / d i) := by
  let u (i : ι) := a.phase i * (d i / d (a.p i))
  have hur : u r = 1 := by simp [u, Turn.phase, hr]
  have hup : ∏ i, u i = -1 := by
    simp only [u, Finset.prod_mul_distrib, Finset.prod_div_distrib, Equiv.prod_comp a.p d,
      div_self', mul_one, Turn.product]
  have hdiff (g : Perm ι) (hg : g ∈ alternatingGroup ι) :
      Reach T 1 (fun i ↦ u i / u (g i)) := by
    let q := a.p * g * a.p⁻¹
    have hq : q ∈ alternatingGroup ι := by
      rw [Perm.mem_alternatingGroup] at hg ⊢
      simp [q, hg]
    have hleft : Reach T (a.p * g) (fun i ↦ d (a.p (g i)) / d (a.p i) * a.phase i) := by
      simpa [q] using (halt q hq).mul (.step ha)
    have hright := (Reach.step ha).mul (halt g hg)
    convert hleft.ratio hright using 1
    funext i
    simp [u, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have hrow (x : ι) := mark_pair hn (fun g hg ↦ ⟨_, halt g hg⟩) hdiff x r hur
  have hprod := Reach.diagonal_prod _ hrow Finset.univ
  have hu : Reach T 1 (fun i ↦ u i / (if i = r then -1 else 1)) := by
    convert hprod using 1
    funext i
    rw [Finset.prod_div_distrib, Fintype.prod_ite_eq]
    by_cases hi : i = r <;> simp [hi, hup]
  have hs : Reach T 1 (fun i ↦ if i = r then -1 else 1) :=
    hsgn _ fun i ↦ by split <;> simp
  have hh : Reach T 1 u := by
    have h := hu.mul hs
    rw [one_mul] at h
    convert h using 1
    funext i
    exact (div_mul_cancel (u i) (if i = r then (-1 : ℂˣ) else 1)).symm
  simpa [u, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    (Reach.step ha).mul hh.inv

end TDCSG.Physics.SpinSection

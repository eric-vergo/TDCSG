/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinSectionCorrection

/-! # Sign masks on symmetric registers with a proper turn -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)} {p : Perm ι} {s : ι → ℂˣ}

/-- Every attained row has total phase in the two signs. -/
theorem Reach.product_sq (h : Reach T p s) : (∏ i, s i) ^ 2 = 1 := by
  induction h with
  | one => simp
  | step => rw [Turn.product]; simp
  | @mul p q s t _ _ ih ik =>
    rw [Finset.prod_mul_distrib, Equiv.prod_comp q s, mul_pow, ih, ik, one_mul]
  | @inv p s _ ih =>
    rw [Finset.prod_inv_distrib, Equiv.prod_comp p⁻¹ s, inv_pow, ih, inv_one]

private theorem sign_cases {u : ℂˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have h' := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff] at h'
  exact h'.imp Units.ext Units.ext

private theorem pair_sign (hpos : position T = ⊤) {a : Turn ι}
    (ha : a ∈ T) (hproper : a.p.support ≠ Finset.univ) (x y : ι) :
    Reach T 1 (fun i ↦ (if i = x then -1 else 1) * (if i = y then -1 else 1)) := by
  by_cases hxy : x = y
  · subst y
    convert Reach.one using 1
    funext i
    by_cases hi : i = x <;> simp [hi]
  obtain ⟨k, hk, _⟩ := a.cycle
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hproper))
  have hkl : k ≠ l := fun h ↦ hl (h ▸ Perm.mem_support.mpr hk)
  let v (i : ι) : ℂˣ := if i ∈ a.p.support then -1 else 1
  have hv : Reach T 1 v := Turn.full ha
  have hpair : Reach T 1 (fun i ↦ if i ∈ (swap k l).support then -1 else 1) := by
    have h := hv.mul (hv.pull (p := swap k l) (by simp [hpos]))
    rw [one_mul] at h
    convert h using 1
    funext i
    simp only [v, Perm.one_apply, Perm.support_swap hkl, Finset.mem_insert, Finset.mem_singleton]
    by_cases hik : i = k
    · subst i
      simp [-Perm.mem_support, hl, Perm.mem_support.mpr hk]
    by_cases hil : i = l
    · subst i
      simp [-Perm.mem_support, hl, Perm.mem_support.mpr hk]
    rw [swap_apply_of_ne_of_ne hik hil]
    by_cases hi : i ∈ a.p.support <;> simp [-Perm.mem_support, hi, hik, hil]
  obtain ⟨q, hq⟩ := isConj_iff.mp (Perm.isConj_swap hkl hxy)
  have h := hpair.pull (p := q⁻¹) (by simp [hpos])
  convert h using 1
  funext i
  simp only [show q⁻¹ i ∈ (swap k l).support ↔ i ∈ (swap x y).support by
    rw [← hq, Perm.support_conj, Finset.mem_map_equiv, Perm.inv_def]]
  rw [Perm.support_swap hxy]
  by_cases hix : i = x
  · subst i
    simp [hxy]
  by_cases hiy : i = y
  · subst i
    simp [hix]
  simp [hix, hiy]

private theorem even_sign_row (hpos : position T = ⊤) {a : Turn ι}
    (ha : a ∈ T) (hproper : a.p.support ≠ Finset.univ)
    (hs : ∀ i, s i ^ 2 = 1) (he : ∏ i, s i = 1) : Reach T 1 s := by
  obtain ⟨j, _⟩ := a.cycle
  let f (x i : ι) := (if i = x then s x else 1) * (if i = j then s x else 1)
  have hf (x : ι) : Reach T 1 (f x) := by
    rcases sign_cases (hs x) with hx | hx
    · simp only [f, hx, ite_self, one_mul]
      exact .one
    · simpa only [f, hx] using pair_sign hpos ha hproper x j
  have e : (fun i ↦ ∏ x, f x i) = s := by
    funext i
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
    by_cases hi : i = j <;> simp [hi, he]
  exact e ▸ Reach.diagonal_prod f hf Finset.univ

/-- A proper turn provides all even sign masks. One odd turn gives every sign mask. -/
theorem reach_sign_row (hpos : position T = ⊤) {a : Turn ι}
    (ha : a ∈ T) (hproper : a.p.support ≠ Finset.univ)
    (hs : ∀ i, s i ^ 2 = 1) (hprod : oddTurn T ∨ ∏ i, s i = 1) : Reach T 1 s := by
  rcases sign_cases (u := ∏ i, s i) (by rw [← Finset.prod_pow]; simp [hs]) with he | he
  · exact even_sign_row hpos ha hproper hs he
  have hne : (-1 : ℂˣ) ≠ 1 := fun e ↦
    (show (-1 : ℂ) ≠ 1 by norm_num) (congrArg Units.val e)
  obtain ⟨b, hb, hodd⟩ := hprod.resolve_right (he ▸ hne)
  let u (i : ι) : ℂˣ := if i ∈ b.p.support then -1 else 1
  have hu : Reach T 1 u := Turn.full hb
  have hp : ∏ i, u i = -1 := by
    simp only [u, ← Finset.prod_filter, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hodd.neg_one_pow]
  have hm : Reach T 1 (fun i ↦ s i / u i) := by
    apply even_sign_row hpos ha hproper
    · intro i
      by_cases hi : i ∈ b.p.support <;> simp [-Perm.mem_support, div_pow, u, hi, hs]
    · rw [Finset.prod_div_distrib, he, hp, div_self']
  simpa using hm.mul hu

end TDCSG.Physics.SpinSection

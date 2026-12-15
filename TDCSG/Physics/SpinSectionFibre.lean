/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinSectionFrame
public import TDCSG.Physics.SpinSectionPosition

/-! # Exact phase fibres from transported full turns -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)} {S : Finset ι} {a : Turn ι} {p : Perm ι} {s : ι → ℂˣ}

/-- Conjugating a diagonal row by any lift cancels the access phases. -/
theorem Reach.pull (hp : p ∈ position T) (hs : Reach T 1 s) :
    Reach T 1 (fun i ↦ s (p i)) := by
  obtain ⟨v, hv⟩ := hp
  simpa [mul_comm, mul_left_comm, mul_assoc] using hv.inv.mul (hs.mul hv)

private def mark (x i : ι) : ℂˣ := if i = x then -1 else 1

private def Pair (T : Set (Turn ι)) (x y : ι) : Prop :=
  Reach T 1 (fun i ↦ mark x i * mark y i)

private theorem Pair.symm {x y : ι} (h : Pair T x y) : Pair T y x := by
  simpa only [Pair, mul_comm] using h

private theorem Pair.trans {x y z : ι} (h : Pair T x y) (k : Pair T y z) : Pair T x z := by
  have hm (i : ι) : mark y i * mark y i = 1 := by
    by_cases hi : i = y <;> simp [mark, hi]
  unfold Pair at *
  simpa only [one_mul, Perm.one_apply, mul_assoc, ← mul_assoc (mark y _) (mark y _), hm] using
    h.mul k

private theorem cross (h : alternatingGroup ι ≤ position T) (ha : a ∈ T)
    {x y : ι} (hx : x ∈ a.p.support) (hy : y ∉ a.p.support) : Pair T x y := by
  let z := a.p x
  have hz : z ∈ a.p.support := Perm.apply_mem_support.mpr hx
  have hxz : x ≠ z := (Perm.mem_support.mp hx).symm
  have hyx : y ≠ x := fun h ↦ hy (h ▸ hx)
  have hyz : y ≠ z := fun h ↦ hy (h ▸ hz)
  let q := swap x z * swap x y
  have hq : q ∈ position T := by
    apply h
    rw [Perm.mem_alternatingGroup, show q = swap x z * swap x y from rfl, map_mul,
      Perm.sign_swap hxz, Perm.sign_swap hyx.symm]
    simp
  let u (i : ι) : ℂˣ := if i ∈ a.p.support then -1 else 1
  have hu : Reach T 1 u := Turn.full ha
  have e : (fun i ↦ u i * u (q i)) = (fun i ↦ mark x i * mark y i) := by
    funext i
    simp only [q, Perm.mul_apply]
    by_cases hix : i = x
    · rw [hix, swap_apply_left, swap_apply_of_ne_of_ne hyx hyz]
      simp [-Perm.mem_support, mark, u, hy, hx, hyx.symm]
    by_cases hiy : i = y
    · rw [hiy, swap_apply_right, swap_apply_left]
      simp [-Perm.mem_support, mark, u, hy, hz, hyx]
    rw [swap_apply_of_ne_of_ne hix hiy]
    by_cases hiz : i = z
    · rw [hiz, swap_apply_right]
      simp [-Perm.mem_support, mark, u, hx, hz, hxz.symm, hyz.symm]
    rw [swap_apply_of_ne_of_ne hix hiz]
    by_cases hi : i ∈ a.p.support <;> simp [-Perm.mem_support, mark, u, hix, hiy, hi]
  simpa only [one_mul, Perm.one_apply, e, Pair] using hu.mul (Reach.pull hq hu)

private theorem pairs (h : Tree Finset.univ T) (ht : T.Nontrivial) (x y : ι) :
    Pair T x y := by
  have halt := h.alternating ht
  obtain ⟨S, U, a, j, hu, hj, _, rfl⟩ := h.last ht
  obtain ⟨hjS, hja⟩ := Finset.mem_inter.mp (show j ∈ S ∩ a.p.support by rw [hj]; simp)
  obtain ⟨b, hb, hjb⟩ := hu.cover hjS
  have hmiss : b.p j ∉ a.p.support := by
    intro h'
    have he := Finset.mem_inter.mpr
      ⟨hu.support_subset hb (Perm.apply_mem_support.mpr hjb), h'⟩
    rw [hj, Finset.mem_singleton] at he
    exact Perm.mem_support.mp hjb he
  have ha : a ∈ insert a U := .inl rfl
  have aux (i : ι) : Pair (insert a U) j i := by
    by_cases hi : i ∈ a.p.support
    · exact (cross halt ha hja hmiss).trans (cross halt ha hi hmiss).symm
    · exact cross halt ha hja hi
  exact (aux x).symm.trans (aux y)

/-- Products of diagonal rows are available as diagonal words. -/
theorem Reach.diagonal_prod (f : ι → ι → ℂˣ) (hf : ∀ x, Reach T 1 (f x)) (S : Finset ι) :
    Reach T 1 (fun i ↦ ∏ x ∈ S, f x i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .one
  | insert x S hx ih =>
    simpa only [Finset.prod_insert hx, one_mul, Perm.one_apply] using (hf x).mul ih

private theorem sign_cases {u : ℂˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have h' := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff] at h'
  exact h'.imp Units.ext Units.ext

private theorem even_kernel (h : Tree Finset.univ T) (ht : T.Nontrivial)
    (hs : ∀ i, s i ^ 2 = 1) (he : ∏ i, s i = 1) : Reach T 1 s := by
  obtain ⟨a, _⟩ := ht.nonempty
  obtain ⟨j, _⟩ := a.cycle
  let f (x i : ι) := (if i = x then s x else 1) * (if i = j then s x else 1)
  have hf (x : ι) : Reach T 1 (f x) := by
    rcases sign_cases (hs x) with hx | hx
    · simp only [f, hx, ite_self, one_mul]; exact .one
    · simpa only [f, hx, Pair, mark] using pairs h ht x j
  have e : (fun i ↦ ∏ x, f x i) = s := by
    funext i
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
    by_cases hi : i = j <;> simp [hi, he]
  exact e ▸ Reach.diagonal_prod f hf Finset.univ

/-- The identity fibre consists of sign masks. They are arbitrary with an odd cycle,
and otherwise have even support, equivalently product one. -/
theorem Tree.kernel (h : Tree Finset.univ T) (ht : T.Nontrivial) (v : ι → ℂˣ) :
    Reach T 1 v ↔ (∀ i, v i ^ 2 = 1) ∧ (oddTurn T ∨ ∏ i, v i = 1) := by
  constructor
  · intro hv
    obtain ⟨d, hd⟩ := h.frame
    refine ⟨fun i ↦ ?_, or_iff_not_imp_left.mpr fun hn ↦ by simpa using hv.product hn⟩
    have hi := hv.frame hd i
    rwa [mul_pow, Perm.one_apply, mul_eq_right] at hi
  · rintro ⟨hs, ho⟩
    rcases sign_cases (u := ∏ i, v i) (by rw [← Finset.prod_pow]; simp [hs]) with he | he
    · exact even_kernel h ht hs he
    have hn : (-1 : ℂˣ) ≠ 1 := fun h ↦
      (show (-1 : ℂ) ≠ 1 by norm_num) (congrArg Units.val h)
    obtain ⟨a, ha, hodd⟩ := ho.resolve_right (he ▸ hn)
    let u (i : ι) : ℂˣ := if i ∈ a.p.support then -1 else 1
    have hu : Reach T 1 u := Turn.full ha
    have hp : ∏ i, u i = -1 := by
      simp only [u, ← Finset.prod_filter, Finset.prod_const, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hodd.neg_one_pow]
    have hm : Reach T 1 (fun i ↦ v i / u i) := by
      apply even_kernel h ht
      · intro i
        by_cases hi : i ∈ a.p.support <;> simp [-Perm.mem_support, div_pow, u, hi, hs]
      · rw [Finset.prod_div_distrib, hp, he, div_self']
    simpa using hm.mul hu

/-- Complete word fibre over every permutation, with the phase recorded before the step. -/
theorem Tree.fibre (h : Tree Finset.univ T) (ht : T.Nontrivial)
    {d : ι → ℂˣ} (hd : Frame T d) (q : Perm ι) (v : ι → ℂˣ) :
    Reach T q v ↔ q ∈ position T ∧ (∀ i, (v i * d i) ^ 2 = d (q i) ^ 2) ∧
      (oddTurn T ∨ ∏ i, v i = signature q) := by
  constructor
  · intro hv
    exact ⟨⟨_, hv⟩, hv.frame hd, or_iff_not_imp_left.mpr hv.product⟩
  · rintro ⟨⟨u, hu⟩, hframe, hprod⟩
    have hm : Reach T 1 (fun i ↦ v i / u i) := by
      rw [h.kernel ht]
      constructor
      · intro i
        rw [div_pow, div_eq_one]
        have hi := (hframe i).trans (hu.frame hd i).symm
        rw [mul_pow, mul_pow, mul_left_inj] at hi
        exact hi
      · refine or_iff_not_imp_left.mpr fun hn ↦ ?_
        rw [Finset.prod_div_distrib, hprod.resolve_left hn, hu.product hn, div_self']
    simpa using hu.mul hm

end TDCSG.Physics.SpinSection

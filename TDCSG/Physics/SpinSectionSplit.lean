/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinSectionFibre

/-! # Compatible spin lifts on a tree and after adding cycles -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)} {S : Finset ι} {a : Turn ι} {p : Perm ι} {s : ι → ℂˣ}

variable {U : Set (Turn ι)}

/-- In even degree, the obstruction needs no frame or fibre completeness. -/
theorem not_splits (hpos : ∀ p, p ∈ position T) (he : Even (Fintype.card ι))
    (hn : ¬ oddTurn T) {x y : ι} (hxy : x ≠ y) : ¬ Splits T := by
  rintro ⟨f, hmem, hf⟩
  let g (p : Perm ι) : position T := ⟨p, hpos p⟩
  have ht := prod_swap hxy he (fun p ↦ f (g p)) (fun p q ↦ hf (g p) (g q))
  have hs : ∏ i, f (g (swap x y)) i = signature (swap x y) :=
    (hmem (g (swap x y))).product hn
  rw [ht, signature_neg (Perm.sign_swap hxy)] at hs
  exact (show (1 : ℂ) ≠ -1 by norm_num) (congrArg Units.val hs)

private theorem odd_correction (h : Tree Finset.univ U) (hu : U.Nontrivial) (hs : U ⊆ T)
    {d : ι → ℂˣ} (hd : Frame U d) (hp : p ∈ position U) (ho : oddTurn T) :
    Reach T p (fun i ↦ d (p i) / d i) := by
  let f (i : ι) := d (p i) / d i
  have hf : ∏ i, f i = 1 := by
    simp only [f, Finset.prod_div_distrib, Equiv.prod_comp p d, div_self']
  rcases Int.units_eq_one_or (Perm.sign p) with he | he
  · refine Reach.mono ((h.fibre hu hd p f).mpr ⟨hp, ?_, .inr ?_⟩) hs
    · simp [f]
    · simp [hf, signature, he]
  obtain ⟨a, ha, haodd⟩ := ho
  let v (i : ι) : ℂˣ := if i ∈ a.p.support then -1 else 1
  have hv : Reach T 1 v := Turn.full ha
  have hprod : ∏ i, v i = -1 := by
    simp only [v, ← Finset.prod_filter, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, haodd.neg_one_pow]
  have hm : Reach U p (fun i ↦ f i / v i) := by
    refine (h.fibre hu hd _ _).mpr ⟨hp, fun i ↦ ?_, .inr ?_⟩
    · by_cases hi : i ∈ a.p.support <;> simp [-Perm.mem_support, f, v, hi, mul_pow, div_pow]
    · rw [Finset.prod_div_distrib, hf, hprod, signature_neg he]
      simp
  simpa [f] using (hm.mono hs).mul hv

/-- Extra cycles may close loops and destroy the frame. If they preserve the
position group the section criterion still holds, testing odd length on *all* cycles. -/
theorem Tree.extension (h : Tree Finset.univ U) (hu : U.Nontrivial) (hs : U ⊆ T)
    (hp : position T ≤ position U) :
    Splits T ↔ oddTurn T ∨ Odd (Fintype.card ι) := by
  constructor
  · intro hl
    by_contra! hn
    obtain ⟨a, ha⟩ := hu.nonempty
    obtain ⟨x, hx, _⟩ := a.cycle
    have he : Even a.p.support.card :=
      Nat.not_odd_iff_even.mp fun ho ↦ hn.1 ⟨_, hs ha, ho⟩
    have hpos (q : Perm ι) : q ∈ position T :=
      position_mono hs ((h.positions hu q).mpr (.inr ⟨_, ha, he⟩))
    exact not_splits hpos hn.2 hn.1 hx hl
  · intro ho
    obtain ⟨d, hd⟩ := h.frame
    rcases ho with ho | ⟨k, hk⟩
    · refine ⟨fun p i ↦ d (p.val i) / d i,
        fun p ↦ odd_correction h hu hs hd (hp p.property) ho, ?_⟩
      intro p q i
      simp [Subgroup.smul_def, Perm.smul_def]
    · refine ⟨fun p i ↦ signature p.val * (d (p.val i) / d i), fun p ↦ ?_, ?_⟩
      · refine Reach.mono ((h.fibre hu hd p.val _).mpr ⟨hp p.property, ?_, .inr ?_⟩) hs
        · intro i
          rw [mul_assoc, div_mul_cancel, mul_pow, signature_sq, one_mul]
        · rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Equiv.prod_comp p.val d,
            div_self', mul_one, Finset.prod_const, Finset.card_univ, hk, pow_succ, pow_mul,
            signature_sq, one_pow, one_mul]
      · intro p q i
        simp only [Subgroup.smul_def, Perm.smul_def, Subgroup.coe_mul, Perm.mul_apply, map_mul]
        rw [mul_mul_mul_comm (signature p.val) _ (signature q.val), div_mul_div_cancel]

/-- An even cycle in the spanning tree already gives every permutation.
Further cycles may have any overlaps with it. -/
theorem Tree.spanning (h : Tree Finset.univ U) (hu : U.Nontrivial)
    (hs : U ⊆ T) (he : ∃ b ∈ U, Even b.p.support.card) :
    Splits T ↔ oddTurn T ∨ Odd (Fintype.card ι) :=
  h.extension hu hs fun q _ ↦ (h.positions hu q).mpr (.inr he)

/-- The splitting criterion for at least two full cycles with single attachments. -/
theorem Tree.splits_iff (h : Tree Finset.univ T) (ht : T.Nontrivial) :
    Splits T ↔ oddTurn T ∨ Odd (Fintype.card ι) :=
  h.extension ht (Set.Subset.refl _) le_rfl

end TDCSG.Physics.SpinSection

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PairedLoss
import Mathlib.Tactic

/-! # Rank bounds for diagonal orbits in a reflected loss table -/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.PairedLoss

open LossCirculation (lossBranch)

variable {X Y E I P D : Type*} [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
  [Fintype P] [Fintype D] [DecidableEq I] [DecidableEq Y]

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D] [DecidableEq I]
  [DecidableEq Y] in
/-- Each signed sum has rank at most one per one-sided pair and one per
diagonal orbit covered by the representative set. -/
theorem rank_add_smul_le_of_orbit_cover [Finite Y] [DecidableEq E]
    (lost : Bool → X → E) (kept : Bool → X → Y) (e : E)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ r x, lost (!r) (R x) = lost r x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (reps : Finset X)
    (cover : ∀ x, lost false x = e → lost true x = e → x ∈ reps ∨ R x ∈ reps)
    (t : ℂ) (ht : t * t = 1) :
    (lossBranch (lost false) (kept false) e +
      t • lossBranch (lost true) (kept true) e).rank ≤ (oneSide lost e).card + reps.card := by
  classical
  let F := lossBranch (lost false) (kept false) e
  let G := lossBranch (lost true) (kept true) e
  let B := F + t • G
  let s := oneSide lost e ∪ reps
  have hG (x : X) (y : Y) : G y (R x) = F y x := by
    simp [G, F, lossBranch, show lost true (R x) = lost false x from transpose false x, reflect]
  have hF (x : X) (y : Y) : F y (R x) = G y x := by
    simpa only [hR x] using (hG (R x) y).symm
  have hcol (x : X) : B.col (R x) = t • B.col x := by
    funext y
    simp only [B, Matrix.col_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, hG, hF]
    linear_combination -G y x * ht
  let N := B.submatrix id (fun z : s ↦ z.val)
  have hmem (x : X) (hx : x ∈ s) : B.col x ∈ Submodule.span ℂ (Set.range N.col) :=
    Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hmem_reflected (x : X) (hx : R x ∈ s) :
      B.col x ∈ Submodule.span ℂ (Set.range N.col) := by
    rw [← hR x, hcol]
    exact Submodule.smul_mem _ _ (hmem (R x) hx)
  have hspan : Submodule.span ℂ (Set.range B.col) ≤ Submodule.span ℂ (Set.range N.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    by_cases hf : lost false x = e <;> by_cases hg : lost true x = e
    · rcases cover x hf hg with hx | hx
      · exact hmem x (Finset.mem_union_right _ hx)
      · exact hmem_reflected x (Finset.mem_union_right _ hx)
    · exact hmem x (Finset.mem_union_left _ (by simp [oneSide, hf, hg]))
    · apply hmem_reflected
      refine Finset.mem_union_left _ ?_
      simp only [oneSide, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨transpose true x ▸ hg, transpose false x ▸ hf⟩
    · have hz : B.col x = 0 := by
        funext y
        simp [B, F, G, lossBranch, hf, hg]
      rw [hz]
      exact Submodule.zero_mem _
  change B.rank ≤ _
  calc
    B.rank ≤ N.rank := by
      rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
      exact Submodule.finrank_mono hspan
    _ ≤ s.card := by simpa using Matrix.rank_le_card_width N
    _ ≤ _ := Finset.card_union_le ..

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D] [DecidableEq I]
  [DecidableEq Y] in
private theorem row_eq_zero {J : Type*} (lost : X → E) (kept : X → Y)
    (split : Function.Injective fun x ↦ (lost x, kept x)) (A : Matrix X J ℂ) (x : X)
    (h : lossBranch lost kept (lost x) * A = 0) (j : J) : A x j = 0 := by
  classical
  have hx := congrArg (fun M : Matrix Y J ℂ ↦ M (kept x) j) h
  rw [Matrix.mul_apply, Finset.sum_eq_single x] at hx
  · simpa [lossBranch] using hx
  · intro t _ ht
    have hne : ¬ (lost t = lost x ∧ kept t = kept x) :=
      fun he ↦ ht (split (Prod.ext he.1 he.2))
    simp [lossBranch, hne]
  · simp
/-- Above both diagonal orbit bounds (with the smaller one increased by the
one-sided count), neither erased label can carry an exact code. -/
theorem card_le_of_binary_orbit_covers
    (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ r x, lost (!r) (R x) = lost r x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (split : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x))
    (reps : Bool → Finset X)
    (cover : ∀ e x, lost false x = e → lost true x = e → x ∈ reps e ∨ R x ∈ reps e)
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (exact : CrossCell.Exact lost kept a encode decode) :
    Fintype.card I ≤ max ((oneSide lost false).card + (reps false).card) (reps true).card ∧
    Fintype.card I ≤ max ((oneSide lost true).card + (reps true).card) (reps false).card := by
  classical
  suffices h : ∀ e : Bool, Fintype.card I ≤
      max ((oneSide lost e).card + (reps e).card) (reps (!e)).card from ⟨h false, h true⟩
  intro e
  by_contra! hbound
  have rank_e (p : P) (t : ℂ) (ht : t * t = 1) :
      ((lossBranch (lost false) (kept false) e +
        t • lossBranch (lost true) (kept true) e) * encode p).rank < Fintype.card I :=
    (Matrix.rank_mul_le_left _ _).trans_lt <|
      (rank_add_smul_le_of_orbit_cover lost kept e R hR transpose reflect (reps e) (cover e) t ht)
        |>.trans_lt ((le_max_left ..).trans_lt hbound)
  have hzero_e (p : P) := pair_mul_eq_zero_of_rank_lt lost kept a ha encode decode complete
    exact e e p (by simpa using rank_e p 1 (by norm_num))
    (by simpa [sub_eq_add_neg] using rank_e p (-1) (by norm_num))
  have hz : ∀ p r, lossBranch (lost r) (kept r) e * encode p = 0 := by
    intro p r
    cases r
    · exact (hzero_e p).1
    · exact (hzero_e p).2
  let s := otherRows lost e
  -- Only the opposite diagonal can contribute to the surviving encode.
  have hne (b : Bool) : b ≠ e ↔ b = !e := by cases b <;> cases e <;> decide
  have hs_iff (x : X) :
      x ∈ s ↔ lost false x = !e ∧ lost true x = !e := by simp [s, otherRows, hne]
  have hs : Supported s encode := by
    intro p x hx i
    have : ¬ (lost false x = !e ∧ lost true x = !e) := fun h ↦ hx ((hs_iff _).mpr h)
    rw [not_and_or] at this
    rcases this with h | h
    · have hx' : lost false x = e := by
        by_contra hn
        exact h ((hne _).mp hn)
      exact row_eq_zero (lost false) (kept false) (split false) (encode p) x
        (hx'.symm ▸ hz p false) i
    · have hx' : lost true x = e := by
        by_contra hn
        exact h ((hne _).mp hn)
      exact row_eq_zero (lost true) (kept true) (split true) (encode p) x
        (hx'.symm ▸ hz p true) i
  let lost' (r : Bool) (x : s) := lost r x
  let kept' (r : Bool) (x : s) := kept r x
  let encode' (p : P) := (encode p).submatrix (fun x : s ↦ x.val) id
  let R' (x : s) : s := ⟨R x, (hs_iff _).mpr
    ⟨by simpa using (transpose true x).trans ((hs_iff _).mp x.property).2,
      by simpa using (transpose false x).trans ((hs_iff _).mp x.property).1⟩⟩
  have hexact : CrossCell.Exact lost' kept' a encode' decode :=
    exact_restrict lost kept a encode decode exact s hs
  have hl (r : Bool) (x : s) : lost' r x = !e := by
    cases r
    · exact ((hs_iff _).mp x.property).1
    · exact ((hs_iff _).mp x.property).2
  have hside : oneSide lost' (!e) = ∅ := by
    ext x
    simp [oneSide, hl]
  let reps' := (reps (!e)).subtype (· ∈ s)
  have hreps : reps'.card ≤ (reps (!e)).card := by
    rw [Finset.card_subtype]
    exact Finset.card_filter_le ..
  have hcover (x : s) (_ : lost' false x = !e) (_ : lost' true x = !e) :
      x ∈ reps' ∨ R' x ∈ reps' := by
    simpa only [reps', Finset.mem_subtype] using cover (!e) x (hl false x) (hl true x)
  have hrank (p : P) (t : ℂ) (ht : t * t = 1) :
      ((lossBranch (lost' false) (kept' false) (!e) +
        t • lossBranch (lost' true) (kept' true) (!e)) * encode' p).rank < Fintype.card I := by
    refine (Matrix.rank_mul_le_left _ _).trans_lt ?_
    have hR' : Function.Involutive R' := fun x ↦ Subtype.ext (hR x)
    have hle := rank_add_smul_le_of_orbit_cover lost' kept' (!e) R' hR'
      (fun r x ↦ transpose r x) (fun x ↦ reflect x) reps' hcover t ht
    rw [hside, Finset.card_empty, zero_add] at hle
    exact (hle.trans hreps).trans_lt ((le_max_right ..).trans_lt hbound)
  have hs0 : Supported (∅ : Finset s) encode' := by
    intro p x _ i
    obtain ⟨hf, _⟩ := pair_mul_eq_zero_of_rank_lt lost' kept' a ha encode' decode complete
      hexact (!e) (!e) p (by simpa using hrank p 1 (by norm_num))
      (by simpa [sub_eq_add_neg] using hrank p (-1) (by norm_num))
    exact row_eq_zero (lost' false) (kept' false)
      (fun _ _ h ↦ Subtype.ext (split false h)) (encode' p) x ((hl false x).symm ▸ hf) i
  have h := card_le_of_supported lost' kept' a encode' decode hexact _ hs0
  simp at h
  omega

end TDCSG.Physics.PairedLoss

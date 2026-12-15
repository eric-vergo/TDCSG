/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.CrossCell
import Mathlib.Tactic

/-!
# Rank certificates for reflected loss channels

Exact decoding forces every linear combination of loss branches to have zero
compression or full logical rank. Iterative peeling and reflected columns
give finite certificates for a smaller surviving encoder support.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.PairedLoss

open LossCirculation (lossBranch)

variable {X Y E I P D : Type*}
variable [Fintype X] [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D]
variable [DecidableEq I] [DecidableEq Y]

omit [Fintype X] [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D]
  [DecidableEq I] [DecidableEq Y] in
/-- A matrix family is supported on the given physical rows. -/
def Supported (s : Finset X) (encode : P → Matrix X I ℂ) : Prop :=
  ∀ p x, x ∉ s → ∀ i, encode p x i = 0

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D]
  [DecidableEq I] [DecidableEq Y] in
/-- The rows of a given erased fibre that are still present. -/
def fibre [DecidableEq E] (lost : Bool → X → E) (s : Finset X) (r : Bool) (e : E) : Finset X :=
  s.filter fun x ↦ lost r x = e

omit [Fintype X] [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D]
  [DecidableEq I] [DecidableEq Y] in
@[simp] theorem mem_fibre [DecidableEq E] (lost : Bool → X → E) (s : Finset X) (r : Bool) (e : E)
    (x : X) : x ∈ fibre lost s r e ↔ x ∈ s ∧ lost r x = e := by
  classical
  simp [fibre]

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D]
  [DecidableEq I] [DecidableEq Y] in
/-- One round removes every row with an active erased fibre of size at most the bound. -/
def peel [DecidableEq E] (lost : Bool → X → E) (bound : ℕ) (s : Finset X) : Finset X :=
  s.filter fun x ↦ bound < (fibre lost s false (lost false x)).card ∧
    bound < (fibre lost s true (lost true x)).card

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D]
  [DecidableEq I] [DecidableEq Y] in
/-- The support certificate after a prescribed number of peeling rounds. -/
def core [DecidableEq E] (lost : Bool → X → E) (bound : ℕ) : ℕ → Finset X
  | 0 => Finset.univ
  | n + 1 => peel lost bound (core lost bound n)

omit [Fintype I] [DecidableEq Y] in
private theorem branch_scalar (lost : Bool → X → E) (kept : Bool → X → Y)
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (h : CrossCell.Exact lost kept a encode decode) (d : D) (r : Bool) (e : E) (p : P) :
    ∃ c : ℂ, decode d * (lossBranch (lost r) (kept r) e * encode p) = c • 1 := by
  obtain ⟨c, hc⟩ := LossCirculation.branch_scalar_of_identity _ h (d, (r, e), p)
  change decode d * (a r • lossBranch (lost r) (kept r) e) * encode p =
    Matrix.diagonal (fun _ ↦ c) at hc
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.smul_one_eq_diagonal] at hc
  refine ⟨(a r)⁻¹ * c, ?_⟩
  rw [← inv_smul_smul₀ (ha r) (decode d * (lossBranch (lost r) (kept r) e * encode p)),
    hc, smul_smul]

omit [Fintype X] [Fintype E] [Fintype P] in
private theorem eq_zero_of_scalar_of_rank_lt (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (B : Matrix Y I ℂ) (hB : B.rank < Fintype.card I)
    (scalar : ∀ d, ∃ c : ℂ, decode d * B = c • 1) : B = 0 := by
  have hzero (d : D) : decode d * B = 0 := by
    obtain ⟨c, hc⟩ := scalar d
    by_cases h : c = 0
    · simp [hc, h]
    · have hr := Matrix.rank_mul_le_right (decode d) B
      rw [hc, Matrix.smul_one_eq_diagonal, Matrix.rank_diagonal] at hr
      have : Fintype.card I ≤ B.rank := by simpa [h] using hr
      exact (hB.not_ge this).elim
  calc
    B = (∑ d, (decode d)ᴴ * decode d) * B := by rw [complete, Matrix.one_mul]
    _ = ∑ d, (decode d)ᴴ * (decode d * B) := by simp [Matrix.sum_mul, Matrix.mul_assoc]
    _ = 0 := by simp [hzero]

/-- If both signed combinations of two erased branches have small rank on
an encoder branch, both erased branches vanish there. -/
theorem pair_mul_eq_zero_of_rank_lt (lost : Bool → X → E) (kept : Bool → X → Y)
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (h : CrossCell.Exact lost kept a encode decode) (f g : E) (p : P) :
    let F := lossBranch (lost false) (kept false) f
    let G := lossBranch (lost true) (kept true) g
    ((F + G) * encode p).rank < Fintype.card I →
    ((F - G) * encode p).rank < Fintype.card I →
    F * encode p = 0 ∧ G * encode p = 0 := by
  dsimp only
  set F := lossBranch (lost false) (kept false) f
  set G := lossBranch (lost true) (kept true) g
  intro hAdd hSub
  have hcomb (t : ℂ) (hrank : ((F + t • G) * encode p).rank < Fintype.card I) :
      (F + t • G) * encode p = 0 := by
    apply eq_zero_of_scalar_of_rank_lt decode complete _ hrank
    intro d
    obtain ⟨c, hc⟩ := branch_scalar lost kept a ha encode decode h d false f p
    obtain ⟨b, hb⟩ := branch_scalar lost kept a ha encode decode h d true g p
    refine ⟨c + t * b, ?_⟩
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, hc, hb,
      add_smul, smul_smul]
  have hadd := hcomb 1 (by simpa using hAdd)
  have hsub := hcomb (-1) (by simpa [sub_eq_add_neg] using hSub)
  rw [one_smul, Matrix.add_mul] at hadd
  rw [neg_smul, one_smul, ← sub_eq_add_neg, Matrix.sub_mul, sub_eq_zero] at hsub
  rw [← hsub, ← two_smul ℂ] at hadd
  have hF := (smul_eq_zero.mp hadd).resolve_left (by norm_num)
  exact ⟨hF, hsub.symm.trans hF⟩

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D]
  [DecidableEq I] [DecidableEq Y] in
private theorem mul_eq_submatrix_mul {J : Type*} (N : Matrix Y X ℂ) (A : Matrix X J ℂ)
    (s : Finset X) (hz : ∀ x ∉ s, ∀ y j, N y x * A x j = 0) :
    N * A = N.submatrix id (fun x : s ↦ x.val) * A.submatrix Subtype.val id := by
  classical
  ext y j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort s (fun x ↦ N y x * A x j)]
  exact Finset.sum_subset (Finset.subset_univ s) (fun x _ hx ↦ hz x hx y j) |>.symm

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D]
  [DecidableEq I] [DecidableEq Y] in
private theorem row_eq_zero_of_branch_mul_eq_zero {J : Type*} (lost : X → E) (kept : X → Y)
    (split : Function.Injective fun x ↦ (lost x, kept x)) (A : Matrix X J ℂ) (x : X)
    (h : lossBranch lost kept (lost x) * A = 0) (j : J) : A x j = 0 := by
  classical
  have hx := congrFun (congrFun h (kept x)) j
  change (lossBranch lost kept (lost x) * A) (kept x) j = 0 at hx
  rw [Matrix.mul_apply, Finset.sum_eq_single x] at hx
  · simpa [lossBranch] using hx
  · intro t _ ht
    have hne : ¬ (lost t = lost x ∧ kept t = kept x) :=
      fun he ↦ ht (split (Prod.ext he.1 he.2))
    simp [lossBranch, hne]
  · simp

/-- Every peeling round preserves the support of every branch of an exact
encoder whose logical dimension exceeds the bound. -/
theorem supported_core [DecidableEq E] (lost : Bool → X → E) (kept : Bool → X → Y)
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (split : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x))
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (h : CrossCell.Exact lost kept a encode decode) {bound : ℕ}
    (hbound : bound < Fintype.card I) (n : ℕ) :
    Supported (core lost bound n) encode := by
  classical
  induction n with
  | zero => simp [Supported, core]
  | succ n ih =>
    intro p x hx i
    by_cases hxs : x ∈ core lost bound n
    · simp only [core, peel, Finset.mem_filter, hxs, true_and, not_and_or, not_lt] at hx
      have hsmall : ∃ r, (fibre lost (core lost bound n) r (lost r x)).card ≤ bound :=
        hx.elim (fun hr ↦ ⟨false, hr⟩) (fun hr ↦ ⟨true, hr⟩)
      obtain ⟨r, hr⟩ := hsmall
      let N := lossBranch (lost r) (kept r) (lost r x)
      have hfactor := mul_eq_submatrix_mul N (encode p)
        (fibre lost (core lost bound n) r (lost r x)) (by
          intro t ht y j
          by_cases hts : t ∈ core lost bound n
          · have hne : lost r t ≠ lost r x := fun ht' ↦ ht ((mem_fibre ..).mpr ⟨hts, ht'⟩)
            simp [N, lossBranch, hne]
          · simp [ih p t hts])
      have hrank : (N * encode p).rank < Fintype.card I := by
        rw [hfactor]
        refine ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)).trans_lt ?_
        rw [Fintype.card_coe]
        exact hr.trans_lt hbound
      have hzero := eq_zero_of_scalar_of_rank_lt decode complete _ hrank
        (fun d ↦ branch_scalar lost kept a ha encode decode h d r (lost r x) p)
      exact row_eq_zero_of_branch_mul_eq_zero (lost r) (kept r) (split r) (encode p) x hzero i
    · exact ih p x hxs i

omit [Fintype I] [DecidableEq Y] in
/-- Restriction to an encoder's support preserves exactness on the same receiver. -/
theorem exact_restrict (lost : Bool → X → E) (kept : Bool → X → Y)
    (a : Bool → ℂ) (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (h : CrossCell.Exact lost kept a encode decode) (s : Finset X)
    (hs : Supported s encode) :
    CrossCell.Exact (fun r (x : s) ↦ lost r x) (fun r (x : s) ↦ kept r x) a
      (fun p ↦ (encode p).submatrix Subtype.val id) decode := by
  have hmul (p : P) (r : Bool) (e : E) :
      lossBranch (lost r) (kept r) e * encode p =
        lossBranch (fun x : s ↦ lost r x) (fun x : s ↦ kept r x) e *
          (encode p).submatrix Subtype.val id := by
    exact mul_eq_submatrix_mul _ _ s (fun x hx y j ↦ by simp [hs p x hx j])
  simpa only [CrossCell.Exact, Matrix.mul_assoc, Matrix.smul_mul, hmul] using h

omit [DecidableEq Y] in
/-- Every support of an exact encoder has at least the logical dimension. -/
theorem card_le_of_supported (lost : Bool → X → E) (kept : Bool → X → Y)
    (a : Bool → ℂ) (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (h : CrossCell.Exact lost kept a encode decode) (s : Finset X)
    (hs : Supported s encode) : Fintype.card I ≤ s.card := by
  classical
  by_contra! hr
  let T (b : D × (Bool × E) × P) :=
    decode b.1 * (a b.2.1.1 • lossBranch (lost b.2.1.1) (kept b.2.1.1) b.2.1.2) *
      encode b.2.2
  have hzero (b : D × (Bool × E) × P) : T b = 0 := by
    obtain ⟨c, hc⟩ := LossCirculation.branch_scalar_of_identity T h b
    by_cases hcz : c = 0
    · simp [hc, hcz]
    · have hA : (encode b.2.2).rank ≤ s.card :=
        Matrix.rank_le_card_of_support_subset _ _ (fun x hx ↦ by
          by_contra hxs
          apply hx
          funext i
          exact hs b.2.2 x hxs i)
      have hT : (T b).rank ≤ s.card := (Matrix.rank_mul_le_right _ _).trans hA
      rw [hc, Matrix.rank_diagonal] at hT
      exact (hr.not_ge (by simpa [hcz] using hT)).elim
  have := Fintype.card_pos_iff.mp (Nat.zero_le s.card |>.trans_lt hr)
  let i := Classical.arbitrary I
  have hi : ∑ b, T b i i * conj (T b i i) = 1 := by
    simpa only [eq_self, and_self, ite_true] using h i i i i
  simp [hzero] at hi

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D] [DecidableEq I] [DecidableEq Y] in
/-- The indicated loss on the false route alone. -/
def oneSide [DecidableEq E] (lost : Bool → X → E) (e : E) : Finset X :=
  Finset.univ.filter fun x ↦ lost false x = e ∧ lost true x ≠ e

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D] [DecidableEq I] [DecidableEq Y] in
/-- Rows avoiding the indicated loss on both routes. -/
def otherRows [DecidableEq E] (lost : Bool → X → E) (e : E) : Finset X :=
  Finset.univ.filter fun x ↦ lost false x ≠ e ∧ lost true x ≠ e

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D] [DecidableEq I] [DecidableEq Y] in
private theorem rank_le_card_of_column_representatives [Finite Y] (M : Matrix Y X ℂ) (s : Finset X)
    (h : ∀ x, M.col x = 0 ∨ ∃ j : s, ∃ c : ℂ, M.col x = c • M.col j) :
    M.rank ≤ s.card := by
  classical
  let N := M.submatrix id (fun j : s ↦ j.val)
  have hspan : Submodule.span ℂ (Set.range M.col) ≤ Submodule.span ℂ (Set.range N.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rcases h x with hzero | ⟨j, c, hc⟩
    · rw [hzero]
      exact Submodule.zero_mem _
    · rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono hspan).trans ?_
  rw [← Matrix.rank_eq_finrank_span_cols, ← Fintype.card_coe]
  exact Matrix.rank_le_card_width N

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D] [DecidableEq I] [DecidableEq Y] in
/-- Every column of a signed sum is generated by one column from each
one-sided reflected pair and at most one column from the two-sided cell. -/
theorem rank_add_smul_le_of_reflection [Finite Y] [DecidableEq E]
    (lost : Bool → X → E) (kept : Bool → X → Y) (e : E)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ r x, lost (!r) (R x) = lost r x)
    (reflect : ∀ x, kept true (R x) = kept false x) (u : X)
    (pair : ∀ x, lost false x = e → lost true x = e → x = u ∨ x = R u)
    (t : ℂ) (ht : t * t = 1) :
    (lossBranch (lost false) (kept false) e +
      t • lossBranch (lost true) (kept true) e).rank ≤ (oneSide lost e).card + 1 := by
  classical
  let F := lossBranch (lost false) (kept false) e
  let G := lossBranch (lost true) (kept true) e
  let B := F + t • G
  let s := insert u (oneSide lost e)
  have hG (x : X) (y : Y) : G y (R x) = F y x := by
    simp [G, F, lossBranch, show lost true (R x) = lost false x from transpose false x, reflect]
  have hF (x : X) (y : Y) : F y (R x) = G y x := by
    simpa only [hR x] using (hG (R x) y).symm
  have hcol (x : X) : B.col (R x) = t • B.col x := by
    funext y
    simp only [B, Matrix.col_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, hG, hF]
    linear_combination -G y x * ht
  have hrepr (x : X) (hx : x ∈ s) :
      ∃ j : s, ∃ c : ℂ, B.col x = c • B.col j := ⟨⟨x, hx⟩, 1, by simp⟩
  change B.rank ≤ _
  refine (rank_le_card_of_column_representatives B s ?_).trans (Finset.card_insert_le _ _)
  intro x
  by_cases hf : lost false x = e <;> by_cases hg : lost true x = e
  · right
    have hu : u ∈ s := Finset.mem_insert_self ..
    rcases pair x hf hg with he | he
    · exact he ▸ hrepr u hu
    · exact he ▸ ⟨⟨u, hu⟩, t, hcol u⟩
  · exact Or.inr (hrepr x (Finset.mem_insert_of_mem (by simp [oneSide, hf, hg])))
  · right
    have hmem : R x ∈ s := Finset.mem_insert_of_mem (by
      simp only [oneSide, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨transpose true x ▸ hg, transpose false x ▸ hf⟩)
    exact ⟨⟨R x, hmem⟩, t, by simpa only [hR x] using hcol (R x)⟩
  · left
    funext y
    simp [B, F, G, lossBranch, hf, hg]

/-- A two-row reflected loss cell and a bound on the one-sided cell force
all exact encoders above that bound to avoid the indicated loss. -/
theorem supported_of_reflection [DecidableEq E] (lost : Bool → X → E) (kept : Bool → X → Y)
    (e : E) (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ r x, lost (!r) (R x) = lost r x)
    (reflect : ∀ x, kept true (R x) = kept false x) (u : X)
    (pair : ∀ x, lost false x = e → lost true x = e → x = u ∨ x = R u)
    (hside : (oneSide lost e).card + 1 < Fintype.card I)
    (split : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x))
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (h : CrossCell.Exact lost kept a encode decode) :
    Supported (otherRows lost e) encode := by
  classical
  intro p x hx i
  let F := lossBranch (lost false) (kept false) e
  let G := lossBranch (lost true) (kept true) e
  have hrank (t : ℂ) (ht : t * t = 1) : ((F + t • G) * encode p).rank < Fintype.card I :=
    (Matrix.rank_mul_le_left _ _).trans_lt
      ((rank_add_smul_le_of_reflection lost kept e R hR transpose reflect u pair t ht).trans_lt
        hside)
  obtain ⟨hF, hG⟩ := pair_mul_eq_zero_of_rank_lt lost kept a ha encode decode complete h e e p
    (by simpa using hrank 1 (by norm_num))
    (by simpa [sub_eq_add_neg] using hrank (-1) (by norm_num))
  simp only [otherRows, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
    not_not] at hx
  rcases hx with hf | hg
  · rw [← hf] at hF
    exact row_eq_zero_of_branch_mul_eq_zero (lost false) (kept false) (split false)
      (encode p) x hF i
  · rw [← hg] at hG
    exact row_eq_zero_of_branch_mul_eq_zero (lost true) (kept true) (split true)
      (encode p) x hG i

/-- A finite pruning and reflection certificate bounds the logical dimension
of the full channel. The receiver and the decoder are kept throughout. -/
theorem card_le_of_core_reflection [DecidableEq E] (lost : Bool → X → E) (kept : Bool → X → Y)
    (e : E) (bound n : ℕ)
    (split : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x))
    (R : core lost bound n → core lost bound n) (hR : Function.Involutive R)
    (transpose : ∀ r x, lost (!r) (R x) = lost r x)
    (reflect : ∀ x, kept true (R x) = kept false x) (u : core lost bound n)
    (pair : ∀ x : core lost bound n, lost false x = e → lost true x = e → x = u ∨ x = R u)
    (hside : (oneSide (fun r (x : core lost bound n) ↦ lost r x) e).card + 1 ≤ bound)
    (hrest : (otherRows (fun r (x : core lost bound n) ↦ lost r x) e).card ≤ bound)
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (h : CrossCell.Exact lost kept a encode decode) :
    Fintype.card I ≤ bound := by
  by_contra! hbound
  let s := core lost bound n
  let lost' (r : Bool) (x : s) := lost r x
  let kept' (r : Bool) (x : s) := kept r x
  let encode' (p : P) := (encode p).submatrix (fun x : s ↦ x.val) id
  have hexact : CrossCell.Exact lost' kept' a encode' decode :=
    exact_restrict lost kept a encode decode h s
      (supported_core lost kept a ha split encode decode complete h hbound n)
  have hsplit (r : Bool) : Function.Injective fun x : s ↦ (lost' r x, kept' r x) :=
    fun _ _ h ↦ Subtype.ext (split r h)
  have hs := supported_of_reflection lost' kept' e R hR transpose reflect u pair
    (hside.trans_lt hbound) hsplit a ha encode' decode complete hexact
  exact hbound.not_ge ((card_le_of_supported lost' kept' a encode' decode hexact _ hs).trans hrest)

end TDCSG.Physics.PairedLoss

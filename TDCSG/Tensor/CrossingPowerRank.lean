/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.LaminarCrossing
public import TDCSG.Tensor.SpectralOperations

/-!
# Cut ranks for independent copies of the four-site crossing tensor
-/

@[expose] public section

open scoped BigOperators Kronecker

namespace TDCSG.Tensor.CrossingPower

open Laminar.CrossingExample (reading)

noncomputable section

/-- The four physical sites in the crossing example. -/
abbrev Site := Bool × Bool

/-- A word indexes either a summand or a choice of cut in each copy. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Multiply the coefficients on the independent labelled copies of the sites. -/
def tensorProduct {n : ℕ} (T : Fin n → (Site → Bool) → ℂ)
    (x : Fin n × Site → Bool) : ℂ :=
  ∏ i, T i (fun p ↦ x (i, p))

/-- A cut specified separately on each copy. -/
def copyCut {n : ℕ} (U : Fin n → Set Site) : Set (Fin n × Site) :=
  {p | p.2 ∈ U p.1}

/-- The cut word gives one of the two crossing cuts on each copy. -/
def mask {n : ℕ} (v : Word n) : Set (Fin n × Site) :=
  copyCut (fun i ↦ Laminar.CrossingExample.cut (v i))

/-- The same cut on every copy, as for a plane line through the physical sites. -/
def repeatedCut (n : ℕ) (c : Bool) : Set (Fin n × Site) :=
  mask (fun _ ↦ c)

/-- The independent copies of the target. -/
def target (n : ℕ) := tensorProduct (fun _ : Fin n ↦ Laminar.CrossingExample.target)

/-- A specified word of summands in the tensor expansion. -/
def term {n : ℕ} (w : Word n) := tensorProduct (fun i ↦ Laminar.CrossingExample.term (w i))

/-- The number of copies where the cut and summand use different choices. -/
def mismatches {n : ℕ} (w v : Word n) : ℕ :=
  (Finset.univ.filter fun i ↦ w i ≠ v i).card

/-- Expand the fixed two-term identity once in each independent copy. -/
theorem exact_sum (n : ℕ) : target n = ∑ w : Word n, term w := by
  funext x
  simp only [target, term, tensorProduct, Finset.sum_apply]
  calc
    _ = ∏ i : Fin n, ∑ b : Bool, Laminar.CrossingExample.term b (fun p ↦ x (i, p)) := by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [Finset.sum_apply] using congrFun Laminar.CrossingExample.exact_sum
        (fun p ↦ x (i, p))
    _ = _ := Fintype.prod_sum
      (fun i b ↦ Laminar.CrossingExample.term b (fun p ↦ x (i, p)))

private def sideCopies {n : ℕ} (U : Fin n → Set Site) :
    (∀ i, U i → Bool) ≃ (copyCut U → Bool) where
  toFun a p := a p.1.1 ⟨p.1.2, p.2⟩
  invFun a i p := a ⟨(i, p.1), p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sideCopiesCompl {n : ℕ} (U : Fin n → Set Site) :
    (∀ i, ↥(U i)ᶜ → Bool) ≃ (↥(copyCut U)ᶜ → Bool) where
  toFun a p := a p.1.1 ⟨p.1.2, p.2⟩
  invFun a i p := a ⟨(i, p.1), p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem rank_matrixProduct {n : ℕ} {X Y : Fin n → Type*}
    [∀ i, Finite (X i)] [∀ i, Fintype (Y i)] (A : ∀ i, Matrix (X i) (Y i) ℂ) :
    (Matrix.of fun (a : ∀ i, X i) (b : ∀ i, Y i) ↦ ∏ i, A i (a i) (b i)).rank =
      ∏ i, (A i).rank := by
  classical
  induction n with
  | zero =>
    have h : (Matrix.of fun (a : ∀ i, X i) (b : ∀ i, Y i) ↦ ∏ i, A i (a i) (b i)) =
        Matrix.of (fun _ _ ↦ (1 : ℂ)) := by ext a b; simp
    rw [h]
    let eX : Unit ≃ (∀ i, X i) := (Equiv.equivPUnit _).symm
    let eY : Unit ≃ (∀ i, Y i) := (Equiv.equivPUnit _).symm
    rw [← Matrix.rank_submatrix _ eX eY]
    have h' : (Matrix.of fun (_ : ∀ i, X i) (_ : ∀ i, Y i) ↦ (1 : ℂ)).submatrix eX eY = 1 := by
      ext ⟨⟩ ⟨⟩
      simp
    simp [h', Matrix.rank_one]
  | succ n ih =>
    rw [← Matrix.rank_submatrix _ (Fin.consEquiv X) (Fin.consEquiv Y), Fin.prod_univ_succ]
    let B := Matrix.of fun (a : ∀ i : Fin n, X i.succ) (b : ∀ i : Fin n, Y i.succ) ↦
      ∏ i : Fin n, A i.succ (a i) (b i)
    have h : (Matrix.of fun (a : ∀ i, X i) (b : ∀ i, Y i) ↦ ∏ i, A i (a i) (b i)).submatrix
        (Fin.consEquiv X) (Fin.consEquiv Y) = A 0 ⊗ₖ B := by
      ext a b
      simp [Fin.consEquiv_apply, B, Fin.prod_univ_succ, Matrix.kroneckerMap_apply]
    rw [h, rank_product, ih (fun i : Fin n ↦ A i.succ)]

open Classical in
/-- The actual flattening along a copywise cut has multiplicative rank. -/
theorem rank_tensorProduct {n : ℕ} (T : Fin n → (Site → Bool) → ℂ) (U : Fin n → Set Site) :
    reading (tensorProduct T) (copyCut U) = ∏ i, reading (T i) (U i) := by
  let : DecidableEq Site := fun x y ↦ Classical.propDecidable (x = y)
  let : DecidableEq (Fin n × Site) := fun x y ↦ Classical.propDecidable (x = y)
  unfold reading
  let A := flatten (tensorProduct T) (copyCut U)
  let B i := flatten (T i) (U i)
  have h : A.submatrix (sideCopies U) (sideCopiesCompl U) =
      Matrix.of (fun a b ↦ ∏ i, B i (a i) (b i)) := by
    ext a b
    simp only [A, B, Matrix.submatrix_apply, Matrix.of_apply, flatten, tensorProduct]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
  calc
    A.rank = (A.submatrix (sideCopies U) (sideCopiesCompl U)).rank :=
      (Matrix.rank_submatrix A (sideCopies U) (sideCopiesCompl U)).symm
    _ = _ := by rw [h, rank_matrixProduct B]

private def inCut (c : Bool) : Bool ≃ Laminar.CrossingExample.cut c where
  toFun b := ⟨(b, b && c), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.2.symm)

private def outCut (c : Bool) : Bool ≃ ↥(Laminar.CrossingExample.cut c)ᶜ where
  toFun b := ⟨(b, !(b && c)), by cases b <;> cases c <;> simp [Laminar.CrossingExample.cut]⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨b,d⟩,h⟩
    change d ≠ (b && c) at h
    apply Subtype.ext
    cases b <;> cases c <;> cases d <;> first | rfl | exact (h rfl).elim

private def switched (b : Bool) : (Bool → Bool) ≃ (Bool → Bool) where
  toFun x i := if b then x (!i) else !(x (!i))
  invFun x i := if b then x (!i) else !(x (!i))
  left_inv x := by funext i; cases b <;> simp
  right_inv x := by funext i; cases b <;> simp

open Classical in
private theorem single_rank_ne (b c : Bool) (h : b ≠ c) :
    reading (Laminar.CrossingExample.term b) (Laminar.CrossingExample.cut c) = 4 := by
  let : DecidableEq Site := fun x y ↦ Classical.propDecidable (x = y)
  let e : (Bool → Bool) ≃ (Laminar.CrossingExample.cut c → Bool) :=
    Equiv.arrowCongr (inCut c) (Equiv.refl _)
  let f : (Bool → Bool) ≃ (↥(Laminar.CrossingExample.cut c)ᶜ → Bool) :=
    (switched b).trans (Equiv.arrowCongr (outCut c) (Equiv.refl _))
  let d (x : Bool → Bool) : ℂ :=
    if b then 1 else Laminar.CrossingExample.pair false (x false) (!(x false)) *
      Laminar.CrossingExample.pair false (!(x true)) (x true)
  have hd (x : Bool → Bool) : d x ≠ 0 := by
    cases b <;> cases hx : x false <;> cases hy : x true <;>
      simp [d, Laminar.CrossingExample.pair, hx, hy]
  have hm : (flatten (Laminar.CrossingExample.term b)
      (Laminar.CrossingExample.cut c)).submatrix e f = Matrix.diagonal d := by
    ext x y
    change Laminar.CrossingExample.term b
      (merge (Laminar.CrossingExample.cut c) (e x) (f y)) = Matrix.diagonal d x y
    have he : x = y ↔ x false = y false ∧ x true = y true := by
      rw [funext_iff, Bool.forall_bool]
    cases b <;> cases c <;> try contradiction
    case false.true =>
      simp only [Laminar.CrossingExample.term, merge, Laminar.CrossingExample.cut,
        Bool.and_true, Set.mem_ofPred_eq, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_false]
      change Laminar.CrossingExample.pair false (x false) (!(y false)) *
        Laminar.CrossingExample.pair false (!(y true)) (x true) = Matrix.diagonal d x y
      cases hx : x false <;> cases hx' : x true <;>
        cases hy : y false <;> cases hy' : y true <;>
        simp [Laminar.CrossingExample.pair, Matrix.diagonal_apply, d, he, hx, hx', hy, hy']
    case true.false =>
      simp only [Laminar.CrossingExample.term, merge, Laminar.CrossingExample.cut,
        Bool.and_false, Set.mem_ofPred_eq, ↓reduceDIte, Bool.true_eq_false, Bool.not_true]
      change Laminar.CrossingExample.pair true (x false) (y false) *
        Laminar.CrossingExample.pair true (y true) (x true) = Matrix.diagonal d x y
      by_cases h₀ : x false = y false <;> by_cases h₁ : x true = y true <;>
        simp [Laminar.CrossingExample.pair, Matrix.diagonal_apply, d, he, h₀, h₁,
          eq_comm (a := y true) (b := x true)]
  unfold reading
  let A := flatten (Laminar.CrossingExample.term b) (Laminar.CrossingExample.cut c)
  calc
    A.rank = (A.submatrix e f).rank := (Matrix.rank_submatrix A e f).symm
    _ = 4 := by
      rw [hm, Matrix.rank_diagonal]
      simp [hd]

private def probe (b : Bool) (p : Site) : Bool := p.1 && !b

private theorem single_probe (b c : Bool) :
    Laminar.CrossingExample.term b (probe c) = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [Laminar.CrossingExample.term, Laminar.CrossingExample.pair, probe]

open Classical in
private theorem single_rank_eq (b : Bool) :
    reading (Laminar.CrossingExample.term b) (Laminar.CrossingExample.cut b) = 1 := by
  let : DecidableEq Site := fun x y ↦ Classical.propDecidable (x = y)
  apply le_antisymm (Laminar.CrossingExample.term_rank b)
  let u := probe b
  let U := Laminar.CrossingExample.cut b
  have hm : merge U (fun p : U ↦ u p) (fun p : ↥Uᶜ ↦ u p) = u := by
    funext p
    by_cases hp : p ∈ U <;> simp [merge, hp]
  have h : (flatten (Laminar.CrossingExample.term b) U).submatrix
      (fun _ : Unit ↦ fun p : U ↦ u p) (fun _ : Unit ↦ fun p : ↥Uᶜ ↦ u p) = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.submatrix_apply, flatten, Matrix.of_apply, hm, Matrix.one_apply_eq]
    simp [u, single_probe]
  unfold reading
  have hr := Matrix.rank_submatrix_le (flatten (Laminar.CrossingExample.term b) U)
    (fun _ : Unit ↦ fun p : U ↦ u p) (fun _ : Unit ↦ fun p : ↥Uᶜ ↦ u p)
  rw [h, Matrix.rank_one, Fintype.card_unit] at hr
  exact hr

/-- On the two cuts, a single term has rank one on its own cut and full rank on the other. -/
theorem single_rank (b c : Bool) :
    reading (Laminar.CrossingExample.term b) (Laminar.CrossingExample.cut c) =
      if b ≠ c then 4 else 1 := by
  by_cases h : b = c
  · subst c
    simpa using single_rank_eq b
  · simpa [h] using single_rank_ne b c h

/-- All independent cut choices split both row bits of every copy. -/
theorem target_rank {n : ℕ} (v : Word n) : reading (target n) (mask v) = 4 ^ n := by
  simp [target, mask, rank_tensorProduct, Laminar.CrossingExample.target_rank]

/-- Each position where the word and the cut differ contributes rank four. -/
theorem term_rank {n : ℕ} (w v : Word n) :
    reading (term w) (mask v) = 4 ^ mismatches w v := by
  rw [term, mask, rank_tensorProduct]
  simp only [single_rank]
  rw [Finset.prod_ite]
  simp [mismatches]

private theorem word_probe {n : ℕ} (w v : Word n) :
    term w (fun p ↦ probe (v p.1) p.2) = if w = v then 1 else 0 := by
  simp only [term, tensorProduct, single_probe]
  by_cases h : w = v
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
      by_contra! hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Each word is needed in any scalar reweighting of the specified expansion. -/
theorem coefficients_eq_one {n : ℕ} (k : Word n → ℂ)
    (h : target n = ∑ w, k w • term w) (v : Word n) : k v = 1 := by
  have h' := congrFun (h.symm.trans (exact_sum n)) (fun p ↦ probe (v p.1) p.2)
  simpa [Finset.sum_apply, Pi.smul_apply, word_probe, mul_ite] using h'

end

end TDCSG.Tensor.CrossingPower

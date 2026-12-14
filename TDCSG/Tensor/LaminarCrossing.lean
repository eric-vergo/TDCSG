/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Laminar

/-!
# A binary shared target violating simultaneous recovery on crossing cuts
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.CrossingExample

noncomputable section

/-- Each row of a two-by-two array carries an independent shared bit. -/
def target := shared ℂ (@Prod.fst Bool Bool) (fun _ ↦ Bool)

/-- First column or main diagonal. -/
def cut (b : Bool) : Set (Bool × Bool) := {x | x.2 = (x.1 && b)}

/-- The alternating form and the equality pairing. -/
def pair (b x y : Bool) : ℂ :=
  if b then if x = y then 1 else 0 else if x = y then 0 else if x then -1 else 1

/-- A pair of wires internal to each side of its assigned cut. -/
def term (b : Bool) (u : Bool × Bool → Bool) : ℂ :=
  pair b (u (false, false)) (u (true, b)) * pair b (u (false, true)) (u (true, !b))

/-- Exact reconstruction with no one term attaining half rank on both cuts. -/
def Failure : Prop := target = ∑ b, term b ∧ ¬ Recovery target term cut 1

private theorem pair_identity (i j k l : Bool) :
    (if i = j ∧ k = l then (1 : ℂ) else 0) =
    pair true i l * pair true j k + pair false i k * pair false j l := by
  cases i <;> cases j <;> cases k <;> cases l <;> simp [pair]

theorem exact_sum : target = ∑ b, term b := by
  funext u
  have he : (∃ d : Bool → Bool, ∀ x : Bool × Bool, d x.1 = u x) ↔
      u (false, false) = u (false, true) ∧ u (true, false) = u (true, true) := by
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨(hd (false, false)).symm.trans (hd (false, true)),
        (hd (true, false)).symm.trans (hd (true, true))⟩
    · rintro ⟨hf, ht⟩
      refine ⟨fun b ↦ u (b, false), ?_⟩
      rintro ⟨_ | _, _ | _⟩ <;> first | rfl | exact hf | exact ht
  rw [Fintype.sum_bool, Pi.add_apply]
  unfold target shared
  refine Eq.trans ?_ (pair_identity (u (false, false)) (u (false, true))
    (u (true, false)) (u (true, true)))
  split
  next h => exact (ite_eq_left (he.mp h)).symm
  next h => exact (ite_eq_right (mt he.mpr h)).symm

open Classical in
/-- Rank with the same finite assignment enumeration as in `Recovery`. -/
def reading {F : Type*} [Fintype F] (T : (F → Bool) → ℂ) (U : Set F) : ℕ :=
  (flatten T U).rank

private theorem reading_shared {F : Type*} [Fintype F] (p : F → Bool) (U : Set F)
    (hs : ∀ i, Split p U i) : reading (shared ℂ p (fun _ ↦ Bool)) U = 4 := by
  classical
  unfold reading
  rw [rank_shared ℂ p (fun _ ↦ Bool) U]
  simp [Fintype.card_congr (Equiv.subtypeUnivEquiv hs)]

theorem target_rank (b : Bool) : reading target (cut b) = 4 := by
  have hs (i : Bool) : Split Prod.fst (cut b) i := by
    refine ⟨⟨(i, i && b), rfl, rfl⟩, ⟨(i, !(i && b)), ?_, rfl⟩⟩
    cases i <;> cases b <;> simp [cut]
  exact reading_shared Prod.fst (cut b) hs

private theorem reading_le {F : Type*} [Fintype F] (T : (F → Bool) → ℂ) (U : Set F)
    (v : (U → Bool) → ℂ) (w : (↥Uᶜ → Bool) → ℂ)
    (h : flatten T U = Matrix.vecMulVec v w) : reading T U ≤ 1 := by
  classical
  unfold reading
  rw [h]
  exact Matrix.rank_vecMulVec_le v w

theorem term_rank (b : Bool) : reading (term b) (cut b) ≤ 1 := by
  let v (x : cut b → Bool) := pair b (x ⟨(false, false), rfl⟩) (x ⟨(true, b), by simp [cut]⟩)
  let w (x : ↥(cut b)ᶜ → Bool) :=
    pair b (x ⟨(false, true), by simp [cut]⟩) (x ⟨(true, !b), by simp [cut]⟩)
  have e : flatten (term b) (cut b) = Matrix.vecMulVec v w := by
    ext x y
    simp [flatten, term, Matrix.vecMulVec, v, w, merge, cut]
  exact reading_le _ _ _ _ e

theorem failure : Failure := by
  classical
  refine ⟨exact_sum, ?_⟩
  rintro ⟨j, hj⟩
  specialize hj j
  have hr : (reading (term j) (cut j) : ℝ) ≤ 1 := by
    exact_mod_cast term_rank j
  have ht := target_rank j
  have hn (n k : ℕ) (hk : k = 4) (hm : (n : ℝ) ≤ 1) :
      ¬ (1 : ℝ) * k ≤ (Fintype.card Bool : ℝ) * n := by
    rw [hk, Fintype.card_bool]
    norm_num
    linarith
  apply hn _ _ ht hr
  exact hj

end

end TDCSG.Tensor.Laminar.CrossingExample

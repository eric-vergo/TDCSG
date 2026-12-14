/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HiddenLocationBounds
import Mathlib.Tactic

/-!
# The weighted deletion certificate for two erasure routes

An edge is a physical input row, and its endpoints are its two tagged lost
records. The common-neighbour multiplicities count rows rather than addresses.
The first vertex hit by the nonzero support of an encoder bounds its rank.
-/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.LossCirculation

variable {X I L R : Type*} [Fintype X] [Fintype I]

/-- A tagged erased label is incident to a row when the row gives that label
on the specified route. -/
def Incident (lost : X → L × R) (v : L ⊕ R) (x : X) : Prop :=
  match v with
  | .inl l => (lost x).1 = l
  | .inr r => (lost x).2 = r

/-- The vertices of an edge both remain at the time it is counted. -/
def forwardRows (lost : X → L × R) (time : L ⊕ R → ℕ) (v : L ⊕ R) : Finset X := by
  classical
  exact Finset.univ.filter fun x ↦ Incident lost v x ∧
    time v ≤ time (.inl (lost x).1) ∧ time v ≤ time (.inr (lost x).2)

/-- The diagonal erased effect supported on the rows incident to a vertex. -/
def erasedEffect [DecidableEq X] (lost : X → L × R) (v : L ⊕ R) : Matrix X X ℂ := by
  classical
  exact Matrix.diagonal fun x ↦ if Incident lost v x then 1 else 0

/-- One nonzero encoder branch with scalar compressions of the tagged erased
effects is enough for the upper bound. No full-rank hypothesis is needed. -/
theorem card_le_of_deletion_order [DecidableEq X] [DecidableEq I] (lost : X → L × R)
    (time : L ⊕ R → ℕ) (bound : ℕ)
    (certificate : ∀ v, (forwardRows lost time v).card ≤ bound)
    (A : Matrix X I ℂ) (hA : A ≠ 0)
    (scalar : ∀ v, ∃ c : ℂ, Aᴴ * erasedEffect lost v * A = Matrix.diagonal fun _ ↦ c) :
    Fintype.card I ≤ bound := by
  classical
  let active : Finset X := Finset.univ.filter fun x ↦ ∃ i, A x i ≠ 0
  have ha : active.Nonempty := by
    by_contra h
    apply hA
    ext x i
    have hx : x ∉ active := fun hx ↦ h ⟨x, hx⟩
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_ne_iff] at hx
    exact hx i
  let first (x : X) := min (time (.inl (lost x).1)) (time (.inr (lost x).2))
  let times := active.image first
  have ht : times.Nonempty := ha.image first
  obtain ⟨x, hx, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem times ht)
  have hminimal (y : X) (hy : y ∈ active) : first x ≤ first y := by
    rw [hmin]
    exact Finset.min'_le times _ (Finset.mem_image_of_mem first hy)
  have hbound (v : L ⊕ R) (hv : Incident lost v x) (he : time v = first x) :
      Fintype.card I ≤ bound := by
    let w (y : X) : ℝ := if y ∈ active ∧ Incident lost v y then 1 else 0
    have hpos : 0 < w x := by simp [w, hx, hv]
    have hs : (Finset.univ.filter fun y ↦ w y ≠ 0) ⊆ forwardRows lost time v := by
      intro y hy
      have hy' : y ∈ active ∧ Incident lost v y := by
        by_contra hn
        simp [w, hn] at hy
      have hm := hminimal y hy'.1
      rw [← he] at hm
      simpa [forwardRows, first, le_min_iff] using And.intro hy'.2 hm
    have hw : ∀ y, 0 ≤ w y := by
      intro y
      simp only [w]
      split <;> norm_num
    -- Use the rank of the active compression and its nonzero diagonal.
    obtain ⟨c, hc⟩ := scalar v
    have hcompress : Aᴴ * Matrix.diagonal (fun y ↦ (w y : ℂ)) * A =
        Aᴴ * erasedEffect lost v * A := by
      ext i j
      simp only [Matrix.mul_apply (M := _ * _) (N := A), Matrix.mul_diagonal,
        Matrix.conjTranspose_apply, erasedEffect, w]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∈ active
      · by_cases hvy : Incident lost v y <;> simp [hy, hvy]
      · have hz : ∀ k, A y k = 0 := by simpa [active] using hy
        simp [hy, hz]
    have hc' := hcompress.trans hc
    have hn : c ≠ 0 := by
      obtain ⟨i, hi⟩ : ∃ i, A x i ≠ 0 := by simpa [active] using hx
      have hentry : c.re = ∑ y, w y * Complex.normSq (A y i) := by
        have eq := congrArg (fun M : Matrix I I ℂ ↦ (M i i).re) hc'
        simp only [Matrix.mul_apply (M := _ * _) (N := A), Matrix.mul_diagonal,
          Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.re_sum] at eq
        rw [← eq]
        apply Finset.sum_congr rfl
        intro y _
        change (conj (A y i) * (w y : ℂ) * A y i).re = _
        rw [mul_comm (conj (A y i)), mul_assoc, mul_comm (conj (A y i)) (A y i),
          Complex.mul_conj, Complex.mul_re]
        simp
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun y ↦ w y * Complex.normSq (A y i))
        (fun y _ ↦ mul_nonneg (hw y) (Complex.normSq_nonneg _)) (Finset.mem_univ x)
      have hp : 0 < w x * Complex.normSq (A x i) :=
        mul_pos hpos (Complex.normSq_pos.mpr hi)
      rw [← hentry] at hle
      exact fun hzero ↦ by simp [hzero] at hle; linarith
    have hr := HiddenLocation.compression_rank_le A w
    rw [hc', Matrix.rank_diagonal] at hr
    simp [hn] at hr
    exact hr.trans ((Finset.card_le_card hs).trans (certificate v))
  by_cases h : time (.inl (lost x).1) ≤ time (.inr (lost x).2)
  · exact hbound (.inl (lost x).1) rfl (min_eq_left h).symm
  · exact hbound (.inr (lost x).2) rfl (min_eq_right (le_of_not_ge h)).symm

end TDCSG.Physics.LossCirculation

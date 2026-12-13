/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RobustCut
public import Mathlib.Basic.Complex.Basic

/-!
# Two-site wire products

At two sites a product of wires carries one common tuple of labels. Number
those tuples by `Fin (d j)` for summand `j`. Local maps are arbitrary complex
matrices. They act on opposite ends of the shared tuple.
-/

@[expose] public section

open Filter Topology Matrix

namespace TDCSG.Tensor

/-- A sum of restrictions of two-site wire products of joint alphabet sizes `d j`. -/
def WireSum {X Y J : Type*} [Fintype J] (d : J → ℕ) (Z : Matrix X Y ℝ) : Prop :=
  ∃ (L : ∀ j, Matrix X (Fin (d j)) ℂ) (R : ∀ j, Matrix Y (Fin (d j)) ℂ),
    ∀ x y, (Z x y : ℂ) = ∑ j, ∑ k, L j x k * R j y k

/-- A two-site target with `D` shared values and internal labels on either side.
Unused coordinates are allowed. -/
def TwoSiteApprox {X Y : Type*} [Fintype X] [Fintype Y]
    (D b q : ℕ) (ε : ℝ) (Z : Matrix X Y ℝ) : Prop :=
  ∃ (a a' : ℕ) (row : Fin a × Fin D ↪ X) (col : Fin a' × Fin D ↪ Y)
    (T G E : Matrix X Y ℝ), 0 < a ∧ 0 < a' ∧
    (∀ u v i j, T (row (u, i)) (col (v, j)) = if i = j then 1 else 0) ∧
    energy T = (a : ℝ) * a' * D ∧ T = Z + G + E ∧
    OnGrid ((2 ^ b)⁻¹) Z ∧ OnGrid (2 ^ q) G ∧ energy E ≤ ε ^ 2 * energy T

/-- At two sites every subexponential family of approximating wire products
eventually has a term with length per copy within any positive tolerance of
the target or larger. -/
def TwoSiteWireBound : Prop :=
  ∀ {X Y J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)] [∀ n, Fintype (J n)]
    {D : ℕ} {ℓ : ℝ} {b q : ℕ → ℕ} {ε : ℕ → ℝ}
    {d : ∀ n, J n → ℕ} {Z : ∀ n, Matrix (X n) (Y n) ℝ},
    0 < D → 0 ≤ ℓ → (∀ n, 0 < q n) → (∀ n, 0 ≤ ε n) →
    Tendsto (fun n ↦ (b n : ℝ) / q n) atTop (𝓝 0) → Tendsto ε atTop (𝓝 0) →
    Tendsto (fun n ↦ Real.logb 2 (Fintype.card (J n)) / n) atTop (𝓝 0) →
    (∀ n, TwoSiteApprox (D ^ n) (b n) (q n) (ε n) (Z n)) →
    (∀ n, WireSum (d n) (Z n)) →
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∃ j, 0 < d n j ∧
      (n : ℝ) * (ℓ * Real.logb 2 D - η) ≤ ℓ * Real.logb 2 (d n j)

/-- Concatenate the two local maps through the disjoint union of their alphabets.
The same maximal minor survives scalar extension to the complex numbers. -/
theorem WireSum.rank_le {X Y J : Type*} [Finite X] [Fintype Y] [Fintype J]
    {d : J → ℕ} {Z : Matrix X Y ℝ} (h : WireSum d Z) : Z.rank ≤ ∑ j, d j := by
  obtain ⟨L, R, he⟩ := h
  let I := Σ j, Fin (d j)
  let U : Matrix X I ℂ := Matrix.of fun x i ↦ L i.1 x i.2
  let V : Matrix I Y ℂ := Matrix.of fun i y ↦ R i.1 y i.2
  have hz : Z.map Complex.ofRealHom = U * V := by
    ext x y
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, he, Matrix.mul_apply]
    exact (Fintype.sum_sigma (fun i : I ↦ U x i * V i y)).symm
  obtain ⟨r, c, hd⟩ := exists_full_minor Z
  have hc : ((Z.map Complex.ofRealHom).submatrix r c).det ≠ 0 := by
    rw [← RingHom.map_det_submatrix]
    simpa using hd
  have hm := (Z.map Complex.ofRealHom).rank_submatrix_le r c
  rw [rank_of_det_ne_zero hc, Fintype.card_fin, hz] at hm
  simpa [I, Fintype.card_sigma] using
    hm.trans ((rank_mul_le_left U V).trans U.rank_le_card_width)

/-- A quantitative lower bound on the total number of shared wire labels. -/
theorem TwoSiteApprox.sum_ge {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {d : J → ℕ} {Z : Matrix X Y ℝ} {D b q : ℕ} {ε : ℝ} (h : TwoSiteApprox D b q ε Z)
    (hw : WireSum d Z) (hq : 0 < q) (hε : 0 ≤ ε) (hε' : ε < 1) :
    retained b q ε * D ≤ (↑(∑ j, d j) : ℝ) := by
  obtain ⟨a, a', r, c, T, G, E, ha, ha', hid, hen, ht, hZ, hG, he⟩ := h
  let : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  let : Nonempty (Fin a') := Fin.pos_iff_nonempty.mp ha'
  have hu := robust_cut r c T r.injective c.injective hid (by simpa using hen)
    Z G E b q ε hq hε hε' ht hZ hG he
  rw [Fintype.card_fin] at hu
  exact hu.trans (Nat.cast_le.mpr hw.rank_le)

end TDCSG.Tensor

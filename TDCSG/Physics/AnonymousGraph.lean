/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.AnonymousGraphNine
public import TDCSG.Physics.AnonymousGraphPolynomial
public import TDCSG.Physics.AnonymousGraphQuery

/-!
# Sharp signed tests with anonymous states

For the two order-forty-nine group tables, requiring distinct states or
allowing every invariant polynomial gives the same degree threshold.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.AnonymousGraph

open Fintype TorsionGraph TorsionSigned
open Tetrahedron (Colour State projection)

universe u

variable {V E : Type*} [Fintype V] [Fintype E] (d : E → V × V)
  (H : Type u) [Fintype H] [Nonempty H] (w : Colour → ℚ) {n v : ℕ}

/-- The exact condition on the weights and the degree budget. -/
def Available (n : ℕ) (w : Colour → ℚ) : Prop :=
  triple w ≠ 0 ∧ 16 ≤ n ∧ (total w ≠ 0 ∨ 17 ≤ n)

theorem ordinary_bound [DecidableEq V] (hn : card E ≤ n)
    (hd : ordinary d (fun _ => blend w (projection (ZMod 7 × ZMod 7) H)) ≠
      ordinary d (fun _ => blend w (projection (ZMod 49) H))) :
    9 ≤ card V ∧ Available n w := by
  have hg : gap d H w ≠ 0 := by
    rw [gap_ordinary]
    exact mul_ne_zero (scale_ne_zero H) (sub_ne_zero.mpr hd)
  have ht := (sub_ne_zero.mp hg).symm
  obtain ⟨t, ht'⟩ := exists_colouring d w H 7 ht
  refine ⟨nine d H t (sub_ne_zero.mpr ht'.symm), fun h => hg (missing_gap d H w h),
    (blend_sixteen d w H ht).trans hn, or_iff_not_imp_left.mpr ?_⟩
  exact fun hz => (seventeen d H w (not_not.mp hz) hg).trans hn

/-- Requiring injectivity saves neither vertices nor factors. -/
theorem distinct_bound (hn : card E ≤ n)
    (hd : distinct d (fun _ => blend w (projection (ZMod 7 × ZMod 7) H)) ≠
      distinct d (fun _ => blend w (projection (ZMod 49) H))) :
    9 ≤ card V ∧ Available n w := by
  classical
  by_contra h
  apply hd
  apply (ordinary_iff _ _ (card V)).mp _ V le_rfl d
  intro W _ _ hw g
  by_contra hg
  obtain ⟨hv, hw'⟩ := ordinary_bound g H w hn hg
  exact h ⟨hv.trans hw, hw'⟩

private theorem witness (h : Available n w) :
    ∃ (K : Type) (_ : Fintype K), card K ≤ n ∧
      ∃ g : K → DoublingTensor.Vertex 2 × DoublingTensor.Vertex 2, gap g H w ≠ 0 := by
  by_cases hz : total w = 0
  · obtain ⟨he, j, hj⟩ := sharp_seventeen.{u}
    exact ⟨_, inferInstance, he.trans_le (h.2.2.resolve_left (not_not.mpr hz)),
      double wiring j, hj H w h.1 hz⟩
  exact ⟨_, inferInstance, (sharp H).1.trans_le h.2.1, wiring,
    (TorsionSigned.wiring_iff H w).mpr ⟨h.1, hz⟩⟩

/-- Joint classification with separate budgets for vertices and factors. -/
theorem distinct_iff :
    (∃ (K W : Type) (_ : Fintype K) (_ : Fintype W), card K ≤ n ∧ card W ≤ v ∧
      ∃ g : K → W × W, distinct g (fun _ => blend w (projection (ZMod 7 × ZMod 7) H)) ≠
        distinct g (fun _ => blend w (projection (ZMod 49) H))) ↔
    9 ≤ v ∧ Available n w := by
  constructor
  · rintro ⟨K, W, _, _, hk, hw, g, hg⟩
    obtain ⟨hv, ha⟩ := distinct_bound g H w hk hg
    exact ⟨hv.trans hw, ha⟩
  · rintro ⟨hv, ha⟩
    obtain ⟨K, _, hk, g, hg⟩ := witness H w ha
    have hs : card (DoublingTensor.Vertex 2) = 9 := (DoublingTensor.sizes 2).1
    refine ⟨K, _, inferInstance, inferInstance, hk, hs.trans_le hv, g, ?_⟩
    rw [gap_distinct g H w hs] at hg
    exact sub_ne_zero.mp (right_ne_zero_of_mul hg)

/-- The degree minimum for *all* invariant rational polynomials, with an
arbitrary identification of the two address sets. -/
theorem polynomial_iff (e : State (ZMod 49) H ≃ State (ZMod 7 × ZMod 7) H) :
    Separates n ((blend w (projection (ZMod 7 × ZMod 7) H)).submatrix e e)
      (blend w (projection (ZMod 49) H)) ↔ Available n w := by
  constructor
  · intro hs
    obtain ⟨K, W, _, _, _, hk, g, hg⟩ := separates_iff.mp hs
    rw [ordinary_submatrix g (fun _ => blend w (projection (ZMod 7 × ZMod 7) H)) e] at hg
    exact (ordinary_bound g H w hk hg).2
  · intro ha
    obtain ⟨K, _, hk, g, hg⟩ := witness H w ha
    refine ⟨graphPoly _ g, (graphPoly_degree g).trans hk, graphPoly_invariant g, ?_⟩
    rw [graphPoly_value, graphPoly_value,
      ordinary_submatrix g (fun _ => blend w (projection (ZMod 7 × ZMod 7) H)) e]
    rw [gap_ordinary] at hg
    exact sub_ne_zero.mp (right_ne_zero_of_mul hg)

end TDCSG.Physics.AnonymousGraph

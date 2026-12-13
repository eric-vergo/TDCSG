/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SharedEnergy
public import TDCSG.Tensor.Cut

/-!
# Restrictions by pointwise linear maps

At a single site all occurrences may interact. A cut separating sites gives a
matrix factorization even when the input and output have different occurrences.
-/

@[expose] public section

open MeasureTheory Real

namespace TDCSG.Tensor

noncomputable section

variable {P F G R : Type*} [Field R] {D : F → Type*} {E : G → Type*}

/-- Joint local basis at a site. -/
abbrev LocalBasis (a : F → P) (D : F → Type*) (p : P) := ∀ x : {x // a x = p}, D x

variable [Fintype F] [Fintype P] [∀ x, Fintype (D x)]

open Classical in
/-- Apply one arbitrary linear map at each site, in coordinates. -/
def Restricts (a : F → P) (T : (∀ x, D x) → R) (b : G → P) (V : (∀ y, E y) → R) : Prop :=
  ∃ M : ∀ p, Matrix (LocalBasis b E p) (LocalBasis a D p) R,
  ∀ y, V y = ∑ x, T x * ∏ p, M p (fun j ↦ y j) (fun i ↦ x i)

variable {a : F → P} {b : G → P} {T : (∀ x, D x) → R} {V : (∀ y, E y) → R}

open Classical in
omit [Fintype P] in
private def side (M : ∀ p, Matrix (LocalBasis b E p) (LocalBasis a D p) R)
    (U : Set P) [inst : Fintype U] :
    Matrix (∀ y : ↥(b ⁻¹' U), E y) (∀ x : ↥(a ⁻¹' U), D x) R :=
  Matrix.of fun y x ↦ ∏ p : U, M p (fun j ↦ y ⟨j, (congrArg (· ∈ U) j.2).mpr p.2⟩)
    (fun i ↦ x ⟨i, (congrArg (· ∈ U) i.2).mpr p.2⟩)

open Classical in
theorem Restricts.rank_le [Fintype G] [∀ y, Fintype (E y)]
    (h : Restricts a T b V) (U : Set P) :
    (flatten V (b ⁻¹' U)).rank ≤ (flatten T (a ⁻¹' U)).rank := by
  obtain ⟨M, hM⟩ := h
  let N : Matrix (∀ y : ↥(b ⁻¹' U)ᶜ, E y) (∀ x : ↥(a ⁻¹' U)ᶜ, D x) R :=
    side M {p | p ∉ U} (inst := inferInstanceAs (Fintype {p // p ∉ U}))
  have he : flatten V (b ⁻¹' U) =
      side M U * (flatten T (a ⁻¹' U) * N.transpose) := by
    ext u v
    rw [flatten, Matrix.of_apply, hM, sum_merge _ (a ⁻¹' U), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ U), mul_left_comm]
    simp only [N, side, Matrix.of_apply, Matrix.transpose_apply, flatten]
    congr 1
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      congr 1
      · funext j
        exact dite_eq_left (show j.val ∈ b ⁻¹' U from (congrArg (· ∈ U) j.2).mpr p.2)
      · funext i
        exact dite_eq_left (show i.val ∈ a ⁻¹' U from (congrArg (· ∈ U) i.2).mpr p.2)
    · congr 1
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      congr 1
      · funext j
        exact dite_eq_right (show j.val ∉ b ⁻¹' U from (congrArg (· ∉ U) j.2).mpr p.2)
      · funext i
        exact dite_eq_right (show i.val ∉ a ⁻¹' U from (congrArg (· ∉ U) i.2).mpr p.2)
  rw [he]
  exact (Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..)

variable {I J : Type*} [Fintype G] {p : F → I} {q : G → J}
    {L : I → Type*} {K : J → Type*} [∀ i, Fintype (L i)] [∀ j, Fintype (K j)]
    [∀ i, Nonempty (L i)] [∀ j, Nonempty (K j)]

theorem integrable_logRank_shared [Finite I] (z : F → ℂ) (t : ℝ) :
    Integrable (fun h ↦ logRank (shared R p L) (above z t h)) := by
  let := Fintype.ofFinite I
  simp_rw [logRank_shared]
  exact integrable_finsetSum _ fun i _ ↦
    (contribution_integral z p i (logb 2 (Fintype.card (L i))) t).1

theorem intervalIntegrable_logRank_shared [Finite I] (z : F → ℂ) :
    IntervalIntegrable (fun t ↦ ∫ h, logRank (shared R p L) (above z t h))
      volume 0 π := by
  let := Fintype.ofFinite I
  simp_rw [integral_logRank_shared]
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_width (sites z p i)).mul continuous_const).intervalIntegrable _ _

/-- A local restriction between products of shared indices cannot increase their planar value. -/
theorem Restricts.cutValue_shared_le [Finite I] [Finite J]
    (h : Restricts a (shared R p L) b (shared R q K)) (z : P → ℂ) :
    cutValue (z ∘ b) (shared R q K) ≤ cutValue (z ∘ a) (shared R p L) := by
  classical
  let := Fintype.ofFinite J
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono pi_pos.le
    (intervalIntegrable_logRank_shared _) (intervalIntegrable_logRank_shared _) ?_) (by norm_num)
  intro t
  refine integral_mono (integrable_logRank_shared _ _) (integrable_logRank_shared _ _) ?_
  intro s
  have hr := h.rank_le (above z t s)
  exact logb_le_logb_of_le (by norm_num)
    (by rw [rank_shared]; positivity) (Nat.cast_le.mpr hr)

/-- Wire lower bound. Input index `i` joins `x i` to `y i`; the output may use arbitrary
hyperedges, including repeated occurrences at the same site. -/
theorem Restricts.wire_bound [Fintype I] [Fintype J]
    (h : Restricts a (shared R p L) b (shared R q K)) (z : P → ℂ)
    (x y : I → ℂ) (hw : ∀ i, sites (z ∘ a) p i = {x i, y i}) :
    ∑ j, delta (sites (z ∘ b) q j) * logb 2 (Fintype.card (K j)) ≤
      ∑ i, dist (x i) (y i) * logb 2 (Fintype.card (L i)) := by
  simpa only [cutValue_shared, hw, delta_pair] using h.cutValue_shared_le z

end

end TDCSG.Tensor

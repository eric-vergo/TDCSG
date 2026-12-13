/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SharedRestriction
public import TDCSG.Tensor.RobustLimit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Uniform cut profiles for sums of complex restrictions

The target and the grid data are real. The summands may have complex coefficients.
-/

@[expose] public section

open MeasureTheory Real

namespace TDCSG.Tensor

noncomputable section

variable {X Y J : Type*} [Fintype Y]

private theorem rank_add (A B : Matrix X Y ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_add_le_finrank_add_finrank
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))
  rintro _ ⟨v,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨v,rfl⟩, (Matrix.add_mulVec A B v).symm⟩

private theorem rank_sum (T : J → Matrix X Y ℂ) (s : Finset J) :
    (∑ j ∈ s, T j).rank ≤ ∑ j ∈ s, (T j).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add ..).trans (Nat.add_le_add_left ih _)

theorem rank_real_sum [Finite X] [Fintype J] (Z : Matrix X Y ℝ) (T : J → Matrix X Y ℂ)
    (h : ∀ x y, (Z x y : ℂ) = ∑ j, T j x y) :
    Z.rank ≤ ∑ j, (T j).rank := by
  obtain ⟨r,c,hd⟩ := exists_full_minor Z
  have hc : ((Z.map Complex.ofRealHom).submatrix r c).det ≠ 0 := by
    rw [← RingHom.map_det_submatrix]
    simpa using hd
  have hm := (Z.map Complex.ofRealHom).rank_submatrix_le r c
  have he : Z.map Complex.ofRealHom = ∑ j, T j := by
    ext x y
    simpa [Matrix.sum_apply] using h x y
  rw [Matrix.rank_of_det_ne_zero hc, Fintype.card_fin, he] at hm
  exact hm.trans (rank_sum T _)

variable {F G I K P : Type*} [Fintype F] [Fintype G] [Fintype J]
    {a : F → P} {p : F → I} {L : I → Type*} [∀ i, Fintype (L i)]
    {c : G → P} {q : G → K} {D : K → Type*} [∀ i, Fintype (D i)]

open Classical in
/-- A common upper bound for the ranks of each summand on every site cut. -/
def Covered (J : Type*) [Fintype J] (a : F → P) (p : F → I)
    (L : I → Type*) [∀ i, Fintype (L i)] (c : G → P)
    {B : G → Type*} [∀ i, Fintype (B i)] (Z : (∀ x, B x) → ℝ) : Prop :=
  ∃ T : J → (∀ x, B x) → ℂ, (∀ u, (Z u : ℂ) = ∑ j, T j u) ∧
    ∀ j (U : Set P), (flatten (T j) (c ⁻¹' U)).rank ≤
      (flatten (shared ℂ p L) (a ⁻¹' U)).rank

theorem covered_of_restrictions [Fintype P] {B : G → Type*} [∀ i, Fintype (B i)]
    {Z : (∀ x, B x) → ℝ} (T : J → (∀ x, B x) → ℂ) (hs : ∀ u, (Z u : ℂ) = ∑ j, T j u)
    (h : ∀ j, Restricts a (shared ℂ p L) c (T j)) : Covered J a p L c Z :=
  ⟨T, hs, fun j ↦ (h j).rank_le⟩

open Classical in
theorem Covered.rank_le {B : G → Type*} [∀ i, Fintype (B i)] {Z : (∀ x, B x) → ℝ}
    (h : Covered J a p L c Z) (U : Set P) :
    (flatten Z (c ⁻¹' U)).rank ≤ Fintype.card J * (flatten (shared ℂ p L) (a ⁻¹' U)).rank := by
  obtain ⟨T,hs,hr⟩ := h
  refine (rank_real_sum _ (fun j ↦ flatten (T j) (c ⁻¹' U))
    (fun x y ↦ hs (merge _ x y))).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hr j U)

open Classical in
/-- Grid and norm conditions on the original coefficient arrays. -/
def Approx (q : G → K) (D : K → Type*) [∀ i, Fintype (D i)]
    (Z : (∀ x, D (q x)) → ℝ) (b d : ℕ) (ε : ℝ) : Prop :=
  ∃ G' E : (∀ x, D (q x)) → ℝ,
    shared ℝ q D = Z + G' + E ∧
    (∀ u, ∃ z : ℤ, Z u = ((2 : ℝ) ^ b)⁻¹ * z) ∧
    (∀ u, ∃ z : ℤ, G' u = (2 : ℝ) ^ d * z) ∧
    ∑ u, E u ^ 2 ≤ ε ^ 2 * ∑ u, shared ℝ q D u ^ 2

variable {Z : (∀ x, D (q x)) → ℝ} {b d : ℕ} {ε : ℝ}
    [∀ i, Nonempty (L i)] [∀ i, Nonempty (D i)]

private theorem log_le {u v m : ℕ} {ρ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hr : 0 < ρ) (h : ρ * u ≤ (↑(m * v) : ℝ)) :
    logb 2 u ≤ logb 2 v + logb 2 (m / ρ) := by
  have he : (u : ℝ) ≤ v * (m / ρ) := by
    rw [← mul_div_assoc, le_div_iff₀ hr, mul_comm, mul_comm (v : ℝ), ← Nat.cast_mul]
    exact h
  have hp := lt_of_lt_of_le (by positivity : 0 < (u : ℝ)) he
  rw [← logb_mul (by positivity) (right_ne_zero_of_mul hp.ne')]
  exact logb_le_logb_of_le (by norm_num) (by positivity) he

open Classical in
theorem Approx.logRank_le [Finite I] [Finite K] (h : Approx q D Z b d ε)
    (hw : Covered J a p L c Z) (hd : 0 < d) (he : 0 ≤ ε) (he' : ε < 1)
    (hr : 0 < retained b d ε) (U : Set P) :
    logRank (shared ℝ q D) (c ⁻¹' U) ≤ logRank (shared ℂ p L) (a ⁻¹' U) +
      if Split (fun _ : G ↦ ()) (c ⁻¹' U) () then logb 2 (Fintype.card J / retained b d ε)
      else 0 := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite K
  obtain ⟨G',E,ht,hZ,hG,hE⟩ := h
  have hu : 0 < (flatten (shared ℝ q D) (c ⁻¹' U)).rank := by rw [rank_shared]; positivity
  have hv : 0 < (flatten (shared ℂ p L) (a ⁻¹' U)).rank := by rw [rank_shared]; positivity
  split
  · exact log_le hu hv hr ((robust_shared q D Z G' E hd he he' ht hZ hG hE _).trans
      (Nat.cast_le.mpr (hw.rank_le U)))
  next hs =>
    have hn (i : K) : ¬ Split q (c ⁻¹' U) i := by
      rintro ⟨⟨x,hx,_⟩,y,hy,_⟩
      exact hs ⟨⟨x,hx,rfl⟩,y,hy,rfl⟩
    simp only [logRank_shared ℝ q, hn, ite_false, Finset.sum_const_zero, add_zero]
    exact logb_nonneg (by norm_num : (1 : ℝ) < 2) (Nat.one_le_cast.mpr hv)

/-- Many-site two-error bound under a common cut profile. -/
theorem Approx.cutValue_le [Finite I] [Finite K] (h : Approx q D Z b d ε)
    (hw : Covered J a p L c Z) (hd : 0 < d) (he : 0 ≤ ε) (he' : ε < 1)
    (hr : 0 < retained b d ε) (z : P → ℂ) :
    cutValue (z ∘ c) (shared ℝ q D) ≤ cutValue (z ∘ a) (shared ℂ p L) +
      delta (Finset.univ.image (z ∘ c)) * logb 2 (Fintype.card J / retained b d ε) := by
  let C := logb 2 (Fintype.card J / retained b d ε)
  let S := sites (z ∘ c) (fun _ ↦ ()) ()
  have hs : Finset.univ.image (z ∘ c) = S := by simp [S, sites]
  have hi := intervalIntegrable_logRank_shared (R := ℂ) (p := p) (L := L) (z ∘ a)
  have hj : IntervalIntegrable (fun t ↦ width S t * C) volume 0 π :=
    ((continuous_width S).mul continuous_const).intervalIntegrable _ _
  rw [hs, cutValue, cutValue, delta, div_mul_eq_mul_div, ← add_div,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add hi hj]
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono pi_pos.le
    (intervalIntegrable_logRank_shared _) (hi.add hj) ?_) (by norm_num)
  intro t
  have hc := contribution_integral (z ∘ c) (fun _ ↦ ()) () C t
  have hk := integrable_logRank_shared (R := ℂ) (p := p) (L := L) (z ∘ a) t
  refine (integral_mono (integrable_logRank_shared _ _) (hk.add hc.1)
    (fun s ↦ h.logRank_le hw hd he he' hr (above z t s))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hk hc.1, hc.2]

/-- A wire profile pays its weighted length plus one logarithmic overhead on the target span. -/
theorem Approx.wire_bound [Fintype I] [Fintype K] (h : Approx q D Z b d ε)
    (hw : Covered J a p L c Z) (hd : 0 < d) (he : 0 ≤ ε) (he' : ε < 1)
    (hr : 0 < retained b d ε) (z : P → ℂ) (x y : I → ℂ)
    (hs : ∀ i, sites (z ∘ a) p i = {x i, y i}) :
    ∑ i, delta (sites (z ∘ c) q i) * logb 2 (Fintype.card (D i)) ≤
      ∑ i, dist (x i) (y i) * logb 2 (Fintype.card (L i)) +
      delta (Finset.univ.image (z ∘ c)) * logb 2 (Fintype.card J / retained b d ε) := by
  simpa only [cutValue_shared, hs, delta_pair] using h.cutValue_le hw hd he he' hr z

end

end TDCSG.Tensor

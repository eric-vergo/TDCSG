/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Data.Nat.Totient
public import TDCSG.CriticalRadius.FrameTileConverse

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.ForMathlib.SmallSubgroup

/-!
# Dense translation subgroups from rotation differences

Two nonparallel vectors and a third vector with rationally independent coordinates together
with `1` generate a dense subgroup of the plane. Reducing the multiples of the third vector
modulo the integer span of the first two gives infinitely many bounded points. If the subspace
of small elements were a line, the projection transverse to that line would be cyclic,
contradicting the independence of the coordinates.

Write `q` for the rotation factor and `τ = q + q⁻¹` for its real trace. The coordinates of
`2 * (1 - q ^ 3)` in the basis `2 * (1 - q)`, `2 * (1 - q⁻¹)` are `τ * (τ + 1)` and `τ + 1`.
A relation among those coordinates and `1` would give a polynomial of degree at most four
vanishing on `q`. Above cyclotomic degree four the differences therefore give a dense subgroup
with a proper height.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

private noncomputable def transverse (a : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (z / a).im
  map_add' z w := by rw [add_div, add_im]
  map_smul' r z := by
    rw [Complex.real_smul, mul_div_assoc, ← Complex.real_smul, smul_im]
    rfl

private theorem sub_smul_re_div {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    z - (z / a).re • a = transverse a z • (I * a) := by
  change z - (z / a).re • a = (z / a).im • (I * a)
  simp only [sub_eq_iff_eq_add, Complex.real_smul]
  rw [add_comm, ← mul_assoc, ← add_mul, Complex.re_add_im, div_mul_cancel₀ _ ha]

private theorem determinant_eq_zero_of_transverse {a v w : ℂ} (ha : a ≠ 0)
    (hv : transverse a v = 0) (hw : transverse a w = 0) : determinant v w = 0 := by
  have hv' : v = (v / a).re • a := sub_eq_zero.mp (by simpa [hv] using sub_smul_re_div ha v)
  have hw' : w = (w / a).re • a := sub_eq_zero.mp (by simpa [hw] using sub_smul_re_div ha w)
  conv_lhs => rw [hv', hw']
  simp only [determinant, smul_re, smul_im]
  ring

/-- A vector with independent coordinates together with `1` has infinite order modulo the
integer span of its two coordinate vectors. -/
theorem nat_smul_ne_of_independent_coordinates {v w d : ℂ} {α β : ℝ}
    (hdet : determinant v w ≠ 0) (hcoord : d = α • v + β • w)
    (hind : ∀ i j k : ℤ, (i : ℝ) * α + (j : ℝ) * β = k → i = 0 ∧ j = 0)
    (k : ℕ) (hk : 0 < k) (i j : ℤ) : k • d ≠ i • v + j • w := by
  have hv : v ≠ 0 := by
    rintro rfl
    simp [determinant] at hdet
  have hFv : transverse v v = 0 := by simp [transverse, div_self hv]
  have hFw : transverse v w ≠ 0 := fun h ↦ hdet (determinant_eq_zero_of_transverse hv hFv h)
  intro he
  have h := congrArg (transverse v) he
  simp only [map_nsmul, map_add, map_zsmul, hcoord, LinearMap.map_smul, hFv, smul_zero,
    zero_add] at h
  simp only [nsmul_eq_mul, zsmul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  have hβ : (k : ℝ) * β = j := mul_right_cancel₀ hFw h
  have hk' := (hind 0 k j (by simpa using hβ)).2
  exact hk.ne' (by exact_mod_cast hk')

/-- An additive subgroup of the plane is dense if it contains two nonparallel vectors and a
third vector whose two real coordinates, together with `1`, are rationally independent. -/
theorem dense_of_mem_of_independent_coordinates {H : AddSubgroup ℂ} {v w d : ℂ} {α β : ℝ}
    (hdet : determinant v w ≠ 0) (hv : v ∈ H) (hw : w ∈ H) (hd : d ∈ H)
    (hcoord : d = α • v + β • w)
    (hind : ∀ i j k : ℤ, (i : ℝ) * α + (j : ℝ) * β = k → i = 0 ∧ j = 0) :
    Dense (H : Set ℂ) := by
  classical
  obtain ⟨W, δ, hδ, hsmall, happrox⟩ := H.subtype.exists_submodule_of_small_norm
  by_cases htop : W = ⊤
  · refine Metric.dense_iff.mpr fun z ε hε ↦ ?_
    obtain ⟨a, _, haz⟩ := happrox z (htop ▸ Submodule.mem_top) ε hε
    exact ⟨a, haz, a.property⟩
  exfalso
  -- Reducing modulo the two side vectors gives infinitely many points of bounded norm.
  let floorV (k : ℕ) : ℤ := ⌊(k : ℝ) * α⌋
  let floorW (k : ℕ) : ℤ := ⌊(k : ℝ) * β⌋
  let x (k : ℕ) : H := ⟨k • d - floorV k • v - floorW k • w,
    H.sub_mem (H.sub_mem (H.nsmul_mem hd k) (H.zsmul_mem hv _)) (H.zsmul_mem hw _)⟩
  have hxnorm (k : ℕ) : ‖H.subtype (x k)‖ ≤ ‖v‖ + ‖w‖ := by
    have he : H.subtype (x k) =
        Int.fract ((k : ℝ) * α) • v + Int.fract ((k : ℝ) * β) • w := by
      change k • d - floorV k • v - floorW k • w = _
      rw [hcoord, ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [smul_add, smul_smul, Int.fract, floorV, floorW, sub_smul, Int.cast_smul_eq_zsmul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    all_goals
      rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  have hxinj : Function.Injective x := by
    intro a b he
    wlog hab : a ≤ b generalizing a b
    · exact (this he.symm (le_of_not_ge hab)).symm
    by_contra hne
    have hab' : a < b := lt_of_le_of_ne hab hne
    have he' : a • d - floorV a • v - floorW a • w =
        b • d - floorV b • v - floorW b • w :=
      congrArg H.subtype he
    refine nat_smul_ne_of_independent_coordinates hdet hcoord hind _ (Nat.sub_pos_of_lt hab')
      (floorV b - floorV a) (floorW b - floorW a) ?_
    rw [sub_zsmul, sub_zsmul, ← Nat.cast_smul_eq_nsmul ℤ,
      Int.ofNat_sub hab, sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_zero]
    convert sub_eq_zero.mpr he'.symm using 1
    abel
  have hbot : W ≠ ⊥ := by
    intro hzero
    obtain ⟨T, _, hcover⟩ :=
      H.subtype.exists_finset_submodule_coset_cover hδ hsmall (‖v‖ + ‖w‖)
    refine (Set.infinite_range_of_injective hxinj) (T.finite_toSet.subset ?_)
    rintro _ ⟨k, rfl⟩
    obtain ⟨t, ht, hxt⟩ := hcover (x k) (hxnorm k)
    rw [hzero, Submodule.mem_bot, map_sub, sub_eq_zero] at hxt
    exact H.subtype_injective hxt ▸ ht
  -- In the remaining case the subspace of small elements is a line.
  obtain ⟨a, haW, ha⟩ : ∃ a ∈ W, a ≠ (0 : ℂ) := by
    by_contra! h
    exact hbot ((Submodule.eq_bot_iff W).mpr h)
  have hdim : Module.finrank ℝ W < 2 := by
    simpa only [finrank_top, Complex.finrank_real_complex] using
      Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
  have hspan : W = Submodule.span ℝ {a} := by
    refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_).symm
    · exact Set.singleton_subset_iff.mpr haW
    · rw [finrank_span_singleton ha]
      omega
  have hFzero {z : ℂ} (hz : z ∈ W) : transverse a z = 0 := by
    rw [hspan] at hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    change ((r • a) / a).im = 0
    rw [Complex.real_smul, mul_div_cancel_right₀ _ ha, ofReal_im]
  let F := transverse a
  have hcut : 0 < δ / (2 * ‖a‖) := div_pos hδ (by positivity)
  have hproj {z : ℂ} (hz : z ∈ H) (hFz : |F z| < δ / (2 * ‖a‖)) : F z = 0 := by
    obtain ⟨y, hyW, hy⟩ :=
      happrox ((z / a).re • a) (W.smul_mem _ haW) (δ / 2) (by positivity)
    have hres : ‖z - (z / a).re • a‖ < δ / 2 := by
      rw [sub_smul_re_div ha, norm_smul, Real.norm_eq_abs, norm_mul, norm_I, one_mul]
      change |F z| * ‖a‖ < δ / 2
      have h := (lt_div_iff₀ (show 0 < 2 * ‖a‖ by positivity)).mp hFz
      linarith only [h]
    have hzy : ‖H.subtype (⟨z, hz⟩ - y)‖ < δ := by
      change ‖z - (y : ℂ)‖ < δ
      rw [dist_comm, dist_eq_norm] at hy
      change ‖(z / a).re • a - (y : ℂ)‖ < δ / 2 at hy
      have htri := dist_triangle z ((z / a).re • a) (y : ℂ)
      simp only [dist_eq_norm] at htri
      linarith only [htri, hres, hy]
    have hsub := hFzero (hsmall _ hzy)
    change F (z - (y : ℂ)) = 0 at hsub
    have hFy : F y = 0 := hFzero hyW
    simpa only [map_sub, hFy, sub_zero] using hsub
  let P := H.map F.toAddMonoidHom
  have hP : ¬Dense (P : Set ℝ) := by
    intro h
    obtain ⟨r, hr, hrP⟩ := h.inter_open_nonempty (Ioo 0 (δ / (2 * ‖a‖))) isOpen_Ioo
      (nonempty_Ioo.mpr hcut)
    obtain ⟨z, hz, rfl⟩ := hrP
    change 0 < F z ∧ F z < δ / (2 * ‖a‖) at hr
    exact hr.1.ne' (hproj hz (by simpa only [abs_of_pos hr.1] using hr.2))
  obtain ⟨r, hr⟩ := (P.isAddCyclic_iff_exists_zmultiples_eq).mp
    (P.dense_or_isCyclic.resolve_left hP)
  have hmul {z : ℂ} (hz : z ∈ H) : ∃ m : ℤ, m • r = F z := by
    apply AddSubgroup.mem_zmultiples_iff.mp
    rw [hr]
    exact ⟨z, hz, rfl⟩
  obtain ⟨i, hi⟩ := hmul hv
  obtain ⟨j, hj⟩ := hmul hw
  obtain ⟨k, hk⟩ := hmul hd
  have hr₀ : r ≠ 0 := by
    rintro rfl
    simp only [smul_zero] at hi hj
    exact hdet (determinant_eq_zero_of_transverse ha hi.symm hj.symm)
  have he : (i : ℝ) * α + (j : ℝ) * β = k := by
    apply mul_right_cancel₀ hr₀
    simpa only [hcoord, map_add, LinearMap.map_smul, ← hi, ← hj, zsmul_eq_mul,
      smul_eq_mul, add_mul, mul_left_comm α, mul_left_comm β, ← mul_assoc] using hk.symm
  obtain ⟨rfl, rfl⟩ := hind i j k he
  simp only [zero_zsmul] at hi hj
  exact hdet (determinant_eq_zero_of_transverse ha hi.symm hj.symm)

private theorem rotation_differences_coordinates {n : ℕ} (hn : 4 < n.totient) :
    let q := Letter.factor n .a
    let v := 2 * (1 - q)
    let w := 2 * (1 - q⁻¹)
    let d := 2 * (1 - q ^ 3)
    determinant v w ≠ 0 ∧
      ∃ α β : ℝ, d = α • v + β • w ∧
        ∀ i j k : ℤ, (i : ℝ) * α + (j : ℝ) * β = k → i = 0 ∧ j = 0 := by
  dsimp only
  let q := Letter.factor n .a
  let v := 2 * (1 - q)
  let w := 2 * (1 - q⁻¹)
  let d := 2 * (1 - q ^ 3)
  change determinant v w ≠ 0 ∧ ∃ α β : ℝ, d = α • v + β • w ∧ _
  have hn₄ := hn.trans_le n.totient_le
  have hn₀ : 0 < n := by omega
  have hroot : IsPrimitiveRoot q n := isPrimitiveRoot_factor hn₀.ne'
  have hq : q ≠ 0 := hroot.ne_zero hn₀.ne'
  have hconj : conj q = q⁻¹ := by
    apply ((mul_eq_one_iff_inv_eq₀ hq).1 ?_).symm
    simp [Complex.mul_conj', show ‖q‖ = 1 from Letter.norm_factor n .a]
  have hqim : q.im ≠ 0 := by
    intro h
    have he : conj q = q := by apply Complex.ext <;> simp [h]
    have hpow : q ^ 2 = 1 := calc
      q ^ 2 = conj q * q := by rw [he, sq]
      _ = 1 := by rw [hconj, inv_mul_cancel₀ hq]
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((hroot.pow_eq_one_iff_dvd 2).mp hpow)
    omega
  have hw : w = -q⁻¹ * v := by
    dsimp only [v, w]
    field_simp
    ring
  have hv : v ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.2 (hroot.ne_one (by omega)).symm)
  have hdet : determinant v w ≠ 0 := by
    have he : determinant v w = 2 * (-q⁻¹).im * normSq v := by
      rw [hw]
      simp only [determinant, mul_re, mul_im, normSq_apply]
      ring
    have hi : (-q⁻¹).im = q.im := by rw [← hconj, neg_im, conj_im, neg_neg]
    rw [he, hi]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hqim) (normSq_eq_zero.not.mpr hv)
  let τ : ℝ := (q + conj q).re
  have hτ : (τ : ℂ) = q + q⁻¹ := by
    rw [← hconj]
    apply Complex.ext <;> simp [τ]
  refine ⟨hdet, τ * (τ + 1), τ + 1, ?_, ?_⟩
  · rw [hw]
    simp only [Complex.real_smul, ofReal_mul, ofReal_add, ofReal_one, hτ]
    dsimp only [d, v]
    field_simp
    ring
  -- Multiplication by `q²` clears the inverse powers in a relation among `1`, `α`, and `β`.
  intro i j k he
  have hrel : (i : ℂ) * ((q + q⁻¹) * (q + q⁻¹ + 1)) + (j : ℂ) * (q + q⁻¹ + 1) = k := by
    have h := congrArg Complex.ofReal he
    push_cast at h
    simpa only [hτ] using h
  have hdegree : (minpoly ℚ q).natDegree = n.totient := by
    rw [← cyclotomic_eq_minpoly_rat hroot hn₀, natDegree_cyclotomic]
  have hpow : LinearIndependent ℚ (fun a : Fin 5 ↦ q ^ (a : ℕ)) := by
    have hle : 5 ≤ (minpoly ℚ q).natDegree := hdegree ▸ hn
    exact (linearIndependent_pow q).comp (Fin.castLEEmb hle) (Fin.castLEEmb hle).injective
  let c : Fin 5 → ℚ := ![i, i + j, 2 * i + j - k, i + j, i]
  have hsum : ∑ a : Fin 5, c a • q ^ (a : ℕ) = 0 := by
    simp [c, Fin.sum_univ_succ, Algebra.smul_def]
    field_simp at hrel
    linear_combination hrel
  have hzero := Fintype.linearIndependent_iff.mp hpow c hsum
  have hi : i = 0 := by exact_mod_cast (show (i : ℚ) = 0 from hzero 0)
  have hij : i + j = 0 := by exact_mod_cast (show (i : ℚ) + (j : ℚ) = 0 from hzero 1)
  exact ⟨hi, by simpa only [hi, zero_add] using hij⟩

/-- Every subgroup containing the three rotation differences is dense when the rotation field
has degree greater than four. -/
theorem dense_of_mem_rotation_differences {n : ℕ} (hn : 4 < n.totient) {H : AddSubgroup ℂ}
    (hv : 2 * (1 - Letter.factor n .a) ∈ H)
    (hw : 2 * (1 - (Letter.factor n .a)⁻¹) ∈ H)
    (hd : 2 * (1 - (Letter.factor n .a) ^ 3) ∈ H) : Dense (H : Set ℂ) := by
  obtain ⟨hdet, α, β, hcoord, hind⟩ := rotation_differences_coordinates hn
  exact dense_of_mem_of_independent_coordinates hdet hv hw hd hcoord hind

/-- A dense subgroup with a proper integer height containing both doubled rotation differences
cannot contain the separation between the two physical centers. -/
theorem two_notMem_of_rotation_differences {n : ℕ} (hn : 2 < n.totient)
    {H : AddSubgroup ℂ} {h : H →+ ℤ} (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hv : 2 * (1 - Letter.factor n .a) ∈ H) (hw : 2 * (1 - (Letter.factor n .a)⁻¹) ∈ H) :
    (2 : ℂ) ∉ H := by
  intro h₂
  let q := Letter.factor n .a
  have h₄ : (4 : ℂ) ∈ H := by
    rw [show (4 : ℂ) = 2 + 2 by norm_num]
    exact H.add_mem h₂ h₂
  have hsmul : (2 * q.re : ℝ) • (2 : ℂ) ∈ H := by
    have he : (2 * q.re : ℝ) • (2 : ℂ) = 4 - 2 * (1 - q) - 2 * (1 - q⁻¹) := by
      rw [Complex.real_smul, ← Complex.add_conj, Complex.inv_eq_conj (Letter.norm_factor n .a)]
      ring
    exact he ▸ H.sub_mem (H.sub_mem h₄ hv) hw
  let y : H := ⟨2, h₂⟩
  have hy : y ≠ 0 := by
    intro he
    have he' : (2 : ℂ) = 0 := congrArg (fun z : H ↦ (z : ℂ)) he
    norm_num at he'
  exact ne_irrational_smul_of_ne_zero hdense hproper (x := ⟨_, hsmul⟩) hy
    (irrational_two_mul_re_factor hn) rfl

/-- At cyclotomic degree greater than four, the three rotation differences lie in a dense
additive subgroup with a proper integer height. The third difference has infinite order
modulo the integer span of the first two. -/
theorem exists_dense_addSubgroup_with_proper_height_of_totient_gt_four {n : ℕ}
    (hn : 4 < n.totient) :
    let q := Letter.factor n .a
    let v := 2 * (1 - q)
    let w := 2 * (1 - q⁻¹)
    let d := 2 * (1 - q ^ 3)
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ), Dense (H : Set ℂ) ∧
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      v ∈ H ∧ w ∈ H ∧ d ∈ H ∧
      ∃ α β : ℝ, d = α • v + β • w ∧
        ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w := by
  obtain ⟨hdet, α, β, hcoord, hind⟩ := rotation_differences_coordinates hn
  have hne := nat_smul_ne_of_independent_coordinates hdet hcoord hind
  obtain ⟨H, h, hproper, hv, hw, hd⟩ := exists_addSubgroup_with_proper_height hdet hne
  exact ⟨H, h, dense_of_mem_of_independent_coordinates hdet hv hw hd hcoord hind,
    hproper, hv, hw, hd, α, β, hcoord, hne⟩

end TDCSG.CriticalRadius

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StrideMellinMatrix
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Local factors without number field identifications

At a fixed stride exactly the characters lifted from the surviving period
contribute. Character orthogonality counts the multiplicity of each root
of unity at that period.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Module

namespace TDCSG.Continuation.StrideMellin

open StableStride

variable {d N : ℕ} [NeZero d] [NeZero N]

private theorem fiber (a : ZMod d) (hf : 0 < orderOf a) (w : ℂ) (hw : w ^ orderOf a = 1) :
    #{χ : DirichletCharacter ℂ d | χ a = w} = d.totient / orderOf a := by
  have hn : w ≠ 0 := by
    intro he
    rw [he, zero_pow hf.ne'] at hw
    exact zero_ne_one hw
  have ht (χ : DirichletCharacter ℂ d) :
      (∑ k ∈ range (orderOf a), (χ a / w) ^ k) = if χ a = w then (orderOf a : ℂ) else 0 := by
    split_ifs with h
    · simp [h, div_self hn]
    rw [geom_sum_eq (mt (div_eq_one_iff_eq hn).mp h), div_pow, ← map_pow,
      pow_orderOf_eq_one, map_one, hw]
    simp
  have hc : (#{χ : DirichletCharacter ℂ d | χ a = w} : ℂ) * orderOf a = d.totient := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ d, ∑ k ∈ range (orderOf a), (χ a / w) ^ k := by
        simp only [ht, ← sum_filter, sum_const, nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        simp only [div_pow, ← map_pow, ← sum_div]
        rw [sum_eq_single_of_mem 0 (mem_range.mpr hf)]
        · simp [← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
        intro k hk hk'
        rw [DirichletCharacter.sum_characters_eq_zero ℂ (fun he ↦
          (mem_range.mp hk).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk')
            (orderOf_dvd_iff_pow_eq_one.mpr he))), zero_div]
  exact (Nat.div_eq_of_eq_mul_left hf (by exact_mod_cast hc.symm)).symm

/-- The permutation factor at a unit, including the one-element cycle. -/
theorem local_prod (a : ZMod d) (ha : IsUnit a) (z : ℂ) :
    (∏ χ : DirichletCharacter ℂ d, (1 - z * χ a)) =
      (1 - z ^ orderOf a) ^ (d.totient / orderOf a) := by
  classical
  have hf : 0 < orderOf a := by
    rw [← ha.unit_spec, orderOf_units]
    exact orderOf_pos _
  let : NeZero (orderOf a) := ⟨hf.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (orderOf a)
  have hr (χ : DirichletCharacter ℂ d) (_ : χ ∈ univ) :
      χ a ∈ nthRootsFinset (orderOf a) (1 : ℂ) := by
    rw [mem_nthRootsFinset hf, ← map_pow, pow_orderOf_eq_one, map_one]
  have h := hζ.pow_sub_pow_eq_prod_sub_mul 1 z hf
  rw [one_pow] at h
  rw [← prod_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ d ↦ χ a) hr, h,
    ← prod_pow]
  apply prod_congr rfl
  intro w hw
  have hcount := fiber a hf w ((mem_nthRootsFinset hf 1).mp hw)
  rw [← hcount, ← prod_const]
  apply prod_congr rfl
  intro χ hχ
  rw [(mem_filter.mp hχ).2, mul_comm z]

/-- The observed rank loss discards exactly the factors outside the smaller level. -/
theorem surviving_prod (n : ZMod N) (z : ℂ) :
    (∏ χ : DirichletCharacter ℂ N, (1 - z * coefficient χ n)) =
      ∏ ψ : DirichletCharacter ℂ (period n),
        (1 - z * ψ (ZMod.castHom (period_dvd n) (ZMod (period n)) n)) := by
  let hd := period_dvd n
  symm
  refine Fintype.prod_of_injective (DirichletCharacter.changeLevel hd)
    (DirichletCharacter.changeLevel_injective hd) _ _ ?_ ?_
  · intro χ hχ
    have h : ¬Survives χ n := by
      intro hs
      obtain ⟨_, ψ, hψ⟩ := (χ.mem_conductorSet_iff_conductor_dvd hd).mpr
        ((survives_iff χ n).mp hs)
      exact hχ ⟨ψ, hψ.symm⟩
    rw [coefficient, ite_eq_right h, mul_zero, sub_zero]
  · intro ψ
    have h : Survives (ψ.changeLevel hd) n := by
      rw [survives_iff, ← DirichletCharacter.mem_conductorSet_iff_conductor_dvd _ hd]
      exact ⟨hd, ψ, rfl⟩
    have hl := (restrict_eq n ↑(lift n) n).mp (lift_spec n)
    rw [coefficient_of_lift _ h _ (lift_spec n), DirichletCharacter.changeLevel_eq_cast_of_dvd,
      ← hl, ZMod.castHom_apply]

/-- Local determinant for every stride. At a prime substitute its inverse complex power for
`z` and invert to obtain the Euler factor. -/
theorem local_factor (n : ZMod N) (z : ℂ) :
    let d := period n
    let f := orderOf (ZMod.castHom (period_dvd n) (ZMod d) n)
    LinearMap.det (1 - z • action (ZMod N) n) = (1 - z ^ f) ^ (d.totient / f) := by
  let : NeZero (period n) := ⟨(addOrderOf_pos (stable n)).ne'⟩
  rw [det_wave _ (fun χ ↦ 1 - z * coefficient χ n) (by
    intro χ
    rw [LinearMap.sub_apply, LinearMap.smul_apply, action_wave, smul_smul, sub_smul,
      one_smul, one_apply_eq_self]), surviving_prod]
  exact local_prod _ ((unit_of_period n (period_dvd n)).mpr dvd_rfl) z

/-- The zero extension has trivial local determinant at every nonunit. -/
theorem local_zero {n : ZMod N} (hn : ¬IsUnit n) (z : ℂ) :
    LinearMap.det (1 - z • zeroExtension N n) = 1 := by
  simp [zeroExtension, hn]

variable {s : ℂ}

private theorem euler_line (a : ZMod N →* ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s) * a p)⁻¹) (series a s) := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n ↦ a n / (n : ℂ) ^ s
      map_zero' := by simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
      map_one' := by simp
      map_mul' := fun m n ↦ by
        have h := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s
        rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at h
        rw [Nat.cast_mul, Nat.cast_mul, map_mul, h, mul_div_mul_comm] }
  have hf : HasSum f (series a s) := by
    rw [← hasSum_nat_add_iff' 1, sum_range_one, map_zero, sub_zero]
    refine (hasSum_series a hs).congr_fun fun n ↦ ?_
    change a (↑(n + 1) : ZMod N) / (↑(n + 1) : ℂ) ^ s = _
    simp only [Nat.cast_add_one]
  rw [← hf.tsum_eq]
  refine (EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (f := f) hf.summable.norm).congr_fun fun p ↦ ?_
  change _ = (1 - a p / (p : ℂ) ^ s)⁻¹
  rw [Complex.cpow_neg, mul_comm, div_eq_mul_inv]

/-- The global determinant is the convergent product of inverse local determinants.
This works for every extension, without any irreducibility assumption. -/
theorem euler_product {B : ZMod N →* End ℂ (Space (ZMod N))} (h : Extends B)
    (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
      (LinearMap.det (1 - (p : ℂ) ^ (-s) • B p))⁻¹) (LinearMap.det (matrixSeries B s)) := by
  rw [det_series h hs]
  refine (hasProd_prod (s := univ) fun χ _ ↦ (euler_line (h.eigen χ) hs)).congr_fun ?_
  intro p
  rw [prod_inv_distrib]
  congr 1
  refine det_wave _ _ fun χ ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.smul_apply, h.diagonal, smul_smul, sub_smul,
    one_smul, one_apply_eq_self]
  rfl

end TDCSG.Continuation.StrideMellin

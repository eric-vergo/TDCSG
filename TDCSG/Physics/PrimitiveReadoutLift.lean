/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PrimitiveReadoutModes
public import Mathlib.Data.Nat.Totient

/-!
# Isotropic subspaces at every five-power

For a diagonal phase Ω, the condition A ⟂ ΩA is inherited at the next
power by alternating A and its orthogonal complement on all five modes.
The two ends use A, so the only twisted edge uses the inductive hypothesis.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.ActionReadout

namespace TDCSG.Physics.PrimitiveReadout

open ZMod AddChar

variable {n : ℕ} [NeZero n]

/-- Total isotropy for the form with primitive roots on its diagonal. -/
def Isotropic (A : Submodule ℂ (Space (ZMod n)ˣ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ⟪x, twist wrap y⟫_ℂ = 0

theorem fibre_count (e : ℕ) : Fintype.card (ZMod (5 ^ (e + 1)))ˣ = 5 ^ e * 4 := by
  rw [card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_five]

private lemma fifth_sum (k : ZMod 5) (hk : k ≠ 0) :
    ∑ a : (ZMod 5)ˣ, stdAddChar (k * a.val) = -1 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have he : ∑ j : ZMod 5, stdAddChar (k * j) = 0 :=
    sum_eq_zero_of_ne_one (isPrimitive_stdAddChar 5 hk)
  calc
    _ = ∑ j ∈ Finset.univ.erase (0 : ZMod 5), stdAddChar (k * j) := by
      refine Finset.sum_bij (fun a _ ↦ a.val) (by simp [Units.ne_zero])
        (fun _ _ _ _ h ↦ Units.ext h) ?_ (by intros; rfl)
      intro j hj
      have h : IsUnit j := isUnit_iff_ne_zero.mpr (Finset.mem_erase.mp hj).1
      exact ⟨h.unit, Finset.mem_univ _, h.unit_spec⟩
    _ = -1 := by rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), he]; simp [map_zero_eq_one]

/-- Square roots of the weights 3 + 2 Re z balance the four nontrivial fifth roots. -/
def seed : Space (ZMod 5)ˣ :=
  WithLp.toLp 2 fun a ↦ (Real.sqrt (1 + Complex.normSq (1 + wrap a)) : ℂ)

private lemma seed_weight (a : (ZMod 5)ˣ) :
    seed a * conj (seed a) = 3 + wrap a + conj (wrap a) := by
  simp only [seed, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (add_nonneg zero_le_one (Complex.normSq_nonneg _)), Complex.ofReal_add,
    Complex.ofReal_one, ← Complex.mul_conj, map_add, map_one]
  linear_combination wrap_unit a

private lemma seed_perp : ⟪seed, twist wrap seed⟫_ℂ = 0 := by
  have hs : ∑ a : (ZMod 5)ˣ, wrap a = -1 := by
    simpa [wrap] using fifth_sum 1 (by decide)
  have ht : ∑ a : (ZMod 5)ˣ, wrap a ^ 2 = -1 := by
    simpa [wrap, ← map_nsmul_eq_pow, nsmul_eq_mul] using fifth_sum 2 (by decide)
  have he (a : (ZMod 5)ˣ) :
      twist wrap seed a * conj (seed a) = 3 * wrap a + wrap a ^ 2 + 1 := by
    change wrap a * seed a * conj (seed a) = _
    rw [mul_assoc, seed_weight]
    linear_combination wrap_unit a
  have hc : Fintype.card (ZMod 5)ˣ = 4 := by simpa using fibre_count 0
  simp only [PiLp.inner_apply, RCLike.inner_apply, he, Finset.sum_add_distrib,
    ← Finset.mul_sum, ht, hs, Finset.sum_const, Finset.card_univ, hc]
  norm_num

theorem seed_line : Isotropic (ℂ ∙ seed) ∧ Module.finrank ℂ ↥(ℂ ∙ seed) = 1 := by
  constructor
  · intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have h : twist wrap (b • seed) = b • twist wrap seed := by
      ext i; simp [twist, mul_left_comm]
    rw [h, inner_smul_left, inner_smul_right, seed_perp, mul_zero, mul_zero]
  · apply finrank_span_singleton
    intro h
    have hz : seed 1 = 0 := by rw [h]; rfl
    have hp := Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg (1 + wrap (1 : (ZMod 5)ˣ))))
    exact hp.ne' (Complex.ofReal_eq_zero.mp hz)

/-- The unit residue determined by the low residue and the last base-five digit. -/
def unitLift (hn : 5 ∣ n) (p : Fin 5 × (ZMod n)ˣ) : (ZMod (5 * n))ˣ :=
  unitOfCoprime (p.2.val.val + n * p.1.val) (by
    have hc : (p.2.val.val + n * p.1.val).Coprime n := by
      rw [Nat.coprime_add_mul_left_left, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact p.2.isUnit
    exact Nat.coprime_mul_iff_right.mpr ⟨hc.of_dvd_right hn, hc⟩)

private lemma lift_val (hn : 5 ∣ n) (j : Fin 5) (a : (ZMod n)ˣ) :
    (unitLift hn (j, a)).val.val = a.val.val + n * j.val := by
  apply ZMod.val_natCast_of_lt
  apply Nat.lt_mul_of_div_lt _ (NeZero.pos n)
  rw [Nat.add_mul_div_left _ _ (NeZero.pos n), Nat.div_eq_of_lt a.val.val_lt, zero_add]
  exact j.isLt

lemma unitLift_injective (hn : 5 ∣ n) : Function.Injective (unitLift hn) := by
  rintro ⟨j, a⟩ ⟨k, b⟩ he
  have h := congrArg (fun u : (ZMod (5 * n))ˣ ↦ u.val.val) he
  change (unitLift hn (j, a)).val.val = (unitLift hn (k, b)).val.val at h
  rw [lift_val, lift_val] at h
  have hm := congrArg (· % n) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.val.val_lt,
    Nat.mod_eq_of_lt b.val.val_lt] at hm
  have hab := Units.ext (ZMod.val_injective n hm)
  subst b
  exact Prod.ext (Fin.ext (Nat.mul_left_cancel (NeZero.pos n) (Nat.add_left_cancel h))) rfl

/-- Index the units of 5n by their residue and lift digit. -/
def liftEquiv (hn : 5 ∣ n) (hc : Fintype.card (ZMod (5 * n))ˣ = 5 * Fintype.card (ZMod n)ˣ) :
    Fin 5 × (ZMod n)ˣ ≃ (ZMod (5 * n))ˣ :=
  Equiv.ofBijective (unitLift hn) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨unitLift_injective hn, by simp [hc]⟩)

theorem lift_phase (hn : 5 ∣ n) (hc : Fintype.card (ZMod (5 * n))ˣ = 5 * Fintype.card (ZMod n)ˣ)
    (p : Fin 5 × (ZMod n)ˣ) : wrap (liftEquiv hn hc p) = phase p := by
  change stdAddChar ((p.2.val.val + n * p.1.val : ℕ) : ZMod (5 * n)) = _
  rw [Nat.cast_add, phase]

private abbrev Alternating (A : Submodule ℂ (Space (ZMod n)ˣ)) :=
  A × Aᗮ × A × Aᗮ × A

private def alternate (A : Submodule ℂ (Space (ZMod n)ˣ)) : Alternating A →ₗ[ℂ] Period n where
  toFun x := WithLp.toLp 2 fun p ↦
    ![x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.1.val, x.2.2.2.2.val] p.1 p.2
  map_add' x y := by ext ⟨j, a⟩; fin_cases j <;> rfl
  map_smul' z x := by ext ⟨j, a⟩; fin_cases j <;> rfl

private lemma alternate_injective (A : Submodule ℂ (Space (ZMod n)ˣ)) :
    Function.Injective (alternate A) := by
  intro x y he
  have h (t : Fin 5) (a : (ZMod n)ˣ) := congrArg (fun w : Period n ↦ w (t, a)) he
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact Subtype.ext (PiLp.ext (h 0))
  · exact Subtype.ext (PiLp.ext (h 1))
  · exact Subtype.ext (PiLp.ext (h 2))
  · exact Subtype.ext (PiLp.ext (h 3))
  · exact Subtype.ext (PiLp.ext (h 4))

private lemma alternate_perp {A : Submodule ℂ (Space (ZMod n)ˣ)} (hA : Isotropic A)
    (x y : Alternating A) : ⟪alternate A x, step wrap (alternate A y)⟫_ℂ = 0 := by
  have he (u : A) (v : Aᗮ) : ⟪u.val, v.val⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal A _).mp v.property _ u.property
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_five]
  change ⟪x.1.val, twist wrap y.2.2.2.2.val⟫_ℂ + ⟪x.2.1.val, y.1.val⟫_ℂ +
    ⟪x.2.2.1.val, y.2.1.val⟫_ℂ + ⟪x.2.2.2.1.val, y.2.2.1.val⟫_ℂ +
    ⟪x.2.2.2.2.val, y.2.2.2.1.val⟫_ℂ = 0
  rw [hA _ x.1.property _ y.2.2.2.2.property,
    inner_eq_zero_symm.mp (he y.1 x.2.1), he,
    inner_eq_zero_symm.mp (he y.2.2.1 x.2.2.2.1), he]
  simp

private def install (e : Fin 5 × (ZMod n)ˣ ≃ (ZMod (5 * n))ˣ) :
    Period n →ₗ[ℂ] Space (ZMod (5 * n))ˣ where
  toFun x := WithLp.toLp 2 fun b ↦ coefficients x (e.symm b)
  map_add' x y := by
    have h (a : (ZMod n)ˣ) : fibre (x + y) a = fibre x a + fibre y a := rfl
    ext b
    simp [coefficients, h]
  map_smul' z x := by
    have h (a : (ZMod n)ˣ) : fibre (z • x) a = z • fibre x a := rfl
    ext b
    simp [coefficients, h]

private lemma install_injective (e : Fin 5 × (ZMod n)ˣ ≃ (ZMod (5 * n))ˣ) :
    Function.Injective (install e) := by
  intro x y he
  have h : coefficients x = coefficients y := by
    ext p
    simpa [install] using congrArg (fun w : Space (ZMod (5 * n))ˣ ↦ w (e p)) he
  simpa using congrArg modes h

private lemma install_inner (e : Fin 5 × (ZMod n)ˣ ≃ (ZMod (5 * n))ˣ)
    (he : ∀ p, wrap (e p) = phase p) (x y : Period n) :
    ⟪install e x, twist wrap (install e y)⟫_ℂ = ⟪x, step wrap y⟫_ℂ := by
  calc
    _ = ⟪coefficients x, turn (coefficients y)⟫_ℂ := by
      simp only [PiLp.inner_apply]
      exact (Fintype.sum_equiv e _ _ (fun p ↦ by simp [install, twist, turn, he])).symm
    _ = _ := by rw [← modes_inner, modes_turn, modes_coefficients, modes_coefficients]

/-- The lift preserves the deficit from half the number of fibres. -/
theorem Isotropic.lift {A : Submodule ℂ (Space (ZMod n)ˣ)} (hA : Isotropic A)
    (hn : 5 ∣ n) (hc : Fintype.card (ZMod (5 * n))ˣ = 5 * Fintype.card (ZMod n)ˣ) :
    ∃ B : Submodule ℂ (Space (ZMod (5 * n))ˣ), Isotropic B ∧
      Module.finrank ℂ B = 2 * Fintype.card (ZMod n)ˣ + Module.finrank ℂ A := by
  let e := liftEquiv hn hc
  let f := (install e).comp (alternate A)
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact (install_inner e (lift_phase hn hc) _ _).trans (alternate_perp hA x y)
  · have hi : Function.Injective f := (install_injective e).comp (alternate_injective A)
    rw [LinearMap.finrank_range_of_inj hi]
    have hf := A.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at hf
    simp only [Alternating, Module.finrank_prod]
    omega

/-- The isotropic subspace of dimension half the unit count minus one. -/
theorem isotropic_power (e : ℕ) :
    ∃ A : Submodule ℂ (Space (ZMod (5 ^ (e + 1)))ˣ), Isotropic A ∧
      Module.finrank ℂ A + 1 = 2 * 5 ^ e := by
  induction e with
  | zero => exact ⟨ℂ ∙ seed, seed_line.1, congrArg (· + 1) seed_line.2⟩
  | succ e ih =>
    obtain ⟨A, hA, ha⟩ := ih
    have hd : 5 ∣ 5 ^ (e + 1) := by rw [pow_succ']; exact dvd_mul_right _ _
    have hc : Fintype.card (ZMod (5 * 5 ^ (e + 1)))ˣ =
        5 * Fintype.card (ZMod (5 ^ (e + 1)))ˣ := by
      rw [card_units_eq_totient, ← pow_succ', Nat.totient_prime_pow_succ Nat.prime_five,
        fibre_count]
      ring
    obtain ⟨B, hB, hb⟩ := hA.lift hd hc
    have transfer {k l : ℕ} [NeZero k] [NeZero l] (he : k = l)
        (H : ∃ C : Submodule ℂ (Space (ZMod k)ˣ), Isotropic C ∧
          Module.finrank ℂ C + 1 = 2 * 5 ^ (e + 1)) :
        ∃ C : Submodule ℂ (Space (ZMod l)ˣ), Isotropic C ∧
          Module.finrank ℂ C + 1 = 2 * 5 ^ (e + 1) := by subst l; exact H
    apply transfer (pow_succ' 5 (e + 1)).symm
    refine ⟨B, hB, ?_⟩
    rw [hb, fibre_count]
    conv_rhs => rw [pow_succ]
    omega

end TDCSG.Physics.PrimitiveReadout

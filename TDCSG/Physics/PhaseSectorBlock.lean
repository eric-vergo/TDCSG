/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseSectorRank
public import Mathlib.NumberTheory.LSeries.Convolution

/-!
# A primitive block for each unit character

On the stratum of a divisor `d` of the period, a nonzero value forces the
character to descend modulo `q / d`. This cuts down the interpolation set to
the divisors of `q / ψ.conductor`. It is closed under taking divisors, so we
can invert the triangular convolution there before extending by covariance.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.PhaseSector

variable {q m : ℕ} {a : ZMod q → ℂ} {ψ : DirichletCharacter ℂ q}
  {p : ℕ → ℂ} {S : Finset ℕ}

/-- The coefficient identity is imposed at every positive index. In particular
multiples of the period test the residue zero. -/
def Represents (a : ZMod q → ℂ) (χ : DirichletCharacter ℂ m) (S : Finset ℕ)
    (p : ℕ → ℂ) : Prop :=
  (∀ d ∉ S, p d = 0) ∧
    ∀ n : ℕ, n ≠ 0 → a n = LSeries.convolution p (fun k ↦ χ k) n

/-- Coefficient at `n` of the translate by `d` of the character series.
The zero index is included for periodic extension. -/
def dilate (χ : DirichletCharacter ℂ m) (d n : ℕ) : ℂ :=
  if d ∣ n then χ ↑(n / d) else 0

theorem convolution_eq_sum (χ : DirichletCharacter ℂ m) (hp : ∀ d ∉ S, p d = 0)
    {n : ℕ} (hn : n ≠ 0) :
    LSeries.convolution p (fun k ↦ χ k) n = ∑ d ∈ S, p d * dilate χ d n := by
  simp only [LSeries.convolution_def]
  rw [Nat.sum_divisorsAntidiagonal (fun d k ↦ p d * χ k)]
  apply Finset.sum_congr_of_eq_on_inter
  · intro d _ hd
    rw [hp d hd, zero_mul]
  · intro d _ hd
    have h : ¬d ∣ n := fun h ↦ hd (Nat.mem_divisors.mpr ⟨h, hn⟩)
    simp [dilate, h]
  · intro d hd _
    simp [dilate, Nat.dvd_of_mem_divisors hd]

theorem dilate_mul (χ : DirichletCharacter ℂ m) {d k : ℕ} (hk : k.Coprime d)
    (n : ℕ) : dilate χ d (k * n) = χ k * dilate χ d n := by
  by_cases h : d ∣ n
  · simp [dilate, hk.symm.dvd_mul_left, h, Nat.mul_div_assoc k h]
  · simp [dilate, hk.symm.dvd_mul_left, h]

private theorem dilate_periodic (χ : DirichletCharacter ℂ m) {d : ℕ}
    (hd : d ∣ q) (hm : m ∣ q / d) : Function.Periodic (dilate χ d) q := by
  intro n
  rw [add_comm]
  have he : (↑(q / d) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hm
  simp [dilate, Nat.dvd_add_right hd, Nat.add_div_of_dvd_right hd, he]

/-- For a fixed character, convolution is injective even without a common
support bound. -/
theorem Represents.unique {χ : DirichletCharacter ℂ m} {T : Finset ℕ} {r : ℕ → ℂ}
    (hp : Represents a χ S p) (hr : Represents a χ T r) (hs : 0 ∉ S) (ht : 0 ∉ T) :
    p = r := by
  let f := toArithmeticFunction (fun n : ℕ ↦ χ n)
  have hf : IsUnit f := ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by
    simp [f, toArithmeticFunction])
  have he : toArithmeticFunction p * f = toArithmeticFunction r * f := by
    apply ArithmeticFunction.ext
    intro n
    by_cases hn : n = 0
    · simp [hn]
    exact (hp.2 n hn).symm.trans (hr.2 n hn)
  funext n
  by_cases hn : n = 0
  · subst n
    rw [hp.1 0 hs, hr.1 0 ht]
  simpa [toArithmeticFunction, hn] using
    congrArg (fun g : ArithmeticFunction ℂ ↦ g n) (hf.mul_right_cancel he)

variable [NeZero q]

/-- A nonzero value on the orbit of `d` forces a conductor bound. -/
theorem Eigen.dvd_of_ne_zero (h : Eigen a ψ) {d : ℕ} (hd : d ∣ q) (ha : a d ≠ 0) :
    d ∣ q / ψ.conductor := by
  rw [Nat.dvd_div_iff_mul_dvd ψ.conductor_dvd_level, mul_comm, ← Nat.dvd_div_iff_mul_dvd hd]
  apply ψ.conductor_dvd_of_mem_conductorSet
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap (Nat.div_dvd_of_dvd hd)).mpr
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have he : (↑(u : ZMod q).val : ZMod (q / d)) = ↑(1 : ℕ) := by
    rw [ZMod.natCast_val, ← ZMod.unitsMap_val (Nat.div_dvd_of_dvd hd), hu]
    simp
  have he' := ((ZMod.natCast_eq_natCast_iff ..).mp he).mul_right' d
  rw [Nat.div_mul_cancel hd, one_mul, ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_mul, ZMod.natCast_zmod_val] at he'
  apply Units.ext
  rw [MulChar.coe_toUnitHom, Units.val_one]
  exact mul_right_cancel₀ ha (by rw [← h, he', one_mul])

/-- The admissible divisor values determine the whole eigenvector. -/
theorem Eigen.ext {b : ZMod q → ℂ} (ha : Eigen a ψ) (hb : Eigen b ψ)
    (h : ∀ d ∈ (q / ψ.conductor).divisors, a d = b d) : a = b := by
  funext x
  obtain ⟨d, hd, u, hu, rfl⟩ := ZMod.eq_unit_mul_divisor x
  rw [← hu.unit_spec, ha, hb]
  by_cases he : d ∣ q / ψ.conductor
  · have hp := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) ψ.conductor_dvd_level)
      (Nat.pos_of_ne_zero ψ.conductor_ne_zero)
    rw [h d (Nat.mem_divisors.mpr ⟨he, hp.ne'⟩)]
  · rw [not_ne_iff.mp (mt (ha.dvd_of_ne_zero hd) he), not_ne_iff.mp (mt (hb.dvd_of_ne_zero hd) he)]

/-- Coefficients of the primitive character times a polynomial with the
canonical support bound, evaluated on the residue register. -/
def block (ψ : DirichletCharacter ℂ q) (p : ℕ → ℂ) (x : ZMod q) : ℂ :=
  ∑ d ∈ (q / ψ.conductor).divisors, p d * dilate ψ.primitiveCharacter d x.val

omit [NeZero q] in
theorem block_natCast (ψ : DirichletCharacter ℂ q) (p : ℕ → ℂ) (n : ℕ) :
    block ψ p n =
      ∑ d ∈ (q / ψ.conductor).divisors, p d * dilate ψ.primitiveCharacter d n := by
  unfold block
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have h := Nat.dvd_of_mem_divisors hd
  have hdq := h.trans (Nat.div_dvd_of_dvd ψ.conductor_dvd_level)
  have hf : ψ.conductor ∣ q / d := by
    rw [Nat.dvd_div_iff_mul_dvd hdq, mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd ψ.conductor_dvd_level).mp h
  rw [ZMod.val_natCast, (dilate_periodic ψ.primitiveCharacter hdq hf).map_mod_nat]

theorem eigen_block (ψ : DirichletCharacter ℂ q) (p : ℕ → ℂ) : Eigen (block ψ p) ψ := by
  intro u x
  have hu : ψ u = ψ.primitiveCharacter ↑(u : ZMod q).val := by
    simpa only [ψ.changeLevel_primitiveCharacter, ZMod.cast_eq_val] using
      ψ.primitiveCharacter.changeLevel_eq_cast_of_dvd ψ.conductor_dvd_level u
  have he : (u : ZMod q) * x = ↑((u : ZMod q).val * x.val) := by simp
  rw [he, block_natCast, hu]
  unfold block
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have h := (Nat.dvd_of_mem_divisors hd).trans (Nat.div_dvd_of_dvd ψ.conductor_dvd_level)
  rw [dilate_mul _ ((ZMod.val_coe_unit_coprime u).of_dvd_right h), mul_left_comm]

omit [NeZero q] in
theorem block_represents (hp : ∀ d ∉ (q / ψ.conductor).divisors, p d = 0) :
    Represents (block ψ p) ψ.primitiveCharacter (q / ψ.conductor).divisors p :=
  ⟨hp, fun n hn ↦ (block_natCast ψ p n).trans (convolution_eq_sum _ hp hn).symm⟩

theorem Represents.eq_block
    (hp : Represents a ψ.primitiveCharacter (q / ψ.conductor).divisors p) :
    a = block ψ p := by
  funext x
  have hn : x.val + q ≠ 0 := (Nat.add_pos_right _ (NeZero.pos q)).ne'
  simpa using (hp.2 _ hn).trans ((block_represents hp.1).2 _ hn).symm

/-- Every unit eigenspace consists exactly of finite translates of its primitive
character. The bound is sharp since every supported polynomial yields a block. -/
theorem eigen_iff_represents :
    Eigen a ψ ↔ ∃! p, Represents a ψ.primitiveCharacter (q / ψ.conductor).divisors p := by
  constructor
  · intro ha
    let f := toArithmeticFunction (fun n : ℕ ↦ ψ.primitiveCharacter n)
    have hf : IsUnit f := ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by
      simp [f, toArithmeticFunction])
    let g := toArithmeticFunction (fun n : ℕ ↦ a n)
    let b := g * ↑hf.unit⁻¹
    have hb : b * f = g := by
      dsimp only [b]
      rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
    let S := (q / ψ.conductor).divisors
    let p : ℕ → ℂ := fun d ↦ if d ∈ S then b d else 0
    have hp : ∀ d ∉ S, p d = 0 := fun d hd ↦ ite_eq_right hd
    have he : a = block ψ p := by
      apply ha.ext (eigen_block ψ p)
      intro n hn
      have hn' := (Nat.pos_of_mem_divisors hn).ne'
      rw [(block_represents hp).2 n hn']
      have h : a n = LSeries.convolution b (fun k ↦ ψ.primitiveCharacter k) n := by
        rw [LSeries.convolution, ArithmeticFunction.toArithmeticFunction_eq_self]
        change a n = (b * f) n
        rw [hb]
        simp [g, toArithmeticFunction, hn']
      rw [h]
      simp only [LSeries.convolution_def]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hd : ij.1 ∈ S := Nat.mem_divisors.mpr
        ⟨(dvd_of_mul_right_eq _ (Nat.mem_divisorsAntidiagonal.mp hij).1).trans
          (Nat.dvd_of_mem_divisors hn), (Nat.mem_divisors.mp hn).2⟩
      simp [p, hd]
    have hrep := he.symm ▸ block_represents (ψ := ψ) hp
    have hs : 0 ∉ S := fun h ↦ (Nat.lt_irrefl _) (Nat.pos_of_mem_divisors h)
    exact ⟨p, hrep, fun _ hr ↦ hr.unique hrep hs hs⟩
  · rintro ⟨p, hp, -⟩
    rw [hp.eq_block]
    exact eigen_block ψ p

/-- The unit matrix has rank one precisely for a single primitive block. -/
theorem phase_rank_one_iff_block (ha : a ≠ 0) :
    (phase a).rank = 1 ↔ ∃! ψ : DirichletCharacter ℂ q,
      ∃! p, Represents a ψ.primitiveCharacter (q / ψ.conductor).divisors p := by
  simp_rw [phase_rank_one_iff_eigen ha, eigen_iff_represents]

/-- A polynomial of arbitrary positive support times a character of *any*
modulus has proportional unit rows whenever its coefficients have period `q`.
Lift the row index to a unit modulo the period times every support index. -/
theorem Represents.phase_rank_one {χ : DirichletCharacter ℂ m}
    (hp : Represents a χ S p) (hS : 0 ∉ S) (ha : a ≠ 0) : (phase a).rank = 1 := by
  rw [phase_rank_one_iff ha]
  intro u
  let M := q * ∏ d ∈ S, d
  have hm : q ∣ M := dvd_mul_right _ _
  have hM : NeZero M :=
    ⟨mul_ne_zero (NeZero.ne q) (Finset.prod_ne_zero_iff.mpr fun d hd e ↦ hS (e ▸ hd))⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hm u
  let k := (v : ZMod M).val + M
  have hk : k ≠ 0 := (Nat.add_pos_right _ (NeZero.pos M)).ne'
  have hku : (k : ZMod q) = u := by
    rw [show k = _ + M from rfl, Nat.cast_add, (ZMod.natCast_eq_zero_iff ..).mpr hm,
      add_zero, ZMod.natCast_val, ← ZMod.unitsMap_val hm, hv]
  have hc : k.Coprime M := (ZMod.isUnit_iff_coprime k M).mp (by simp [k])
  refine ⟨χ k, fun x ↦ ?_⟩
  let n := x.val + q
  have hn : n ≠ 0 := (Nat.add_pos_right _ (NeZero.pos q)).ne'
  have hx : (n : ZMod q) = x := by simp [n]
  have he : a ↑(k * n) = χ k * a n := by
    rw [hp.2 _ (mul_ne_zero hk hn), hp.2 n hn, convolution_eq_sum _ hp.1 (mul_ne_zero hk hn),
      convolution_eq_sum _ hp.1 hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdM : d ∣ M := (Finset.dvd_prod_of_mem id hd).trans (dvd_mul_left _ _)
    rw [dilate_mul _ (hc.of_dvd_right hdM), mul_left_comm]
  simpa only [Nat.cast_mul, hku, hx] using he

/-- Allowing other moduli or longer polynomials does not enlarge the family. -/
theorem phase_rank_one_iff_represents (ha : a ≠ 0) :
    (phase a).rank = 1 ↔ ∃ m : ℕ, m ≠ 0 ∧ ∃ (χ : DirichletCharacter ℂ m)
      (S : Finset ℕ) (p : ℕ → ℂ), 0 ∉ S ∧ Represents a χ S p := by
  constructor
  · intro h
    obtain ⟨ψ, ⟨p, hp, -⟩, -⟩ := (phase_rank_one_iff_block ha).mp h
    exact ⟨_, ψ.conductor_ne_zero, _, _, _,
      fun h ↦ (Nat.lt_irrefl _) (Nat.pos_of_mem_divisors h), hp⟩
  · rintro ⟨m, -, χ, S, p, hS, hp⟩
    exact hp.phase_rank_one hS ha

end TDCSG.Physics.PhaseSector

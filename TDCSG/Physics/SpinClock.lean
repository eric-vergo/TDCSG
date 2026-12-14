/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinClockTransport
public import TDCSG.Physics.SpinClockBound
public import TDCSG.Physics.SpinClockEffect

/-!
# Sharp odd clock dimension

A fixed real frequency per basis vector, a unit input and a fixed positive
operator-valued measurement suffice. A single outcome on finitely many ticks
already gives the lower bound. No assumption of locality is made.
-/

@[expose] public section

open ZMod Finset Complex Matrix TDCSG.Continuation
open scoped Real ComplexConjugate ComplexOrder

namespace TDCSG.Physics.SpinClock

noncomputable section

variable {N M : ℕ} [NeZero N] {V : Type*} [Fintype V]

namespace Design

variable [DecidableEq V] (D : Design M V)

/-- Degree-weighted pure state, in angular frequency units π/N. -/
def state (N : ℕ) (t : ℝ) (v : V) : ℂ :=
  wave N (D.freq v) t * Real.sqrt (D.degree v) / Real.sqrt (2 * M : ℝ)

omit [NeZero N] in
private theorem axis_amp (v : V) (t : ℝ) :
    star (D.axis v) ⬝ᵥ D.state N t =
      wave N (D.freq v) t / Real.sqrt (2 * M : ℝ) := by
  have hv : (Real.sqrt (D.degree v) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (D.degree_pos v))).ne'
  rw [dotProduct, sum_eq_single v]
  · simp only [Pi.star_apply, axis, star_def, ite_true, map_inv₀, conj_ofReal, state]
    field_simp
  · intro w _ hw
    simp [axis, hw.symm]
  · simp

omit [NeZero N] in
private theorem outer_amp (v w : V) (t : ℝ) :
    star (D.state N t) ⬝ᵥ (outer (D.axis v) (D.axis w) *ᵥ D.state N t) =
      conj (wave N (D.freq v) t) * wave N (D.freq w) t / (2 * M) := by
  have h : star (D.state N t) ⬝ᵥ D.axis v = conj (star (D.axis v) ⬝ᵥ D.state N t) := by
    simp [dotProduct, mul_comm]
  rw [outer, vecMulVec_mulVec, dotProduct_smul, h, axis_amp, axis_amp]
  change _ * _ = _
  rw [MulOpposite.unop_op, map_div₀, conj_ofReal, div_mul_div_comm, ← sq, ← ofReal_pow,
    Real.sq_sqrt (by positivity), ofReal_mul, ofReal_ofNat, ofReal_natCast]

omit [Fintype V] [DecidableEq V] in
private theorem pair_wave (N : ℕ) (t : ℝ) (i : Fin M) :
    conj (wave N (D.freq (D.src i)) t) * wave N (D.freq (D.dst i)) t =
      wave N (2 * i.val + 1) t := by
  rw [D.gap, wave, wave, wave, ← exp_conj, ← exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_natCast, conj_ofReal, conj_I, Nat.cast_add]
  ring

private theorem born_edge (hM : 0 < M) (ε t : ℝ) (j : ZMod N) (i : Fin M) :
    star (D.state N t) ⬝ᵥ (edge (D.axis (D.src i)) (D.axis (D.dst i))
      (2 * M * ε) (label j i) *ᵥ D.state N t) =
      (M : ℂ)⁻¹ + ε * (harmonic j t i + conj (harmonic j t i)) := by
  have hs (v : V) : conj (wave N (D.freq v) t) * wave N (D.freq v) t = 1 := by
    rw [conj_mul', norm_wave]; norm_num
  have hw := congrArg (starRingEnd ℂ) (D.pair_wave N t i)
  rw [map_mul, starRingEnd_self_apply, mul_comm] at hw
  simp only [edge, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, outer_amp, hs, pair_wave, hw, harmonic, map_mul, ofReal_mul,
    ofReal_ofNat, ofReal_natCast]
  have h : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp
  ring

/-- The Born law is exactly the entire site's restriction to real time. -/
theorem born (h : N = 2 * M + 1) (hM : 0 < M) (ε t : ℝ) (j : ZMod N) :
    star (D.state N t) ⬝ᵥ (D.effect ε j *ᵥ D.state N t) = SpinGerm.site ε t j := by
  rw [effect, smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum,
    synthesis h, div_eq_inv_mul]
  simp only [born_edge D hM, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne' : (M : ℂ) ≠ 0), ← mul_sum]

theorem unit (h : N = 2 * M + 1) (hM : 0 < M) (t : ℝ) :
    star (D.state N t) ⬝ᵥ D.state N t = 1 := by
  have he := SpinGerm.mass N 0 t
  simp only [← born D h hM, ← dotProduct_sum, ← sum_mulVec, D.complete h, one_mulVec] at he
  exact he

end Design

/-- Pure unitary evolution in a fixed energy basis. -/
def evolve (f : V → ℝ) (a : V → ℂ) (t : ℝ) (v : V) :=
  exp ((f v : ℂ) * I * t) * a v

/-- A clock with fixed detectors, specified in a Hamiltonian eigenbasis. -/
def Prepares (N : ℕ) [NeZero N] (ε : ℝ) (V : Type*) [Fintype V] [DecidableEq V]
    (covariant : Bool) : Prop :=
  ∃ (f : V → ℝ) (a : V → ℂ) (E : ZMod N → Matrix V V ℂ),
    (covariant = true → ∃ g : V → ZMod N, ∀ j l v w,
      E (j + l) v w = stdAddChar ((g v - g w) * l) * E j v w) ∧
    star a ⬝ᵥ a = 1 ∧ (∀ j, (E j).PosSemidef) ∧ ∑ j, E j = 1 ∧
      ∀ t : ℝ, ∀ j, star (evolve f a t) ⬝ᵥ (E j *ᵥ evolve f a t) = SpinGerm.site ε t j

theorem Design.prepares [DecidableEq V] (D : Design M V) (h : N = 2 * M + 1)
    (hM : 0 < M) {ε : ℝ} (hε : 2 * (M : ℝ) * |ε| ≤ 1) (covariant : Bool) :
    Prepares N ε V covariant := by
  refine ⟨fun v ↦ π * D.freq v / N, D.state N 0, D.effect ε,
    fun _ ↦ ⟨D.color N, D.covariance h ε⟩, D.unit h hM 0, D.positive hε,
    D.complete h ε, fun t j ↦ ?_⟩
  have he : evolve (fun v ↦ π * D.freq v / N) (D.state N 0) t = D.state N t := by
    funext v
    simp only [evolve, Design.state, wave, ofReal_zero, mul_zero, zero_mul, zero_div, exp_zero,
      one_mul, ofReal_div, ofReal_mul, ofReal_natCast, ← mul_div_assoc]
    ring_nf
  rw [he, D.born h hM]

private theorem record_eq (f : V → ℝ) (a : V → ℂ) (E : Matrix V V ℂ) (n : ℕ) :
    star (evolve f a n) ⬝ᵥ (E *ᵥ evolve f a n) =
      record (fun v ↦ exp (f v * I)) (fun p ↦ conj (a p.1) * E p.1 p.2 * a p.2) n := by
  simp only [record, Fintype.sum_prod_type, mulVec, dotProduct, Pi.star_apply, star_def,
    mul_sum, evolve, map_mul, ← exp_conj, conj_ofReal, conj_I, map_natCast, div_pow, ← exp_nat_mul,
    ofReal_natCast]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  rw [show (f v : ℂ) * -I * n = -(n * (f v * I)) by ring, exp_neg,
    show (f w : ℂ) * I * n = n * (f w * I) by ring]
  ring

theorem Prepares.lower [DecidableEq V] {ε : ℝ} {covariant : Bool}
    (hp : Prepares N ε V covariant)
    (ho : Odd N) (hε : ε ≠ 0) : 2 * (N - 1) ≤ Fintype.card V ^ 2 := by
  obtain ⟨f, a, E, _, _, _, _, h⟩ := hp
  exact dimension ho hε 0 (fun v ↦ exp (f v * I)) (fun _ ↦ exp_ne_zero _)
    (fun p ↦ conj (a p.1) * E 0 p.1 p.2 * a p.2)
    (fun n _ ↦ (h n 0).symm.trans (record_eq _ _ _ n))

/-- The same finite test applies to density matrix input and a single effect.
Neither positivity nor the trace normalization is used in the obstruction. -/
theorem mixed [DecidableEq V] (ho : Odd N) {ε : ℝ} (hε : ε ≠ 0) (j : ZMod N)
    (μ : V → ℂ) (hμ : ∀ v, ‖μ v‖ = 1) (ρ E : Matrix V V ℂ)
    (h : ∀ n : ℕ, n < N + Fintype.card V ^ 2 → SpinGerm.site ε n j =
      (E * (diagonal (fun v ↦ μ v ^ n) * ρ * (diagonal (fun v ↦ μ v ^ n))ᴴ)).trace) :
    2 * (N - 1) ≤ Fintype.card V ^ 2 := by
  apply dimension ho hε j μ (fun v ↦ norm_ne_zero_iff.mp (by rw [hμ]; norm_num))
    (fun p ↦ E p.1 p.2 * ρ p.2 p.1)
  intro n hn
  rw [h n hn, Matrix.trace, record, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  rw [diag_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro w _
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply, star_def,
    map_pow, ← Complex.inv_eq_conj (hμ v), div_pow]
  ring

/-- Exact dimension budget at every nonzero visibility in the closed physical interval. -/
theorem sharp {ε : ℝ} (h : N = 2 * M + 1) (hM : 0 < M)
    (hne : ε ≠ 0) (hε : 2 * (M : ℝ) * |ε| ≤ 1) (d : ℕ) (covariant : Bool) :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
      Fintype.card V ≤ d ∧ Prepares N ε V covariant) ↔ 4 * M ≤ d ^ 2 := by
  constructor
  · rintro ⟨V, _, _, hV, hp⟩
    have hh := (hp.lower ⟨M, h⟩ hne).trans (Nat.pow_le_pow_left hV 2)
    omega
  intro hd
  have he : ∃ m : ℕ, 4 * M ≤ m ^ 2 := ⟨d, hd⟩
  let m := Nat.find he
  have hm : 4 * M ≤ m ^ 2 := Nat.find_spec he
  have hm' : (m - 1) ^ 2 < 4 * M := by
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz ↦ by rw [hz] at hm; simp at hm; omega
    exact lt_of_not_ge (Nat.find_min he (show m - 1 < m by omega))
  obtain ⟨x, y, hs, hx, hp, hxM, hyM⟩ := balanced hM hm hm'
  refine ⟨Fin x ⊕ Fin y, inferInstance, inferInstance, ?_,
    (rectangle hx hp hxM hyM).prepares h hM hε covariant⟩
  simpa [hs] using (show m ≤ d from Nat.find_min' he hd)

end

end TDCSG.Physics.SpinClock

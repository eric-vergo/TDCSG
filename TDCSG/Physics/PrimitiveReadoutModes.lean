/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PrimitiveReadoutMix
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Coefficient space, primitive support and monodromy

At conductor 5n with n a positive power of five, the unit indices are
a + nj for a unit modulo n and j in {0,..., 4}. Nonunit frequencies are 5k.
We use the ordinary counting norm on these coefficient positions.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.ActionReadout

namespace TDCSG.Physics.PrimitiveReadout

open ZMod AddChar

variable {n : ℕ} [NeZero n]

/-- One coefficient for each lift of each unit. -/
abbrev Period (n : ℕ) := Grid (ZMod n)ˣ

/-- One monodromy turn multiplies the coefficient at a + nj by its root of unity. -/
def phase (p : Fin 5 × (ZMod n)ˣ) : ℂ :=
  stdAddChar ((p.2.val.val : ZMod (5 * n)) + ((n * p.1.val : ℕ) : ZMod (5 * n)))

/-- Phase on returning to the same mode. -/
def wrap (a : (ZMod n)ˣ) : ℂ := stdAddChar a.val

/-- Monodromy in the Taylor coefficient norm. -/
def turn (x : Period n) : Period n := WithLp.toLp 2 fun p ↦ phase p * x p

/-- The negative-exponent Fourier coefficients at frequencies divisible by five
vanish. The exponent at a + nj reduces modulo n because the frequency is 5k. -/
def Primitive (x : Period n) : Prop :=
  ∀ k : ZMod n, ∑ a : (ZMod n)ˣ, ∑ j, stdAddChar (-(a.val * k)) * x (j, a) = 0

private lemma orthogonality (t : ZMod n) :
    ∑ k, stdAddChar (t * k) = if t = 0 then (n : ℂ) else 0 := by
  split_ifs with h
  · simp [h, map_zero_eq_one]
  exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)

/-- The fibre trace detects all the forbidden frequencies. -/
theorem primitive_iff (x : Period n) :
    Primitive x ↔ ∀ a, ∑ j, x (j, a) = 0 := by
  simp only [Primitive, ← Finset.mul_sum]
  refine ⟨fun h a ↦ ?_, fun h k ↦ by simp [h]⟩
  have he : ∑ k, stdAddChar (a.val * k) *
      (∑ b : (ZMod n)ˣ, stdAddChar (-(b.val * k)) * ∑ j, x (j, b)) = 0 := by simp [h]
  simp only [Finset.mul_sum, ← mul_assoc, ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul] at he
  rw [Finset.sum_comm] at he
  simp only [Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := Fin 5)),
    ← Finset.sum_mul, orthogonality, sub_eq_zero, Units.val_inj] at he
  simpa [ite_mul, ← Finset.mul_sum, NeZero.ne (n : ℂ)] using he

private lemma character_unit (k : ZMod n) :
    stdAddChar k * conj (stdAddChar k) = 1 := by
  rw [← map_neg_eq_conj, ← map_add_eq_mul, add_neg_cancel, map_zero_eq_one]

theorem wrap_unit (a : (ZMod n)ˣ) : wrap a * conj (wrap a) = 1 :=
  character_unit _

theorem wrap_no_opposites (hn : Odd n) (a b : (ZMod n)ˣ) : wrap a ≠ -wrap b := by
  have hp (c : (ZMod n)ˣ) : wrap c ^ n = 1 := by
    rw [wrap, ← map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero_eq_one]
  intro he
  have h := hp a
  rw [he, hn.neg_pow, hp b] at h
  norm_num at h

lemma scale_char (k : ℕ) [NeZero k] (r : ℕ) :
    stdAddChar ((k * r : ℕ) : ZMod (k * n)) = stdAddChar (r : ZMod n) := by
  rw [stdAddChar_apply, stdAddChar_apply, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  push_cast
  congr 1
  field_simp [NeZero.ne (k : ℂ), NeZero.ne (n : ℂ)]

theorem phase_split (j : Fin 5) (a : (ZMod n)ˣ) :
    phase (j, a) = phase (0, a) * stdAddChar (j.val : ZMod 5) := by
  have he : stdAddChar ((n * j.val : ℕ) : ZMod (5 * n)) = stdAddChar (j.val : ZMod 5) := by
    rw [stdAddChar_apply, stdAddChar_apply, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
    push_cast
    congr 1
    field_simp [NeZero.ne (n : ℂ)]
  simp [phase, map_add_eq_mul, ← he]

theorem phase_fifth (j : Fin 5) (a : (ZMod n)ˣ) : phase (j, a) ^ 5 = wrap a := by
  have he := scale_char (n := n) 5 a.val.val
  rw [ZMod.natCast_zmod_val] at he
  rw [phase, ← map_nsmul_eq_pow, nsmul_eq_mul, mul_add]
  have hz : (5 : ZMod (5 * n)) * n = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (5 * n)
  push_cast
  rw [← mul_assoc, hz, zero_mul, add_zero, wrap]
  simpa using he

private lemma phase_unit (p : Fin 5 × (ZMod n)ˣ) : phase p * conj (phase p) = 1 :=
  character_unit _


/-- A normalized Fourier wave with the local turn phase included in its gauge. -/
def wave (a : (ZMod n)ˣ) (t : Fin 5) : Space (Fin 5) :=
  WithLp.toLp 2 fun j ↦ phase (j, a) ^ t.val / Real.sqrt 5

lemma wave_orthonormal (a : (ZMod n)ˣ) : Orthonormal ℂ (wave a) := by
  rw [orthonormal_iff_ite]
  intro s t
  have h5 : (Real.sqrt 5 : ℂ) * Real.sqrt 5 = 5 := by
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have he (j : Fin 5) : wave a t j * conj (wave a s j) =
      (phase (0, a) ^ t.val * conj (phase (0, a) ^ s.val) / 5) *
        stdAddChar (((t.val : ZMod 5) - (s.val : ZMod 5)) * (j.val : ZMod 5)) := by
    unfold wave
    simp only [map_div₀, Complex.conj_ofReal]
    rw [phase_split j a]
    simp only [mul_pow,
      div_mul_div_comm, h5, map_mul, ← map_nsmul_eq_pow, ← map_neg_eq_conj,
      nsmul_eq_mul, sub_mul]
    rw [sub_eq_add_neg, map_add_eq_mul]
    ring
  simp only [PiLp.inner_apply, RCLike.inner_apply, he, ← Finset.mul_sum]
  have hs (r : ZMod 5) :
      ∑ j : Fin 5, stdAddChar (r * (j.val : ZMod 5)) = if r = 0 then (5 : ℂ) else 0 := by
    have hj (j : Fin 5) : (j.val : ZMod 5) = j := ZMod.natCast_zmod_val (n := 5) j
    simp only [hj]
    simpa using! orthogonality r
  have ht : (t.val : ZMod 5) - (s.val : ZMod 5) = 0 ↔ s = t := by
    rw [sub_eq_zero]
    rw [show (t.val : ZMod 5) = t from ZMod.natCast_zmod_val (n := 5) t,
      show (s.val : ZMod 5) = s from ZMod.natCast_zmod_val (n := 5) s]
    exact eq_comm
  simp only [hs, ht]
  split_ifs with h
  · subst s
    rw [map_pow, ← mul_pow, phase_unit, one_pow]
    norm_num
  simp

/-- The five orthonormal waves at a fixed unit residue. -/
def waves (a : (ZMod n)ˣ) : OrthonormalBasis (Fin 5) ℂ (Space (Fin 5)) :=
  OrthonormalBasis.mk (wave_orthonormal a) (by
    rw [(wave_orthonormal a).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)])

/-- Restriction to the five lifts of one unit residue. -/
def fibre (x : Period n) (a : (ZMod n)ˣ) : Space (Fin 5) :=
  WithLp.toLp 2 fun j ↦ x (j, a)

/-- Analysis in the normalized gauged modes. -/
def modes (x : Period n) : Period n :=
  WithLp.toLp 2 fun p ↦ (waves p.2).repr (fibre x p.2) p.1

/-- Synthesis of the actual coefficient vector. -/
def coefficients (x : Period n) : Period n :=
  WithLp.toLp 2 fun p ↦ (waves p.2).repr.symm (fibre x p.2) p.1

@[simp] theorem modes_coefficients (x : Period n) : modes (coefficients x) = x := by
  ext ⟨t, a⟩
  change (waves a).repr ((waves a).repr.symm (fibre x a)) t = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

@[simp] theorem coefficients_modes (x : Period n) : coefficients (modes x) = x := by
  ext ⟨t, a⟩
  change (waves a).repr.symm ((waves a).repr (fibre x a)) t = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

private lemma fibre_modes (x : Period n) (a : (ZMod n)ˣ) :
    fibre (modes x) a = (waves a).repr (fibre x a) := by ext; rfl

theorem modes_inner (x y : Period n) : ⟪modes x, modes y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have h (v w : Period n) : ⟪v, w⟫_ℂ = ∑ a, ⟪fibre v a, fibre w a⟫_ℂ := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, fibre]
    rw [Finset.sum_comm]
  rw [h, h x]
  simp only [fibre_modes, LinearIsometryEquiv.inner_map_map]

theorem modes_apply (x : Period n) (t : Fin 5) (a : (ZMod n)ˣ) :
    modes x (t, a) = ∑ j, x (j, a) * conj (phase (j, a) ^ t.val / Real.sqrt 5) := by
  change (waves a).repr (fibre x a) t = _
  rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, waves, OrthonormalBasis.coe_mk]
  rfl

theorem primitive_iff_modes (x : Period n) : Primitive x ↔ ∀ a, modes x (0, a) = 0 := by
  rw [primitive_iff]
  simp [modes_apply, ← Finset.sum_mul]

private lemma next_phase (j : Fin 5) (a : (ZMod n)ˣ) (r : ℕ) :
    phase (j, a) * conj (phase (j, a) ^ (r + 1) / Real.sqrt 5) =
    conj (phase (j, a) ^ r / Real.sqrt 5) := by
  rw [pow_succ', map_div₀, map_mul, ← mul_div_assoc, ← mul_assoc, phase_unit, one_mul, map_div₀]

private lemma last_phase (j : Fin 5) (a : (ZMod n)ˣ) :
    phase (j, a) * conj (phase (j, a) ^ 0 / Real.sqrt 5) =
    wrap a * conj (phase (j, a) ^ 4 / Real.sqrt 5) := by
  rw [← phase_fifth j a, pow_succ' _ 4, pow_zero,
    map_div₀, map_div₀, map_one, map_pow, mul_assoc, ← mul_div_assoc (_ ^ 4), ← mul_pow, phase_unit,
    one_pow, one_div]

/-- A genuine coefficient turn becomes the twisted shift, including the wrap. -/
theorem modes_turn (x : Period n) : modes (turn x) = step wrap (modes x) := by
  ext ⟨t, a⟩
  have h (s r : Fin 5) (he : s.val = r.val + 1) :
      modes (turn x) (s, a) = modes x (r, a) := by
    simp only [modes_apply, turn, he]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (phase _), mul_assoc, next_phase]
  fin_cases t
  · change modes (turn x) (0, a) = wrap a * modes x (4, a)
    rw [modes_apply, modes_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change phase (j, a) * x (j, a) * conj (phase (j, a) ^ 0 / Real.sqrt 5) =
      wrap a * (x (j, a) * conj (phase (j, a) ^ 4 / Real.sqrt 5))
    rw [mul_comm (phase _), mul_assoc, last_phase, mul_left_comm]
  · exact h 1 0 rfl
  · exact h 2 1 rfl
  · exact h 3 2 rfl
  · exact h 4 3 rfl

variable {I : Type*}

/-- The physical projection onto the primitive coefficient space. -/
def project (x : Period n) : Period n := coefficients (keep (modes x))

theorem project_primitive (x : Period n) : Primitive (project x) := by
  simp [primitive_iff_modes, project, keep]

/-- Actual translated columns before any observation. -/
def received (c : I → Period n) (z : Fin 3 × I) : Period n := turn^[z.1.val] (c z.2)

/-- The coherent joint decoder criterion on primitive inputs. -/
def Readable (c : I → Period n) : Prop := (∀ i, Primitive (c i)) ∧ Joint (received c)

private theorem joint_modes {J : Type*} (v : Fin 3 × J → Period n) :
    Joint (modes ∘ v) ↔ Joint v := by
  classical
  simp only [Joint, orthonormal_iff_ite, Function.comp_apply, modes_inner]

theorem modes_received (c : I → Period n) :
    modes ∘ received c = outputs wrap (modes ∘ c) := by
  funext ⟨t, i⟩
  fin_cases t <;> simp [received, outputs, Function.iterate_succ_apply', modes_turn]

theorem readable_iff (c : I → Period n) : Readable c ↔ Code wrap (modes ∘ c) := by
  unfold Readable Code
  rw [← joint_modes, modes_received]
  simp only [primitive_iff_modes, Function.comp_apply]

theorem projected_iff (c : I → Period n) :
    Joint (project ∘ received c) ↔ Joint (keep ∘ outputs wrap (modes ∘ c)) := by
  rw [← joint_modes, ← modes_received]
  simp [project, Function.comp_def]

end TDCSG.Physics.PrimitiveReadout

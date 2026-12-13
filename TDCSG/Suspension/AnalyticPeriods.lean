/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.ClockPath

/-!
# The transverse periods of a chord suspension

On the lattice of the unit suspension the transverse coordinate is
`(m,k) ↦ kτ - m`. For irrational slope this map is injective with dense image.
The cover multiplies this coordinate by -5. The displacement of a path of
`k` prescribed words is this period times the full chord vector, at
`m = ⌊x + kτ⌋`.
-/

@[expose] public section

open Function Set TDCSG.Continuation

namespace TDCSG.Suspension

noncomputable section

/-- Transverse displacement in units of the full chord. -/
def transverse (τ : ℝ) : ℤ × ℤ →+ ℝ where
  toFun p := p.2 * τ - p.1
  map_zero' := by simp
  map_add' := by intros; simp; ring

theorem transverse_injective {τ : ℝ} (h : Irrational τ) : Injective (transverse τ) := by
  rintro ⟨m, k⟩ ⟨m', k'⟩ he
  change (k : ℝ) * τ - m = k' * τ - m' at he
  have hk : k = k' := by
    by_contra hn
    apply (h.intCast_mul (sub_ne_zero.mpr hn)).ne_int (m - m')
    push_cast
    linear_combination he
  subst k'
  exact Prod.ext (by exact_mod_cast (sub_right_inj.mp he)) rfl

theorem transverse_dense {τ : ℝ} (h : Irrational τ) : DenseRange (transverse τ) := by
  have hd := (dense_addSubgroupClosure_pair_iff (a := τ) (b := 1)).mpr (by simpa using h)
  apply hd.mono
  change AddSubgroup.closure _ ≤ (transverse τ).range
  rw [AddSubgroup.closure_le, pair_subset_iff]
  exact ⟨⟨(0, 1), by simp [transverse]⟩, ⟨(-1, 0), by simp [transverse]⟩⟩

theorem transverse_cover (m k : ℤ) :
    transverse alpha (-5 * m + 2 * k, k) = -5 * transverse beta (m, k) := by
  simp [transverse]
  linear_combination (k : ℝ) * alpha_add_five_beta

namespace Chord

variable {n : ℕ} (C : Chord n)

/-- The directed full chord. -/
def spanVec : ℂ := (2 * C.half) • C.dir

theorem spanVec_ne : C.spanVec ≠ 0 :=
  smul_ne_zero (by linarith [C.half_pos] : 2 * C.half ≠ 0) C.dir_ne

/-- Planar periods associated to the lattice of the unit torus. -/
def period : ℤ × ℤ →+ ℂ where
  toFun p := transverse C.tau p • C.spanVec
  map_zero' := by simp
  map_add' := by intros; rw [map_add, add_smul]

theorem period_injective (h : Irrational C.tau) : Injective C.period := by
  intro p q he
  exact transverse_injective h (smul_left_injective ℝ C.spanVec_ne he)

theorem iterate_phase {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    C.next^[k] (C.phase x) = C.phase (Int.fract (x + k * C.tau)) := by
  induction k with
  | zero => simp [Int.fract_eq_self.mpr hx]
  | succ k ih =>
    rw [iterate_succ_apply', ih, C.next_phase ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      Int.fract_fract_add, Nat.cast_succ, add_mul, one_mul, add_assoc]

theorem displacement {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    C.point (C.next^[k] (C.phase x)) - C.point (C.phase x) =
      C.period (⌊x + k * C.tau⌋, k) := by
  rw [C.iterate_phase hx]
  simp only [point, phase, ← sub_smul, period, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    transverse, spanVec, smul_smul, Int.fract, Int.cast_natCast]
  congr 1
  ring

theorem path_global_period {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) (z : ℂ) :
    globalWord n (C.path (C.phase x) k) z = z + C.period (⌊x + k * C.tau⌋, k) := by
  rw [C.path_global, C.displacement hx]

end Chord
end
end TDCSG.Suspension

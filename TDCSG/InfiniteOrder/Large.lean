/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.Group
public import TDCSG.InfiniteOrder.Exchange
import Mathlib.NumberTheory.Niven
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Elements of infinite order at large radius

For every `n ≥ 7` there is a radius `R` such that `GG n n r r` has an element of infinite order for
all `r ≥ R`.

Words are read from left to right: the first letter is applied first. Points are written `-1 + P`,
and `z = exp (2πi / n)`, `c = cos (2π / n)`, `μ = 2 + 2c`.

* Far inside both disks every short word acts as a composition of rotations, so the group realises
  there every translation by an element of `2 (1 - z) ℤ[z]` (`TDCSG.Large.Deep`,
  `TDCSG.Large.multipliers`).
* Near the three points `P = r z⁻¹, r, r z` of the left circle the word `b³ a⁻³` is a translation
  that points into both disks (`TDCSG.Large.Inward`). Conjugation by a power of it moves the
  translations above to these points (`TDCSG.Large.Deep.exists_circle`).
* The word `a`, translation by `u₁`, `a`, translation by `u₂`, `a²`, `b³ a⁻³`, `a⁻²`, translation by
  `u₃` then acts on the line `P = r z + s V` as `s ↦ s + 1` for `-μ < s < 0`, where the first two
  turns act and the third does not, and as `s ↦ s - μ` for `0 < s < 1`, where only the third acts
  (`TDCSG.Large.Data.exists_exchange`).
* `μ` is irrational by Niven's theorem, and `TDCSG.orderOf_eq_zero_of_exchange` applies.

## Main statements

* `TDCSG.InfiniteOrder.exists_radius_of_seven_le`: the result for `n ≥ 7`.
-/

open Complex Equiv.Perm Set
open scoped Real ComplexConjugate

namespace TDCSG.Large

/-! ### Points near a circle -/

/-- The squared distance to the centre of a point near the circle. -/
theorem norm_sq_smul_add {e : ℂ} (he : ‖e‖ = 1) (r : ℝ) (o : ℂ) :
    ‖r * e + o‖ ^ 2 = r ^ 2 + 2 * r * (conj e * o).re + ‖o‖ ^ 2 := by
  have h : e.re * e.re + e.im * e.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, he, one_pow]
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im, conj_re, conj_im]
  linear_combination r ^ 2 * h

theorem re_conj_mul_le {e : ℂ} (he : ‖e‖ = 1) (o : ℂ) : (conj e * o).re ≤ ‖o‖ := by
  simpa [he] using re_le_norm (conj e * o)

/-- If the offset `o` points inwards by at least `d + m`, then `r * e + o` lies in the disk of
radius `r - d` once `r` is large. -/
theorem norm_le_sub {e o : ℂ} (he : ‖e‖ = 1) {r d m K : ℝ} (hd : 0 ≤ d)
    (ho : ‖o‖ ≤ K) (h : (conj e * o).re ≤ -(d + m)) (hdr : d ≤ r) (hr : K ^ 2 ≤ 2 * m * r) :
    ‖r * e + o‖ ≤ r - d := by
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [norm_sq_smul_add he]
  have h1 : ‖o‖ ^ 2 ≤ K ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left h (hd.trans hdr)]

/-- If the offset `o` points outwards, then `r * e + o` lies outside the disk of radius `r`. -/
theorem lt_norm {e o : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 ≤ r) (h : 0 < (conj e * o).re) :
    r < ‖r * e + o‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sq_smul_add he]
  have : 0 < ‖o‖ ^ 2 := by
    have : o ≠ 0 := by rintro rfl; simp at h
    positivity
  nlinarith [mul_nonneg hr h.le]

/-- On a line that crosses the circle outwards at `r * e`, the negative side is inside. -/
theorem norm_line_le {e V : ℂ} (he : ‖e‖ = 1) {r t M : ℝ} (hr : 0 ≤ r) (ht : t ≤ 0) (hM : -M ≤ t)
    (h : M * ‖V‖ ^ 2 ≤ 2 * r * (conj e * V).re) : ‖r * e + t * V‖ ≤ r := by
  refine le_of_sq_le_sq ?_ hr
  rw [norm_sq_smul_add he, mul_left_comm, re_ofReal_mul, norm_mul, mul_pow, norm_real,
    Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right hM (sq_nonneg ‖V‖)]

/-! ### The generators -/

variable {n : ℕ} {r : ℝ}

/-- The rotation factor `exp (-2πi / n)`. -/
noncomputable abbrev w (n : ℕ) : ℂ := exp (-(2 * π * I / n))

theorem norm_w (n : ℕ) : ‖w n‖ = 1 := norm_exp_rotationAngle n

theorem w_mul_conj (n : ℕ) : w n * conj (w n) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, norm_w]; simp

theorem permA_pow {P : ℂ} (h : ‖P‖ ≤ r) (k : ℕ) :
    (permA n r ^ k) (-1 + P) = -1 + w n ^ k * P := by
  have : -1 + P ∈ Metric.closedBall leftCenter r := by simpa [leftCenter] using h
  rw [← Equiv.Perm.iterate_eq_pow]
  exact (iterate_diskRotation_of_mem this k).trans (by rw [iterate_rotation]; simp [leftCenter, w])

theorem permA_pow_of_lt {P : ℂ} (h : r < ‖P‖) (k : ℕ) :
    (permA n r ^ k) (-1 + P) = -1 + P := by
  have : -1 + P ∉ Metric.closedBall leftCenter r := by simpa [leftCenter] using h
  rw [← Equiv.Perm.iterate_eq_pow]
  exact iterate_diskRotation_of_notMem this k

theorem permB_pow {P : ℂ} (h : ‖P - 2‖ ≤ r) (k : ℕ) :
    (permB n r ^ k) (-1 + P) = -1 + (2 + w n ^ k * (P - 2)) := by
  have h2 : -1 + P - 1 = P - 2 := by ring
  have : -1 + P ∈ Metric.closedBall rightCenter r := by
    simpa [rightCenter, dist_eq_norm, h2] using h
  rw [← Equiv.Perm.iterate_eq_pow]
  refine (iterate_diskRotation_of_mem this k).trans ?_
  rw [iterate_rotation, rightCenter, h2]
  ring

/-! ### Translations far inside the disks -/

/-- `σ` is a translation of the group at every depth more than some `D` below the left circle. -/
def Deep (n : ℕ) (σ : ℂ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, ∃ g ∈ GG n n r r, ∀ P : ℂ, ‖P‖ ≤ r - D → g (-1 + P) = -1 + (P + σ)

theorem Deep.add {σ τ : ℂ} (hσ : Deep n σ) (hτ : Deep n τ) : Deep n (σ + τ) := by
  obtain ⟨D, hD, h⟩ := hσ
  obtain ⟨E, hE, h'⟩ := hτ
  refine ⟨D + E + ‖σ‖, by positivity, fun r ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := h r
  obtain ⟨k, hk, hk'⟩ := h' r
  refine ⟨k * g, mul_mem hk hg, fun P hP ↦ ?_⟩
  have := norm_add_le P σ
  have := norm_nonneg σ
  rw [Equiv.Perm.mul_apply, hg' P (by linarith), hk' _ (by linarith), add_assoc]

theorem Deep.neg {σ : ℂ} (hσ : Deep n σ) : Deep n (-σ) := by
  obtain ⟨D, hD, h⟩ := hσ
  refine ⟨D + ‖σ‖, by positivity, fun r ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := h r
  refine ⟨g⁻¹, inv_mem hg, fun P hP ↦ ?_⟩
  have := norm_sub_le P σ
  rw [Equiv.Perm.inv_eq_iff_eq, hg' _ (by rw [← sub_eq_add_neg]; linarith)]
  simp

theorem Deep.zero : Deep n 0 := ⟨0, le_rfl, fun r ↦ ⟨1, one_mem _, fun P _ ↦ by simp⟩⟩

/-- Conjugation by the left generator turns a translation. -/
theorem Deep.w_mul {σ : ℂ} (hσ : Deep n σ) : Deep n (w n * σ) := by
  obtain ⟨D, hD, h⟩ := hσ
  refine ⟨D + ‖σ‖, by positivity, fun r ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := h r
  refine ⟨permA n r * g * (permA n r)⁻¹,
    mul_mem (mul_mem (permA_mem_GG n n r r) hg) (inv_mem (permA_mem_GG n n r r)), fun P hP ↦ ?_⟩
  have hn : ‖conj (w n) * P‖ = ‖P‖ := by simp [norm_w]
  have h1 := norm_nonneg σ
  have h2 := norm_add_le (conj (w n) * P) σ
  have h3 : (permA n r)⁻¹ (-1 + P) = -1 + conj (w n) * P := by
    rw [Equiv.Perm.inv_eq_iff_eq, ← pow_one (permA n r), permA_pow (by linarith), pow_one,
      ← mul_assoc, w_mul_conj, one_mul]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3, hg' _ (by linarith), ← pow_one (permA n r),
    permA_pow (by linarith), pow_one, mul_add, ← mul_assoc, w_mul_conj, one_mul]

theorem Deep.conj_w_mul {σ : ℂ} (hσ : Deep n σ) : Deep n (conj (w n) * σ) := by
  obtain ⟨D, hD, h⟩ := hσ
  refine ⟨D + ‖σ‖, by positivity, fun r ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := h r
  refine ⟨(permA n r)⁻¹ * g * permA n r,
    mul_mem (mul_mem (inv_mem (permA_mem_GG n n r r)) hg) (permA_mem_GG n n r r), fun P hP ↦ ?_⟩
  have hn : ‖w n * P‖ = ‖P‖ := by simp [norm_w]
  have h1 := norm_nonneg σ
  have h2 := norm_add_le P (conj (w n) * σ)
  have h4 : ‖conj (w n) * σ‖ = ‖σ‖ := by simp [norm_w]
  have h3 : permA n r (-1 + P) = -1 + w n * P := by
    have := permA_pow (n := n) (r := r) (P := P) (by linarith) 1
    rwa [pow_one, pow_one] at this
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3, hg' _ (by linarith),
    Equiv.Perm.inv_eq_iff_eq]
  have := permA_pow (n := n) (r := r) (P := P + conj (w n) * σ) (by linarith) 1
  rw [pow_one, pow_one] at this
  rw [this, mul_add, ← mul_assoc, w_mul_conj, one_mul]

/-- The multipliers that preserve deep translations form a subring of `ℂ`. -/
def multipliers (n : ℕ) : Subring ℂ where
  carrier := {x | ∀ σ, Deep n σ → Deep n (x * σ)}
  mul_mem' hx hy σ hσ := by rw [mul_assoc]; exact hx _ (hy _ hσ)
  one_mem' σ hσ := by simpa using hσ
  add_mem' hx hy σ hσ := by rw [add_mul]; exact (hx _ hσ).add (hy _ hσ)
  zero_mem' σ _ := by simpa using Deep.zero
  neg_mem' hx σ hσ := by rw [neg_mul]; exact (hx _ hσ).neg

theorem w_mem (n : ℕ) : w n ∈ multipliers n := fun _ ↦ Deep.w_mul
theorem conj_w_mem (n : ℕ) : conj (w n) ∈ multipliers n := fun _ ↦ Deep.conj_w_mul

/-- `b a⁻¹` is a translation. -/
theorem deep_base (n : ℕ) : Deep n (2 * (1 - w n)) := by
  refine ⟨2, by norm_num, fun r ↦ ⟨permB n r * (permA n r)⁻¹,
    mul_mem (permB_mem_GG n n r r) (inv_mem (permA_mem_GG n n r r)), fun P hP ↦ ?_⟩⟩
  have hn : ‖conj (w n) * P‖ = ‖P‖ := by simp [norm_w]
  have h2 := norm_sub_le (conj (w n) * P) 2
  have h3 : (permA n r)⁻¹ (-1 + P) = -1 + conj (w n) * P := by
    rw [Equiv.Perm.inv_eq_iff_eq, ← pow_one (permA n r), permA_pow (by linarith), pow_one,
      ← mul_assoc, w_mul_conj, one_mul]
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [Equiv.Perm.mul_apply, h3, ← pow_one (permB n r), permB_pow (by linarith)]
  linear_combination P * w_mul_conj n

/-! ### Translations at the circle -/

/-- The translation of the word `b³ a⁻³`, first `b³`, then `a⁻³`. -/
noncomputable def step (n : ℕ) : ℂ := 2 * (conj (w n) ^ 3 - 1)

theorem step_apply {P : ℂ} (h₁ : ‖P - 2‖ ≤ r) (h₂ : ‖P + step n‖ ≤ r) :
    ((permA n r ^ 3)⁻¹ * permB n r ^ 3) (-1 + P) = -1 + (P + step n) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, permB_pow h₁, permA_pow h₂, step]
  have : w n ^ 3 * conj (w n) ^ 3 = 1 := by rw [← mul_pow, w_mul_conj, one_pow]
  linear_combination -2 * this

theorem norm_step_le (n : ℕ) : ‖step n‖ ≤ 4 := by
  have h : ‖conj (w n) ^ 3 - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp [norm_w]; norm_num
  rw [step, norm_mul]
  norm_num
  linarith

/-- The directions `e` in which `b³ a⁻³` moves inwards by at least `2δ`. -/
structure Inward (n : ℕ) (δ : ℝ) (e : ℂ) : Prop where
  norm_eq : ‖e‖ = 1
  re_gt : δ < e.re
  step_le : (conj e * step n).re ≤ -(2 * δ)

theorem step_circle {δ K : ℝ} {e o : ℂ} (he : Inward n δ e) (ho : ‖o‖ ≤ K)
    (h : (conj e * o).re ≤ δ) (hr : (K + 4) ^ 2 ≤ 2 * δ * r) (hr0 : 0 ≤ r) :
    ((permA n r ^ 3)⁻¹ * permB n r ^ 3) (-1 + (r * e + o)) = -1 + (r * e + (o + step n)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans ho
  rw [step_apply, add_assoc]
  · rw [add_sub_assoc]
    have := norm_le_sub (o := o - 2) (m := δ) (K := K + 4) he.norm_eq le_rfl
      ((norm_sub_le _ _).trans (by norm_num; linarith)) (r := r) ?_ hr0 hr
    · simpa using this
    · have := he.re_gt
      simp only [mul_sub, sub_re, mul_re, conj_re, conj_im, re_ofNat, im_ofNat] at h ⊢
      linarith
  · rw [add_assoc]
    have := norm_le_sub (o := o + step n) (m := δ) (K := K + 4) he.norm_eq le_rfl
      ((norm_add_le _ _).trans (by linarith [norm_step_le n])) (r := r) ?_ hr0 hr
    · simpa using this
    · rw [mul_add, add_re]
      linarith [he.step_le]

theorem step_pow_circle {δ K : ℝ} {e o : ℂ} (hδ : 0 < δ) (he : Inward n δ e) (ho : ‖o‖ ≤ K)
    (h : (conj e * o).re ≤ δ) (N : ℕ) (hr : (K + 4 * N + 4) ^ 2 ≤ 2 * δ * r) (hr0 : 0 ≤ r) :
    (((permA n r ^ 3)⁻¹ * permB n r ^ 3) ^ N) (-1 + (r * e + o)) =
      -1 + (r * e + (o + N * step n)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans ho
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast at hr
    rw [pow_succ', Equiv.Perm.mul_apply, ih (le_trans (by gcongr; linarith) hr),
      step_circle he (K := K + 4 * N) _ _ (le_trans (by gcongr; linarith) hr) hr0]
    · push_cast; ring_nf
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_natCast]
      nlinarith [norm_step_le n, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [mul_add, add_re, mul_left_comm, ← ofReal_natCast, re_ofReal_mul]
      nlinarith [he.step_le, (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
        mul_le_mul_of_nonneg_left he.step_le (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
        mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hδ.le]

/-- A deep translation is conjugate to a translation at the circle. -/
theorem Deep.exists_circle {σ : ℂ} (hσ : Deep n σ) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ R : ℝ, ∀ r ≥ R, ∃ g ∈ GG n n r r, ∀ e o : ℂ, Inward n δ e → ‖o‖ ≤ K → ‖o + σ‖ ≤ K →
      (conj e * o).re ≤ δ → (conj e * (o + σ)).re ≤ δ →
        g (-1 + (r * e + o)) = -1 + (r * e + (o + σ)) := by
  obtain ⟨D, hD, h⟩ := hσ
  obtain ⟨N, hN⟩ := exists_nat_ge ((δ + D + 1) / (2 * δ))
  rw [div_le_iff₀ (by positivity)] at hN
  set L : ℝ := K + 4 * N + 4
  refine ⟨max D (max (L ^ 2 / (2 * δ)) (L ^ 2 / 2)), fun r hr ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨hDr, hr1, hr2⟩ := hr
  rw [div_le_iff₀ (by positivity)] at hr1 hr2
  have hr0 := hD.trans hDr
  obtain ⟨g, hg, hg'⟩ := h r
  set T := (permA n r ^ 3)⁻¹ * permB n r ^ 3
  have hT : T ^ N ∈ GG n n r r := pow_mem (mul_mem (inv_mem (pow_mem (permA_mem_GG n n r r) _))
    (pow_mem (permB_mem_GG n n r r) _)) _
  refine ⟨(T ^ N)⁻¹ * g * T ^ N, mul_mem (mul_mem (inv_mem hT) hg) hT,
    fun e o he ho ho' h1 h2 ↦ ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans ho
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : ‖r * e + (o + N * step n)‖ ≤ r - D := by
    refine norm_le_sub he.norm_eq hD (m := 1) (K := L) ?_ ?_ hDr (by linarith)
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_natCast]
      nlinarith [norm_step_le n]
    · rw [mul_add, add_re, mul_left_comm, ← ofReal_natCast, re_ofReal_mul]
      nlinarith [mul_le_mul_of_nonneg_left he.step_le hN0]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    step_pow_circle hδ he ho h1 N (by linarith) hr0, hg' _ key, Equiv.Perm.inv_eq_iff_eq,
    step_pow_circle hδ he ho' h2 N (by linarith) hr0]
  ring_nf

/-! ### The exchange -/

/-- The data of the construction. Here `z` is `exp (2πi / n)`, `c` its real part, and `ε` a small
real number that multiplies translations of the group to translations of the group. -/
structure Data (n : ℕ) (z : ℂ) (c ε : ℝ) : Prop where
  conj_eq : conj (w n) = z
  re_eq : z.re = c
  half_lt : 1 / 2 < c
  lt_one : c < 1
  pos : 0 < ε
  small : 100 * ε ≤ 1 - c
  mem : (ε : ℂ) ∈ multipliers n

namespace Data

variable {z : ℂ} {c ε : ℝ} (d : Data n z c ε)

/-- The translation of the exchange. -/
noncomputable def V (z : ℂ) (ε : ℝ) : ℂ := 2 * (1 - z) * ε * (z ^ 2 - z)

/-- The first correction. -/
noncomputable def u₁ (z : ℂ) (c ε : ℝ) : ℂ := -(2 * (1 - z) * ε * (z ^ 2 + (2 + 2 * c : ℝ)))

/-- The second correction. -/
noncomputable def u₂ (z : ℂ) (c ε : ℝ) : ℂ := 2 * (1 - z) * ε * (z + (2 + 2 * c : ℝ))

/-- The last correction. -/
noncomputable def u₃ (n : ℕ) (z : ℂ) (c ε : ℝ) : ℂ :=
  (1 - (2 + 2 * c : ℝ)) * V z ε - z ^ 2 * step n

include d

theorem wz : w n * z = 1 := by rw [← d.conj_eq, w_mul_conj]

theorem norm_z : ‖z‖ = 1 := by rw [← d.conj_eq, RCLike.norm_conj, norm_w]

theorem conj_z : conj z = w n := by rw [← d.conj_eq, conj_conj]

theorem w_eq : w n = 2 * c - z := by
  have h := add_conj z
  rw [d.conj_z, d.re_eq] at h
  push_cast at h
  linear_combination h

theorem z_sq : z ^ 2 = 2 * c * z - 1 := by
  linear_combination -d.wz + z * d.w_eq

theorem re_add_mul (a b : ℝ) : (a + b * z).re = a + b * c := by
  simp [d.re_eq]

theorem w_mul_V : w n * V z ε = (0 : ℝ) + (4 * ε * (1 - c) : ℝ) * z := by
  rw [V]
  push_cast
  linear_combination 2 * (1 - z) * ε * (z - 1) * d.wz - 2 * ε * d.z_sq

theorem re_w_mul_V : (w n * V z ε).re = 4 * ε * (1 - c) * c := by
  rw [d.w_mul_V, d.re_add_mul]; ring

theorem re_u₁ : (u₁ z c ε).re = -(2 * ε * (1 - c) * (1 + 2 * c) ^ 2) := by
  have : u₁ z c ε = (-(2 * ε * (1 + 4 * c)) : ℝ) + (2 * ε * (1 + 4 * c ^ 2) : ℝ) * z := by
    rw [u₁]
    push_cast
    linear_combination 2 * ε * (z - 1 + 2 * c) * d.z_sq
  rw [this, d.re_add_mul]; ring

theorem re_w_mul_u₁ : (w n * u₁ z c ε).re = 2 * ε * (1 - c) := by
  have : w n * u₁ z c ε =
      (-(2 * ε * (4 * c ^ 2 + 2 * c - 1)) : ℝ) + (2 * ε * (1 + 4 * c) : ℝ) * z := by
    rw [u₁]
    push_cast
    linear_combination -(2 * (1 - z) * ε * z) * d.wz - 2 * (1 - z) * ε * (2 + 2 * c) * d.w_eq
      - 2 * ε * (1 + 2 * c) * d.z_sq
  rw [this, d.re_add_mul]; ring

theorem inward_one : Inward n (1 - c) 1 where
  norm_eq := by simp
  re_gt := by have := d.half_lt; simp; linarith
  step_le := by
    have : conj (1 : ℂ) * step n = (-(4 * c + 2) : ℝ) + (2 * (4 * c ^ 2 - 1) : ℝ) * z := by
      rw [step, d.conj_eq, map_one]
      push_cast
      linear_combination 2 * (z + 2 * c) * d.z_sq
    rw [this, d.re_add_mul]
    nlinarith [d.half_lt, d.lt_one, mul_pos (sub_pos.2 d.lt_one) (sub_pos.2 d.half_lt),
      mul_pos (mul_pos (sub_pos.2 d.lt_one) (sub_pos.2 d.half_lt)) (sub_pos.2 d.half_lt)]

theorem inward_z : Inward n (1 - c) z where
  norm_eq := d.norm_z
  re_gt := by rw [d.re_eq]; linarith [d.half_lt]
  step_le := by
    have : conj z * step n = (-(2 + 4 * c) : ℝ) + (4 * c + 2 : ℝ) * z := by
      rw [step, d.conj_eq, d.conj_z]
      push_cast
      linear_combination 2 * z ^ 2 * d.wz - 2 * d.w_eq + 2 * d.z_sq
    rw [this, d.re_add_mul]
    nlinarith [d.half_lt, d.lt_one]

theorem inward_w : Inward n (1 - c) (w n) where
  norm_eq := norm_w n
  re_gt := by rw [d.w_eq]; simp [d.re_eq]; linarith [d.half_lt]
  step_le := by
    have : conj (w n) * step n =
        (-(2 * (4 * c ^ 2 - 1)) : ℝ) + (2 * (8 * c ^ 3 - 4 * c - 1) : ℝ) * z := by
      rw [step, d.conj_eq]
      push_cast
      linear_combination 2 * (z ^ 2 + 2 * c * z + 4 * c ^ 2 - 1) * d.z_sq
    rw [this, d.re_add_mul]
    have h1 := sub_pos.2 d.lt_one
    have h2 := sub_pos.2 d.half_lt
    have h3 : 0 ≤ (1 - c) * (8 * c ^ 3 + 8 * c ^ 2 - 2) := by
      refine mul_nonneg h1.le ?_
      nlinarith [mul_pos h2 h2, mul_pos (mul_pos h2 h2) h2]
    nlinarith

theorem norm_factor (x : ℂ) : ‖2 * (1 - z) * ε * x‖ ≤ 4 * ε * ‖x‖ := by
  have h : ‖1 - z‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [d.norm_z]; norm_num)
  rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg d.pos.le]
  have := d.pos
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  gcongr
  linarith

theorem norm_V_le : ‖V z ε‖ ≤ 8 * ε := by
  refine (d.norm_factor _).trans ?_
  have : ‖z ^ 2 - z‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [d.norm_z]; norm_num)
  nlinarith [d.pos]

theorem norm_mu : ‖((2 + 2 * c : ℝ) : ℂ)‖ ≤ 4 := by
  rw [norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [d.half_lt, d.lt_one]

theorem norm_u₁_le : ‖u₁ z c ε‖ ≤ 20 * ε := by
  rw [u₁, norm_neg]
  refine (d.norm_factor _).trans ?_
  have : ‖z ^ 2 + ((2 + 2 * c : ℝ) : ℂ)‖ ≤ 5 :=
    (norm_add_le _ _).trans (by rw [norm_pow, d.norm_z]; linarith [d.norm_mu])
  nlinarith [d.pos]

theorem deep_factor {x : ℂ} (hx : x ∈ multipliers n) : Deep n (2 * (1 - z) * x) := by
  have hz : z ∈ multipliers n := d.conj_eq ▸ conj_w_mem n
  convert (mul_mem hx (neg_mem hz)) _ (deep_base n) using 1
  linear_combination -(2 * x) * d.wz

theorem z_mem : z ∈ multipliers n := d.conj_eq ▸ conj_w_mem n

theorem mu_mem : ((2 + 2 * c : ℝ) : ℂ) ∈ multipliers n := by
  have : ((2 + 2 * c : ℝ) : ℂ) = 2 + (w n + z) := by
    push_cast; linear_combination -d.w_eq
  rw [this]
  exact add_mem (ofNat_mem _ 2) (add_mem (w_mem n) d.z_mem)

theorem deep_u₁ : Deep n (u₁ z c ε) := by
  rw [u₁, mul_assoc]
  exact (d.deep_factor (mul_mem d.mem (add_mem (pow_mem d.z_mem 2) d.mu_mem))).neg

theorem deep_u₂ : Deep n (u₂ z c ε) := by
  rw [u₂, mul_assoc]
  exact d.deep_factor (mul_mem d.mem (add_mem d.z_mem d.mu_mem))

theorem deep_u₃ : Deep n (u₃ n z c ε) := by
  have : u₃ n z c ε = 2 * (1 - z) * ((1 - (2 + 2 * c : ℝ)) * (ε * (z ^ 2 - z)) +
      z ^ 2 * (1 + z + z ^ 2)) := by
    rw [u₃, V, step, d.conj_eq]; ring
  rw [this]
  exact d.deep_factor (add_mem (mul_mem (sub_mem (one_mem _) d.mu_mem) (mul_mem d.mem
    (sub_mem (pow_mem d.z_mem 2) d.z_mem))) (mul_mem (pow_mem d.z_mem 2)
      (add_mem (add_mem (one_mem _) d.z_mem) (pow_mem d.z_mem 2))))

/-- For `r` large the group contains an element that exchanges two segments of the line through
`-1 + r z` in the direction `V`. -/
theorem exists_exchange : ∃ R : ℝ, ∀ r ≥ R, ∃ g ∈ GG n n r r,
    (∀ s ∈ Ioo (-(2 + 2 * c)) 0,
      g (-1 + r * z + s * V z ε) = -1 + r * z + (s + 1 : ℝ) * V z ε) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1,
      g (-1 + r * z + s * V z ε) = -1 + r * z + (s - (2 + 2 * c) : ℝ) * V z ε := by
  have hδ : 0 < 1 - c := sub_pos.2 d.lt_one
  have hc := d.half_lt
  have hc1 := d.lt_one
  have hε := d.pos
  have hsm := d.small
  set v := V z ε
  set β := (w n * v).re with hβ
  have hβ0 : 0 < β := by rw [hβ, d.re_w_mul_V]; have : 0 < c := by linarith
                         positivity
  obtain ⟨R₁, h₁⟩ := d.deep_u₁.exists_circle hδ 8
  obtain ⟨R₂, h₂⟩ := d.deep_u₂.exists_circle hδ 8
  obtain ⟨R₃, h₃⟩ := d.deep_u₃.exists_circle hδ 8
  set m := 2 * ε * (1 - c) * (1 + 2 * c) ^ 2
  have hm : 0 < m := by have : 0 < 1 + 2 * c := by linarith
                        positivity
  refine ⟨max R₁ (max R₂ (max R₃ (max 0 (max (144 / (2 * (1 - c))) (max (64 / (2 * m))
    (4 * ‖v‖ ^ 2 / (2 * β))))))), fun r hr ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨hr₁, hr₂, hr₃, hr0, hr4, hr5, hr6⟩ := hr
  rw [div_le_iff₀ (by positivity)] at hr4 hr5 hr6
  obtain ⟨τ₁, hτ₁, h₁⟩ := h₁ r hr₁
  obtain ⟨τ₂, hτ₂, h₂⟩ := h₂ r hr₂
  obtain ⟨τ₃, hτ₃, h₃⟩ := h₃ r hr₃
  have hv := d.norm_V_le
  have hu := d.norm_u₁_le
  have hw := norm_w n
  have hwz := d.wz
  -- sizes of the offsets
  have htv (t : ℝ) (ht : |t| ≤ 4) : ‖t * v‖ ≤ 32 * ε := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg t, norm_nonneg v]
  have hre {e o : ℂ} (he : ‖e‖ = 1) (ho : ‖o‖ ≤ 100 * ε) : (conj e * o).re ≤ 1 - c :=
    (re_conj_mul_le he o).trans (ho.trans hsm)
  have hA := permA_mem_GG n n r r
  have hB := permB_mem_GG n n r r
  -- the last three factors
  have tail (t : ℝ) (ht : |t| ≤ 4) (ht' : |t + 1 - (2 + 2 * c)| ≤ 4) :
      τ₃ ((permA n r ^ 2)⁻¹ (((permA n r ^ 3)⁻¹ * permB n r ^ 3)
        (-1 + (r * w n + t * (w n ^ 2 * v))))) =
        -1 + (r * z + (t + 1 - (2 + 2 * c) : ℝ) * v) := by
    have hn : ‖t * (w n ^ 2 * v)‖ = ‖t * v‖ := by simp [hw]
    have h4 : ‖z ^ 2 * step n‖ ≤ 4 := by simpa [d.norm_z] using norm_step_le n
    have ho : ‖t * v + z ^ 2 * step n‖ ≤ 8 := (norm_add_le _ _).trans (by linarith [htv t ht])
    have hr' : (conj z * (t * v + z ^ 2 * step n)).re ≤ -(0 + (1 - c)) := by
      have e : conj z * (z ^ 2 * step n) = conj (w n) * step n := by
        rw [d.conj_z, d.conj_eq]; linear_combination z * step n * hwz
      rw [mul_add, add_re, e]
      linarith [d.inward_w.step_le, hre d.norm_z ((htv t ht).trans (by linarith))]
    have e : t * v + z ^ 2 * step n + u₃ n z c ε = (t + 1 - (2 + 2 * c) : ℝ) * v := by
      rw [u₃]; push_cast; ring
    rw [step_circle d.inward_w (K := 8) (by rw [hn]; linarith [htv t ht])
      (hre hw (by rw [hn]; linarith [htv t ht])) (by linarith) hr0]
    have : (permA n r ^ 2)⁻¹ (-1 + (r * w n + (t * (w n ^ 2 * v) + step n))) =
        -1 + (r * z + (t * v + z ^ 2 * step n)) := by
      rw [Equiv.Perm.inv_eq_iff_eq, permA_pow]
      · linear_combination -(r * w n + step n * (w n * z + 1)) * hwz
      · simpa using norm_le_sub d.norm_z le_rfl ho hr' hr0 (by linarith)
    rw [this, h₃ z _ d.inward_z ho _ (by linarith), e]
    · rw [e]
      exact hre d.norm_z ((htv _ ht').trans (by linarith))
    · rw [e]
      linarith [htv _ ht']
  refine ⟨τ₃ * (permA n r ^ 2)⁻¹ * ((permA n r ^ 3)⁻¹ * permB n r ^ 3) * permA n r ^ 2 * τ₂ *
    permA n r ^ 1 * τ₁ * permA n r ^ 1, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hτ₃
      (inv_mem (pow_mem hA _))) (mul_mem (inv_mem (pow_mem hA _)) (pow_mem hB _)))
      (pow_mem hA _)) hτ₂) (pow_mem hA _)) hτ₁) (pow_mem hA _)
  · -- the first two turns act, the third does not
    obtain ⟨hs1, hs2⟩ := hs
    have hs3 : |s| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have ht3 : |s + (2 + 2 * c)| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hsv := htv s hs3
    have n1 : ‖s * (w n * v)‖ = ‖s * v‖ := by simp [hw]
    have e2 : w n * (s * (w n * v) + u₁ z c ε) + u₂ z c ε =
        (s + (2 + 2 * c) : ℝ) * (w n ^ 2 * v) := by
      simp only [v, V, u₁, u₂]
      push_cast
      linear_combination (-(2 * (1 - z) * ε * z) - 2 * (1 - z) * ε * (2 + 2 * c) *
        (w n * z + 1 - w n)) * hwz
    have n2 : ‖w n * (s * (w n * v) + u₁ z c ε)‖ ≤ 52 * ε := by
      rw [norm_mul, hw, one_mul]
      exact (norm_add_le _ _).trans (by linarith)
    have n3 : ‖(s + (2 + 2 * c) : ℝ) * (w n ^ 2 * v)‖ ≤ 32 * ε := by
      have : ‖(s + (2 + 2 * c) : ℝ) * (w n ^ 2 * v)‖ = ‖(s + (2 + 2 * c) : ℝ) * v‖ := by
        simp [hw]
      rw [this]; exact htv _ ht3
    have n4 : ‖s * (w n * v) + u₁ z c ε‖ ≤ 52 * ε := by
      simpa [hw] using n2
    have s1 : (permA n r ^ 1) (-1 + (r * z + s * v)) = -1 + (r * (1 : ℂ) + s * (w n * v)) := by
      rw [permA_pow]
      · linear_combination r * hwz
      · refine norm_line_le d.norm_z hr0 hs2.le (M := 4) (by linarith) ?_
        rw [d.conj_z]; linarith
    have s2 : (permA n r ^ 1) (-1 + (r * (1 : ℂ) + (s * (w n * v) + u₁ z c ε))) =
        -1 + (r * w n + w n * (s * (w n * v) + u₁ z c ε)) := by
      rw [permA_pow]
      · ring
      · have n5 : ‖s * (w n * v) + u₁ z c ε‖ ≤ 8 := n4.trans (by linarith)
        refine (norm_le_sub (d := 0) (m := m) (by simp) le_rfl n5
          ?_ hr0 (by linarith)).trans (by simp)
        rw [map_one, one_mul, add_re, re_ofReal_mul, d.re_u₁]
        nlinarith
    have s3 : (permA n r ^ 2) (-1 + (r * w n + (s + (2 + 2 * c) : ℝ) * (w n ^ 2 * v))) =
        -1 + (r * w n + (s + (2 + 2 * c) : ℝ) * (w n ^ 2 * v)) := by
      refine permA_pow_of_lt (lt_norm hw hr0 ?_) 2
      have : conj (w n) * ((s + (2 + 2 * c) : ℝ) * (w n ^ 2 * v)) =
          (s + (2 + 2 * c) : ℝ) * (w n * v) := by
        rw [d.conj_eq]; linear_combination (s + (2 + 2 * c) : ℝ) * w n * v * hwz
      rw [this, re_ofReal_mul]
      exact mul_pos (by linarith) hβ0
    simp only [Equiv.Perm.mul_apply (_ * _), Equiv.Perm.mul_apply τ₃]
    rw [add_assoc, s1, h₁ 1 _ d.inward_one (by linarith) (by linarith)
      (hre (by simp) (by linarith)) (hre (by simp) (by linarith)), s2,
      h₂ (w n) _ d.inward_w (by linarith) (by rw [e2]; linarith) (hre hw (by linarith))
      (hre hw (by rw [e2]; linarith)), e2, s3, tail _ ht3 
        (abs_le.2 ⟨by linarith, by linarith⟩)]
    push_cast; ring
  · -- only the third turn acts
    obtain ⟨hs1, hs2⟩ := hs
    have hs3 : |s| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have ht3 : |s - 1| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hsv := htv s hs3
    have e2 : s * v + u₁ z c ε + u₂ z c ε = (s - 1 : ℝ) * v := by
      simp only [v, V, u₁, u₂]; push_cast; ring
    have n4 : ‖s * v + u₁ z c ε‖ ≤ 52 * ε := (norm_add_le _ _).trans (by linarith)
    have n3 := htv _ ht3
    have s1 : (permA n r ^ 1) (-1 + (r * z + s * v)) = -1 + (r * z + s * v) := by
      refine permA_pow_of_lt (lt_norm d.norm_z hr0 ?_) 1
      rw [d.conj_z, mul_left_comm, re_ofReal_mul]
      exact mul_pos hs1 hβ0
    have s2 : (permA n r ^ 1) (-1 + (r * z + (s * v + u₁ z c ε))) =
        -1 + (r * z + (s * v + u₁ z c ε)) := by
      refine permA_pow_of_lt (lt_norm d.norm_z hr0 ?_) 1
      rw [d.conj_z, mul_add, add_re, mul_left_comm, re_ofReal_mul, d.re_w_mul_u₁]
      have := mul_pos hs1 hβ0
      positivity
    have s3 : (permA n r ^ 2) (-1 + (r * z + (s - 1 : ℝ) * v)) =
        -1 + (r * w n + (s - 1 : ℝ) * (w n ^ 2 * v)) := by
      rw [permA_pow]
      · linear_combination r * w n * hwz
      · refine norm_line_le d.norm_z hr0 (by linarith) (M := 4) (by linarith) ?_
        rw [d.conj_z]; linarith
    simp only [Equiv.Perm.mul_apply (_ * _), Equiv.Perm.mul_apply τ₃]
    rw [add_assoc, s1, h₁ z _ d.inward_z (by linarith) (by linarith)
      (hre d.norm_z (by linarith)) (hre d.norm_z (by linarith)), s2,
      h₂ z _ d.inward_z (by linarith) (by rw [e2]; linarith) (hre d.norm_z (by linarith))
      (hre d.norm_z (by rw [e2]; linarith)), e2, s3, tail _ ht3
        (abs_le.2 ⟨by linarith, by linarith⟩)]
    push_cast; ring

end Data

/-- The construction applies to every `n ≥ 7`. -/
theorem exists_data (hn : 7 ≤ n) : ∃ z : ℂ, ∃ ε : ℝ, Data n z (Real.cos (2 * π / n)) ε := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hπ := Real.pi_pos
  have hw : conj (w n) = exp ((2 * π / n : ℝ) * I) := by
    rw [w, ← exp_conj, show -(2 * π * I / n : ℂ) = ((-(2 * π / n) : ℝ) : ℂ) * I by push_cast; ring,
      map_mul, conj_ofReal, conj_I]
    push_cast
    rw [neg_mul_neg]
  have hre : (conj (w n)).re = Real.cos (2 * π / n) := by rw [hw, exp_ofReal_mul_I_re]
  have h1 : 1 / 2 < Real.cos (2 * π / n) := by
    rw [← Real.cos_pi_div_three]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
    rw [div_lt_div_iff₀ hn0 (by norm_num)]
    nlinarith
  have h2 : Real.cos (2 * π / n) < 1 := by
    rw [← Real.cos_zero]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ hn0]; nlinarith
  set c := Real.cos (2 * π / n)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - c) / 100 by linarith)
    (show 2 * c - 1 < 1 by linarith)
  refine ⟨_, (2 * c - 1) ^ m, rfl, hre, h1, h2, pow_pos (by linarith) m, by linarith, ?_⟩
  have h := add_conj (w n)
  rw [← conj_re, hre] at h
  have : ((((2 * c - 1) ^ m : ℝ)) : ℂ) = (w n + conj (w n) - 1) ^ m := by
    rw [h]; push_cast; rfl
  rw [this]
  exact pow_mem (sub_mem (add_mem (w_mem n) (conj_w_mem n)) (one_mem _)) m

theorem irrational_cos (hn : 7 ≤ n) : Irrational (Real.cos (2 * π / n)) := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have h : 3 < (2 / n : ℚ).den := by
    by_contra! h
    have h1 : (2 / n : ℚ) * (2 / n : ℚ).den = (2 / n : ℚ).num := Rat.mul_den_eq_num _
    have h2 : 0 < (2 / n : ℚ).num := Rat.num_pos.2 (by positivity)
    have h3 : (1 : ℚ) ≤ (2 / n : ℚ).num := by exact_mod_cast h2
    have h4 : ((2 / n : ℚ).den : ℚ) ≤ 3 := by exact_mod_cast h
    have h5 : (7 : ℚ) ≤ n := by exact_mod_cast hn
    rw [← h1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
    linarith
  have := irrational_cos_rat_mul_pi h
  convert this using 2
  push_cast; ring

end TDCSG.Large

namespace TDCSG.InfiniteOrder

/-- For `n ≥ 7` the groups `GG n n r r` with `r` large have elements of infinite order. -/
public theorem exists_radius_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    ∃ R : ℝ, ∀ r ≥ R, ∃ g ∈ GG n n r r, orderOf g = 0 := by
  obtain ⟨z, ε, d⟩ := Large.exists_data hn
  obtain ⟨R, h⟩ := d.exists_exchange
  refine ⟨R, fun r hr ↦ ?_⟩
  obtain ⟨g, hg, h1, h2⟩ := h r hr
  have hc := d.half_lt
  have hV : Large.Data.V z ε ≠ 0 := by
    intro h0
    have := d.re_w_mul_V
    rw [h0, mul_zero, zero_re] at this
    have h3 := d.pos
    have h4 := sub_pos.2 d.lt_one
    have h5 : 0 < Real.cos (2 * π / n) := by linarith
    have : 0 < 4 * ε * (1 - Real.cos (2 * π / n)) * Real.cos (2 * π / n) := by positivity
    linarith
  have hirr : Irrational (2 + 2 * Real.cos (2 * π / n)) := by
    have := ((Large.irrational_cos hn).natCast_mul (m := 2) (by norm_num)).natCast_add 2
    exact_mod_cast this
  exact ⟨g, hg, orderOf_eq_zero_of_exchange hV (by linarith) hirr countable_empty
    (fun u hu _ ↦ ⟨1, by rw [pow_one]; exact h1 u hu⟩)
    (fun u hu _ ↦ ⟨1, by rw [pow_one]; exact h2 u hu⟩)⟩

end TDCSG.InfiniteOrder

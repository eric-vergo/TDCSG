/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinMaskWord
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Strict disk registers for spin masks and permutation words

A radial register has one exceptional right-disk test on either side of radius two.
At two an arbitrarily small circle has a marked block of width `N / 2`.
The right powers used to leave the left disk are the two directions of the same half-order
turn, with displacement bounded below uniformly in the right order.
-/

@[expose] public section

open Complex Equiv Filter Metric Set Topology ZMod
open scoped Real

namespace TDCSG.Physics.SpinMask

noncomputable section

variable {N M : ℕ} [NeZero N] {R : ℝ}

/-- A strict left cycle, with no right-rim sites. -/
structure Register (N : ℕ) [NeZero N] (R : ℝ) where
  site : ZMod N → ℂ
  injective : Function.Injective site
  left : ∀ i, dist (site i) leftCenter < R
  clear : ∀ i, dist (site i) rightCenter ≠ R
  step : ∀ i, permA N R (site i) = site (i + 1)

private def point (v : ℂ) (i : ZMod N) : ℂ :=
  leftCenter + v * stdAddChar (-i)

private theorem point_injective {v : ℂ} (hv : v ≠ 0) :
    Function.Injective (point v : ZMod N → ℂ) := by
  intro i j h
  exact neg_injective (injective_stdAddChar
    (mul_left_cancel₀ hv (add_left_cancel h)))

private theorem point_left (v : ℂ) (i : ZMod N) :
    dist (point v i) leftCenter = ‖v‖ := by
  simp [point, dist_eq_norm, stdAddChar_apply]

private theorem point_step {v : ℂ} (hv : ‖v‖ < R) (i : ZMod N) :
    permA N R (point v i) = point v (i + 1) := by
  have hmem : point v i ∈ closedBall leftCenter R :=
    mem_closedBall.mpr ((point_left v i).trans_le hv.le)
  rw [permA_apply, genA, diskRotation_of_mem hmem, rotation]
  simp only [point, add_sub_cancel_left, neg_add, AddChar.map_add_eq_mul]
  have hangle : stdAddChar (-1 : ZMod N) = exp (-(2 * π * I / N)) := by
    rw [← Int.cast_one (R := ZMod N), ← Int.cast_neg, stdAddChar_apply, toCircle_intCast]
    congr 1
    push_cast
    ring
  rw [hangle]
  ring

private theorem dist_sq_right (w : ℂ) :
    dist (leftCenter + w) rightCenter ^ 2 = ‖w‖ ^ 2 + 4 - 4 * w.re := by
  rw [dist_eq_norm, show leftCenter + w - rightCenter = w - 2 by
    unfold leftCenter rightCenter; ring, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq]
  norm_num [Complex.mul_re]
  ring

private theorem norm_char (i : ZMod N) : ‖stdAddChar i‖ = 1 := by
  simp [stdAddChar_apply]

private theorem real_char_lt_one {i : ZMod N} (hi : i ≠ 0) :
    (stdAddChar i).re < 1 := by
  have hn := norm_char i
  have hs := Complex.normSq_apply (stdAddChar i)
  rw [Complex.normSq_eq_norm_sq, hn] at hs
  have hre : (stdAddChar i).re ≤ 1 := by
    have h := Complex.abs_re_le_norm (stdAddChar i)
    rw [hn] at h
    exact (abs_le.mp h).2
  refine lt_of_le_of_ne hre fun he ↦ hi ?_
  apply injective_stdAddChar
  simp only [AddChar.map_zero_eq_one]
  apply Complex.ext
  · simpa using he
  · have : (stdAddChar i).im ^ 2 = 0 := by rw [he] at hs; nlinarith
    exact (mul_self_eq_zero.mp (by simpa only [pow_two] using this)).trans Complex.one_im.symm

private theorem radial_at_tangency (hR : 1 < R) {i : ZMod N}
    (hi : i ≠ 0) :
    (R < 2 → R < dist (point ((2 - R : ℝ) : ℂ) i) rightCenter) ∧
    (2 < R → dist (point ((2 - R : ℝ) : ℂ) i) rightCenter < R) := by
  have hq := real_char_lt_one (neg_ne_zero.mpr hi)
  have he : dist (point ((2 - R : ℝ) : ℂ) i) rightCenter ^ 2 - R ^ 2 =
      4 * (2 - R) * (1 - (stdAddChar (-i)).re) := by
    simp only [point, dist_sq_right, norm_mul, norm_char, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  constructor
  · intro h
    rw [← sq_lt_sq₀ (by linarith) dist_nonneg]
    linarith [mul_pos (show 0 < 4 * (2 - R) by linarith) (sub_pos.mpr hq)]
  · intro h
    rw [← sq_lt_sq₀ dist_nonneg (by linarith)]
    linarith [mul_neg_of_neg_of_pos (show 4 * (2 - R) < 0 by linarith) (sub_pos.mpr hq)]

/-- A radial register for every overlapping radius different from two.
Its width can approach the tangency slack from above. -/
theorem radial_register (hR : 1 < R) (hne : R ≠ 2) {δ : ℝ} (hδ : |2 - R| < δ) :
    ∃ P : Register N R, ∃ v : ℝ,
      P.site 0 = leftCenter + v ∧ (∀ i, dist (P.site i) leftCenter = |v|) ∧
      |v| < δ ∧
      (∀ i, dist (P.site i) rightCenter < R ↔ (R < 2 ↔ i = 0)) := by
  let d : ℝ := 2 - R
  let f (t : ℝ) := d * (1 + t)
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnorm : |d| < min R δ := by
    refine lt_min ?_ hδ
    dsimp [d]
    rw [abs_lt]
    constructor <;> linarith
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), |f t| < min R δ :=
    (show ContinuousAt (fun t ↦ |f t|) 0 by unfold f; fun_prop).eventually
      (gt_mem_nhds (by simpa [f] using hnorm))
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 2 - f t :=
    (show ContinuousAt (fun t ↦ 2 - f t) 0 by unfold f; fun_prop).eventually
      (lt_mem_nhds (by simp [f, d]; linarith))
  have ho : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ZMod N, i ≠ 0 →
      (R < 2 → R < dist (point (f t : ℂ) i) rightCenter) ∧
      (2 < R → dist (point (f t : ℂ) i) rightCenter < R) := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i = 0
    · simp [hi]
    have hc : ContinuousAt (fun t ↦ dist (point (f t : ℂ) i) rightCenter) 0 := by
      unfold point f
      fun_prop
    by_cases hlt : R < 2
    · have hs := (radial_at_tangency hR hi).1 hlt
      filter_upwards [hc.eventually (lt_mem_nhds (by simpa [f, d] using hs))] with t h
      exact fun _ ↦ ⟨fun _ ↦ h, fun ht ↦ (hlt.asymm ht).elim⟩
    · have hs := (radial_at_tangency hR hi).2 (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
      filter_upwards [hc.eventually (gt_mem_nhds (by simpa [f, d] using hs))] with t h
      exact fun _ ↦ ⟨fun ht ↦ (hlt ht).elim, fun _ ↦ h⟩
  obtain ⟨t, ⟨⟨hleft, ht'⟩, hout⟩, hpos⟩ := ((((hl.and ht).and ho).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  have hd' : f t ≠ 0 := mul_ne_zero hd (by linarith [show 0 < t from hpos])
  have hv : ‖(f t : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (lt_min_iff.mp hleft).1
  have hz : point (f t : ℂ) (0 : ZMod N) = leftCenter + f t := by simp [point]
  have hzero : dist (point (f t : ℂ) (0 : ZMod N)) rightCenter = 2 - f t := by
    rw [hz, dist_eq_norm, show leftCenter + (f t : ℂ) - rightCenter =
      ((f t - 2 : ℝ) : ℂ) by push_cast; unfold leftCenter rightCenter; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hzero_lt : dist (point (f t : ℂ) (0 : ZMod N)) rightCenter < R ↔ R < 2 := by
    rw [hzero]
    have ht'' : 0 < t := hpos
    dsimp [f, d]
    constructor <;> intro he
    · by_contra! hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) ht''.le]
    · nlinarith [mul_pos (sub_pos.mpr he) ht'']
  have hzero_ne : dist (point (f t : ℂ) (0 : ZMod N)) rightCenter ≠ R := by
    rw [hzero]
    intro he
    have hh : (2 - R) * t = 0 := by dsimp [f, d] at he; linarith
    exact (mul_ne_zero hd (ne_of_gt hpos)) hh
  refine ⟨⟨point (f t : ℂ), point_injective (Complex.ofReal_ne_zero.mpr hd'),
    fun i ↦ (point_left _ _).trans_lt hv, ?_, point_step hv⟩,
    f t, hz, fun i ↦ by rw [point_left, Complex.norm_real, Real.norm_eq_abs],
    (lt_min_iff.mp hleft).2, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simpa [hi] using hzero_ne
    · rcases hne.lt_or_gt with hr | hr
      · exact ((hout i hi).1 hr).ne'
      · exact ((hout i hi).2 hr).ne
  · intro i
    by_cases hi : i = 0
    · simpa only [hi, iff_true] using hzero_lt
    · rcases hne.lt_or_gt with hr | hr
      · simp [hi, hr, ((hout i hi).1 hr).not_gt]
      · simp [hi, hr.not_gt, (hout i hi).2 hr]

private theorem centered_cos {k : ℕ} (hk : 0 < k) (hN : 2 * k ≤ N) (i : ZMod N) :
    let u := Real.pi / N
    let a := (k - 1 : ℝ) * u
    let b := (k + 1 : ℝ) * u
    (i.val < k → Real.cos a ≤ Real.cos (2 * i.val * u - a)) ∧
    (k ≤ i.val → Real.cos (2 * i.val * u - a) ≤ Real.cos b) := by
  intro u a b
  have hu : 0 < u := div_pos Real.pi_pos (Nat.cast_pos.mpr (NeZero.pos N))
  have huN : N * u = Real.pi := mul_div_cancel₀ _ (NeZero.ne (N : ℝ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (2 : ℝ) * k ≤ N := by exact_mod_cast hN
  have ha : a ≤ Real.pi := by
    dsimp [a]
    nlinarith [mul_nonneg hu.le (show 0 ≤ (N : ℝ) - k + 1 by linarith)]
  constructor
  · intro hi
    have h : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast hi
    rw [← Real.cos_abs (2 * i.val * u - a)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ha
    dsimp [a]
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
  · intro hi
    have h : (k : ℝ) ≤ i.val := by exact_mod_cast hi
    have h' : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.val_lt
    have hb : b ≤ 2 * i.val * u - a := by dsimp [a, b]; nlinarith
    have hd : b ≤ 2 * Real.pi - (2 * i.val * u - a) := by dsimp [a, b]; nlinarith
    by_cases hπ : 2 * i.val * u - a ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [b]; positivity) hπ hb
    rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [b]; positivity) (by linarith) hd

private theorem point_dist_square (t a : ℝ) (i : ZMod N) :
    dist (point (t * exp (a * I)) i) rightCenter ^ 2 =
      t ^ 2 + 4 - 4 * t * Real.cos (2 * i.val * (Real.pi / N) - a) := by
  let θ : ℝ := a - 2 * i.val * (Real.pi / N)
  have h : (t : ℂ) * exp (a * I) * stdAddChar (-i) =
      (t : ℂ) * exp (θ * I) := by
    rw [AddChar.map_neg_eq_inv, stdAddChar_apply, toCircle_apply,
      ← exp_neg, mul_assoc, ← exp_add]
    congr 2
    dsimp [θ]
    push_cast
    ring
  rw [point, h, dist_sq_right, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_re, ← Real.cos_neg, show -θ = 2 * i.val * (Real.pi / N) - a by
      dsimp [θ]; ring]
  ring

/-- At radius two, a circle arbitrarily close to the left centre realizes a centered
marked block whenever its two bounding angular samples straddle the vertical diameter. -/
theorem small_block_register {k : ℕ} (hk : 0 < k) (hN : 2 * k ≤ N)
    (hN' : N ≤ 2 * (k + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Register N 2, (∀ i, dist (P.site i) leftCenter < ε) ∧
      ∀ i, dist (P.site i) rightCenter < 2 ↔ i.val < k := by
  let u := Real.pi / N
  let a := (k - 1 : ℝ) * u
  let b := (k + 1 : ℝ) * u
  have hu : 0 < u := div_pos Real.pi_pos (Nat.cast_pos.mpr (NeZero.pos N))
  have huN : N * u = Real.pi := mul_div_cancel₀ _ (NeZero.ne (N : ℝ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN₂ : (2 : ℝ) * k ≤ N := by exact_mod_cast hN
  have hN₃ : (N : ℝ) ≤ 2 * (k + 1 : ℝ) := by exact_mod_cast hN'
  have ha : 0 < Real.cos a := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hk') hu.le
      linarith [Real.pi_pos]
    · dsimp [a]
      nlinarith [mul_nonneg hu.le (show 0 ≤ (N : ℝ) - 2 * k by linarith)]
  have hb : Real.cos b ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · dsimp [b]
      nlinarith [mul_nonneg hu.le (show 0 ≤ 2 * (k + 1 : ℝ) - N by linarith)]
    · dsimp [b]
      nlinarith [mul_nonneg hu.le (show 0 ≤ (N : ℝ) - (k + 1) by linarith)]
  obtain ⟨t, ht, hlim⟩ := exists_between
    (show (0 : ℝ) < min (min 2 ε) (4 * Real.cos a) by positivity)
  obtain ⟨⟨ht₂, htε⟩, htₐ⟩ := lt_min_iff.mp hlim |>.imp (fun h ↦ lt_min_iff.mp h) id
  let v : ℂ := t * exp (a * I)
  have hv : ‖v‖ = t := by simp [v, abs_of_pos ht]
  have hstat (i : ZMod N) :
      dist (point v i) rightCenter ≠ 2 ∧
      (dist (point v i) rightCenter < 2 ↔ i.val < k) := by
    have hs := point_dist_square t a i
    have hc := centered_cos hk hN i
    by_cases hi : i.val < k
    · have h : dist (point v i) rightCenter < 2 := by
        rw [← sq_lt_sq₀ dist_nonneg (by norm_num)]
        dsimp [v] at *
        rw [hs]
        nlinarith [mul_pos ht (sub_pos.mpr (htₐ.trans_le (mul_le_mul_of_nonneg_left
          (hc.1 hi) (by norm_num))))]
      simp [hi, h, h.ne]
    · have h : 2 < dist (point v i) rightCenter := by
        rw [← sq_lt_sq₀ (by norm_num) dist_nonneg]
        dsimp [v] at *
        rw [hs]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le ((hc.2 (not_lt.mp hi)).trans hb)]
      simp [hi, h.ne', h.not_gt]
  exact ⟨⟨point v, point_injective (norm_pos_iff.mp (hv.symm ▸ ht)),
    fun i ↦ (point_left v i).trans_lt (hv.symm ▸ ht₂),
    fun i ↦ (hstat i).1, point_step (hv.symm ▸ ht₂)⟩,
    fun i ↦ (point_left v i).trans_lt (hv.symm ▸ htε), fun i ↦ (hstat i).2⟩

/-- The actual plane rotation has period dividing its specified order. -/
theorem diskPerm_pow_order {n : ℕ} (hn : n ≠ 0) (c : ℂ) (r : ℝ) :
    diskPerm n c r ^ n = 1 := by
  apply Perm.ext
  intro z
  change ((diskPerm n c r ^ n : Perm ℂ) : ℂ → ℂ) z = z
  rw [Perm.coe_pow]
  exact congrFun (iterate_diskRotation_self hn c r) z

/-- A power acts rigidly on the disk, including points on its rim. -/
theorem diskPerm_pow_apply_of_mem {n : ℕ} {c z : ℂ} {r : ℝ}
    (hz : z ∈ closedBall c r) (k : ℕ) :
    (diskPerm n c r ^ k) z = c + exp (-(2 * π * I / n)) ^ k * (z - c) := by
  rw [Perm.coe_pow]
  exact (iterate_diskRotation_of_mem hz k).trans (iterate_rotation n c z k)

/-- A signed power is locally continuous away from the disk rim. -/
theorem diskPerm_continuousAt_zpow {n : ℕ} (hn : n ≠ 0) {c z : ℂ} {r : ℝ}
    (hz : dist z c ≠ r) (k : ℤ) :
    ContinuousAt ((diskPerm n c r ^ k : Perm ℂ) : ℂ → ℂ) z := by
  have hk : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn)
  rw [zpow_eq_zpow_emod' _ (diskPerm_pow_order hn c r),
    ← Int.toNat_of_nonneg hk, zpow_natCast]
  by_cases h : dist z c < r
  · apply ContinuousAt.congr (f := fun x : ℂ ↦
      c + exp (-(2 * π * I / n)) ^ (k % (n : ℤ)).toNat * (x - c)) (by fun_prop)
    have he : ∀ᶠ x in 𝓝 z, dist x c < r :=
      (show ContinuousAt (fun x : ℂ ↦ dist x c) z by fun_prop).eventually (gt_mem_nhds h)
    filter_upwards [he] with x hx
    exact (diskPerm_pow_apply_of_mem (mem_closedBall.mpr hx.le) _).symm
  · have h' : r < dist z c := lt_of_le_of_ne (le_of_not_gt h) hz.symm
    apply ContinuousAt.congr (f := id) continuousAt_id
    have he : ∀ᶠ x in 𝓝 z, r < dist x c :=
      (show ContinuousAt (fun x : ℂ ↦ dist x c) z by fun_prop).eventually (lt_mem_nhds h')
    filter_upwards [he] with x hx
    exact (Perm.pow_apply_eq_self_of_apply_eq_self
      (diskRotation_of_notMem (by simpa [mem_closedBall] using hx.not_ge)) _).symm

/-- Both directions of the half-order right power. -/
def rightPower (M : ℕ) (R : ℝ) : Perm ℂ := permB M R ^ (M / 2)

/-- Positive completion gives the inverse right power on the plane. -/
theorem rightPower_inv (hM : M ≠ 0) :
    (rightPower M R)⁻¹ = permB M R ^ (M - M / 2) := by
  apply inv_eq_of_mul_eq_one_left
  rw [rightPower, ← pow_add, Nat.sub_add_cancel (by omega),
    show permB M R ^ M = 1 from diskPerm_pow_order hM _ _]

/-- A forward or backward half-order move preserves right distance on and off the disk. -/
theorem rightPower_dist (hM : M ≠ 0) (z : ℂ) :
    dist (rightPower M R z) rightCenter = dist z rightCenter ∧
    dist ((rightPower M R)⁻¹ z) rightCenter = dist z rightCenter := by
  rw [rightPower_inv hM, rightPower]
  have hh (k : ℕ) : dist ((permB M R ^ k) z) rightCenter = dist z rightCenter := by
    by_cases hz : z ∈ rightDisk R
    · rw [show (permB M R ^ k) z = _ from diskPerm_pow_apply_of_mem hz k]
      simp [dist_eq_norm, norm_pow, norm_exp_rotationAngle]
    · rw [Perm.pow_apply_eq_self_of_apply_eq_self (diskRotation_of_notMem hz)]
  exact ⟨hh _, hh _⟩

private def halfFactor (M k : ℕ) : ℂ := exp (-(2 * π * I / M)) ^ k

private theorem halfFactor_cos (hM : 2 ≤ M) {k : ℕ}
    (hk : k = M / 2 ∨ k = M - M / 2) :
    (halfFactor M k).re ≤ -(1 / 2 : ℝ) := by
  let θ : ℝ := 2 * π * (M / 2 : ℕ) / M
  have h₁ : 2 * π / 3 ≤ θ := by
    dsimp [θ]
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    have h : (M : ℝ) ≤ 3 * (M / 2 : ℕ) := by exact_mod_cast (show M ≤ 3 * (M / 2) by omega)
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]
  have h₂ : θ ≤ π := by
    dsimp [θ]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    have h : 2 * ((M / 2 : ℕ) : ℝ) ≤ M := by
      exact_mod_cast (show 2 * (M / 2) ≤ M by omega)
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]
  have hcos : Real.cos θ ≤ -(1 / 2 : ℝ) := by
    rw [show -(1 / 2 : ℝ) = Real.cos (2 * π / 3) by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h₂ h₁
  rw [halfFactor, ← exp_nat_mul,
    show (k : ℂ) * -(2 * π * I / M) = ((-(2 * π * k / M) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rcases hk with rfl | rfl
  · exact hcos
  rw [show 2 * π * (↑(M - M / 2) : ℝ) / M = 2 * π - θ by
    dsimp [θ]
    rw [Nat.cast_sub (by omega : M / 2 ≤ M)]
    field_simp
    , Real.cos_two_pi_sub]
  exact hcos

private theorem turn_left_square {M k : ℕ} (v : ℝ) :
    dist (rightCenter + halfFactor M k * (leftCenter + v - rightCenter)) leftCenter ^ 2 =
      (2 - v) ^ 2 + 4 - 4 * (2 - v) * (halfFactor M k).re := by
  let w := halfFactor M k * ((2 - v : ℝ) : ℂ)
  have h : dist (rightCenter + halfFactor M k * (leftCenter + v - rightCenter)) leftCenter =
      dist (leftCenter + w) rightCenter := by
    simp only [dist_eq_norm]
    rw [← norm_neg (leftCenter + w - rightCenter)]
    congr 1
    dsimp [w]
    push_cast
    unfold leftCenter rightCenter
    ring
  rw [h, dist_sq_right]
  have hw : ‖halfFactor M k‖ = 1 := by simp [halfFactor, norm_pow, norm_exp_rotationAngle]
  simp only [w, norm_mul, hw, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- A right power with nonpositive cosine sends the marked radial site out of
the left disk below radius two. This includes a right angle. -/
theorem radial_exit_of_nonpos (hR : R < 2) {k : ℕ} {v : ℝ} (hv : |v| < R)
    (hcos : Real.cos (2 * π * k / M) ≤ 0) (hz : leftCenter + (v : ℂ) ∈ rightDisk R) :
    R < dist ((permB M R ^ k) (leftCenter + v)) leftCenter := by
  have hpos : 0 ≤ R := (abs_nonneg v).trans hv.le
  rw [← sq_lt_sq₀ hpos dist_nonneg, show (permB M R ^ k) (leftCenter + v) = _ from
    diskPerm_pow_apply_of_mem (n := M) hz k,
    show exp (-(2 * π * I / M)) ^ k = halfFactor M k from rfl, turn_left_square]
  have h : (halfFactor M k).re ≤ 0 := by
    rw [halfFactor, ← exp_nat_mul, show (k : ℂ) * -(2 * π * I / M) =
      ((-(2 * π * k / M) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact hcos
  have hv' : 0 < 2 - v := by linarith [(abs_lt.mp hv).2]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hv'.le h]

/-- The radial exit test permits a right angle in both signed directions. -/
theorem radial_exit_signed_of_nonpos (hM : M ≠ 0) (hR : R < 2) {k : ℕ} (hk : k ≤ M)
    {v : ℝ} (hv : |v| < R) (hcos : Real.cos (2 * π * k / M) ≤ 0)
    (hz : leftCenter + (v : ℂ) ∈ rightDisk R) :
    R < dist ((permB M R ^ k) (leftCenter + v)) leftCenter ∧
    R < dist ((permB M R ^ k)⁻¹ (leftCenter + v)) leftCenter := by
  have hi : (permB M R ^ k)⁻¹ = permB M R ^ (M - k) := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel hk]
    exact diskPerm_pow_order hM _ _
  have hc : Real.cos (2 * π * (↑(M - k) : ℝ) / M) ≤ 0 := by
    rw [show 2 * π * (↑(M - k) : ℝ) / M = 2 * π - 2 * π * k / M by
      rw [Nat.cast_sub hk]
      field_simp, Real.cos_two_pi_sub]
    exact hcos
  rw [hi]
  exact ⟨radial_exit_of_nonpos hR hv hcos hz, radial_exit_of_nonpos hR hv hc hz⟩

/-- Below radius two, either half-order right power sends the strictly marked radial
site outside the left disk. -/
theorem radial_exit (hM : 2 ≤ M) (hR : R < 2) {v : ℝ} (hv : |v| < R)
    (hz : leftCenter + (v : ℂ) ∈ rightDisk R) :
    R < dist (rightPower M R (leftCenter + v)) leftCenter ∧
    R < dist ((rightPower M R)⁻¹ (leftCenter + v)) leftCenter := by
  rw [rightPower_inv (by omega : M ≠ 0), rightPower]
  have aux {k : ℕ} (hk : k = M / 2 ∨ k = M - M / 2) :
      R < dist ((permB M R ^ k) (leftCenter + v)) leftCenter := by
    have hpos : 0 ≤ R := (abs_nonneg v).trans hv.le
    rw [← sq_lt_sq₀ hpos dist_nonneg, show (permB M R ^ k) (leftCenter + v) = _ from
      diskPerm_pow_apply_of_mem (n := M) hz k,
      show exp (-(2 * π * I / M)) ^ k = halfFactor M k from rfl, turn_left_square]
    have h := halfFactor_cos hM hk
    have hv' : 0 < 2 - v := by linarith [(abs_lt.mp hv).2]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hv'.le (h.trans (by norm_num : -(1 / 2 : ℝ) ≤ 0))]
  exact ⟨aux (Or.inl rfl), aux (Or.inr rfl)⟩

/-- In either direction, the rigid half-order move displaces the left centre by
at least `√12`. Every active site sufficiently close to the centre therefore exits. -/
theorem near_center_exit (hM : 2 ≤ M) {z : ℂ} (hz : z ∈ rightDisk R)
    (hd : dist z leftCenter < √(12 : ℝ) - R) :
    R < dist (rightPower M R z) leftCenter ∧
    R < dist ((rightPower M R)⁻¹ z) leftCenter := by
  rw [rightPower_inv (by omega : M ≠ 0), rightPower]
  have aux {k : ℕ} (hk : k = M / 2 ∨ k = M - M / 2) :
      R < dist ((permB M R ^ k) z) leftCenter := by
    let F (x : ℂ) := rightCenter + halfFactor M k * (x - rightCenter)
    have hF : (permB M R ^ k) z = F z := diskPerm_pow_apply_of_mem hz k
    have hs : √(12 : ℝ) ≤ dist (F leftCenter) leftCenter := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg, Real.sq_sqrt (by norm_num)]
      have h := turn_left_square (M := M) (k := k) 0
      simp only [Complex.ofReal_zero, add_zero] at h
      change 12 ≤ dist (F leftCenter) leftCenter ^ 2
      rw [h]
      linarith [halfFactor_cos hM hk]
    have hrot : dist (F leftCenter) (F z) = dist z leftCenter := by
      simp [F, dist_eq_norm, ← mul_sub, halfFactor, norm_pow, norm_exp_rotationAngle, norm_sub_rev]
    have htri := dist_triangle (F leftCenter) (F z) leftCenter
    rw [hrot] at htri
    rw [hF]
    linarith
  exact ⟨aux (Or.inl rfl), aux (Or.inr rfl)⟩

/-- At radius two, the prescribed strict block and its two exited half-order images
can be prepared on an arbitrarily small circle. The two-direction exit holds for
every marked site. -/
theorem two_exit_register {k : ℕ} (hk : 0 < k) (hN : 2 * k ≤ N)
    (hN' : N ≤ 2 * (k + 1)) (hM : 2 ≤ M) :
    ∃ P : Register N 2, (∀ i, dist (P.site i) rightCenter < 2 ↔ i.val < k) ∧
      ∀ i, i.val < k →
        2 < dist (rightPower M 2 (P.site i)) leftCenter ∧
        2 < dist ((rightPower M 2)⁻¹ (P.site i)) leftCenter := by
  have hε : 0 < √(12 : ℝ) - 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)
    nlinarith [Real.sqrt_nonneg (12 : ℝ)]
  obtain ⟨P, hp, hmark⟩ := small_block_register (N := N) hk hN hN' hε
  exact ⟨P, hmark, fun i hi ↦ near_center_exit hM
    (mem_closedBall.mpr ((hmark i).mpr hi).le) (hp i)⟩

/-- A uniform interval above two admits the complementary-singleton contact, with every
marked site exiting after each signed right half-order move. -/
theorem complement_exit_register (hM : 2 ≤ M) (hR : 2 < R)
    (hr : 2 * R < 2 + √(12 : ℝ)) :
    ∃ P : Register N R, (∀ i, dist (P.site i) rightCenter < R ↔ i ≠ 0) ∧
      ∀ i, i ≠ 0 →
        R < dist (rightPower M R (P.site i)) leftCenter ∧
        R < dist ((rightPower M R)⁻¹ (P.site i)) leftCenter := by
  have hlim : |2 - R| < √(12 : ℝ) - R := by
    rw [abs_of_neg (sub_neg.mpr hR)]
    linarith
  obtain ⟨P, v, _, hv, hdist, hmark⟩ :=
    radial_register (N := N) (by linarith : 1 < R) hR.ne' hlim
  have hmark' (i : ZMod N) : dist (P.site i) rightCenter < R ↔ i ≠ 0 := by
    simpa [hR.not_gt] using hmark i
  refine ⟨P, hmark', fun i hi ↦ near_center_exit hM ?_ ?_⟩
  · exact mem_closedBall.mpr ((hmark' i).mpr hi).le
  · rw [hv]
    exact hdist

end
end TDCSG.Physics.SpinMask
end

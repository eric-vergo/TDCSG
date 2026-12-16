/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleFilterSymbol
import TDCSG.Walls.TriangleMajorant

/-!
# A uniform mean estimate on the sampling grid

The long direction uses one geometric sum centred at a row minimum.
In the other direction two geometric sums track the merging roots.
-/

public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset
open scoped ComplexConjugate

variable {a b c n p : ℝ} {q X Y : ℂ}

private theorem separation (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hg : a < b + c)
    (hq : ‖q‖ = 1) (he : a ^ 2 + c ^ 2 + 2 * a * c * q.re = b ^ 2) :
    √(c * (b + c - a)) ≤ c * ‖q - conj q‖ := by
  have ha := hc.trans_le (hcb.trans hba)
  have hneg : q.re ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < 2 * a * c by positivity)
    nlinarith
  have hid : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hq, one_pow]
  have hlow : b + c - a ≤ 2 * c * (1 + q.re) := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr hg.le) (sub_nonneg.mpr hcb)]
  have hi : 1 + q.re ≤ q.im ^ 2 := by
    have hl := Complex.abs_re_le_norm q
    rw [hq, abs_le] at hl
    nlinarith
  have hs := Complex.abs_im_le_norm (q - conj q)
  simp only [Complex.sub_im, Complex.conj_im] at hs
  have hsep := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hsep
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h : b + c - a ≤ c * ‖q - conj q‖ ^ 2 := by
    refine hlow.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left (show 2 * (1 + q.re) ≤ ‖q - conj q‖ ^ 2 by
      nlinarith only [hi, hsep, sq_nonneg q.im]) hc.le]
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

private theorem near_pair {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 2)
    (hn : 0 ≤ n) (hc : 0 < c) (hp : 0 ≤ p)
    (hprod : c * (x * y) ≤ 4 * p) (hs : √(c * (b + c - a)) ≤ c * s) (hs' : s ≤ x + y) :
    (1 + √(n * c) + n * √(c * (b + c - a)) + 1) * min x y ≤ 16 * (1 + n * p) := by
  have hmin : 0 ≤ min x y := le_min hx hy
  have hsq : min x y ^ 2 ≤ x * y := by
    rw [sq]
    exact mul_le_mul (min_le_left ..) (min_le_right ..) hmin hx
  have h₁ : (√(n * c) * min x y) ^ 2 ≤ 4 * (n * p) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hn hc.le),
      mul_le_mul_of_nonneg_left hprod hn]
  have h₂ : √(n * c) * min x y ≤ 1 + n * p := by
    nlinarith only [h₁, sq_nonneg (√(n * c) * min x y - 2)]
  have h₃ : √(c * (b + c - a)) * min x y ≤ 8 * p := by
    have hu := hs.trans (mul_le_mul_of_nonneg_left hs' hc.le)
    have ht : (x + y) * min x y ≤ 2 * (x * y) := by
      linarith only [mul_le_mul_of_nonneg_left (min_le_right x y) hx,
        mul_le_mul_of_nonneg_left (min_le_left x y) hy]
    linarith only [mul_le_mul_of_nonneg_right hu hmin,
      mul_le_mul_of_nonneg_left ht hc.le, hprod]
  linarith only [(min_le_left x y).trans hx', h₂, mul_le_mul_of_nonneg_left h₃ hn,
    mul_nonneg hn hp]

private theorem vertical (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hg : a < b + c)
    (hs : a + b + c = 1) (hq : ‖q‖ = 1)
    (he : a ^ 2 + c ^ 2 + 2 * a * c * q.re = b ^ 2) (hn : 0 ≤ n)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) :
    (1 + √(n * c) + n * √(c * (b + c - a)) + 1) * min ‖1 - q * Y‖ ‖1 - conj q * Y‖ ≤
      16 * (1 + n * ‖(a : ℂ) + b * X + c * Y‖) := by
  have hb := hc.trans_le hcb
  have ha := hb.trans_le hba
  refine near_pair (norm_nonneg _) (norm_nonneg _) ?_ hn hc (norm_nonneg _) ?_
    (separation hc hcb hba hg hq he) ?_
  · simpa [hq, hY, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (q * Y)
  · rw [distance_product hq hY, add_right_comm (a : ℂ)]
    have h := real_part_bound ha hc hb (by linarith) he hY hX
    have h₀ : 1 ≤ 4 * a := by linarith
    linarith only [h, mul_le_mul_of_nonneg_right h₀
      (mul_nonneg hc.le (abs_nonneg (2 * Y.re - 2 * q.re)))]
  · have h := norm_sub_le_norm_sub_add_norm_sub (q * Y) 1 (conj q * Y)
    rw [← sub_mul, norm_mul, hY, mul_one, norm_sub_rev _ 1] at h
    exact h

private theorem damped {m : ℕ} (hm : 0 < m) {r t : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hrm : r ^ m ≤ 1 / 2) (hgap : m * (1 - r) ≤ 1)
    (hq : ‖q‖ = 1) (hY : ‖Y‖ = 1) (hnear : m * ‖1 - q * Y‖ ≤ 16 * (1 + n * p))
    (ht : 0 ≤ t) (ht' : t ≤ 1) (htp : n ^ 2 * p ^ 2 * t ≤ 1) :
    (m : ℝ) ^ 2 * t ≤ 8224 * ‖∑ k ∈ range m, ((r : ℂ) * q * Y) ^ k‖ ^ 2 := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hu : ‖1 - q * Y‖ ≤ 16 * ((1 + n * p) / m) := by
    rw [← mul_div_assoc, le_div_iff₀ hm', mul_comm]
    exact hnear
  have hv : (m : ℝ) ^ 2 * ((1 + n * p) / m) ^ 2 * (t / 4) ≤ 1 := by
    rw [← mul_pow, mul_div_cancel₀ _ hm'.ne']
    linarith only [mul_nonneg (sq_nonneg (1 - n * p)) ht, ht', htp]
  have h := sum_bound hr hr' hrm hgap hq hY hu (by positivity) (by linarith) hv
  linarith only [h]

private theorem width {m : ℕ} (hm : 0 < m) (hc : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) (hs : a + b + c = 1) :
    let U := 1 + √((m : ℝ) * c) + m * √(c * (b + c - a))
    0 < ⌈U⌉₊ ∧ ⌈U⌉₊ ≤ 8 * m := by
  have hn : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc' : c ≤ 1 := by linarith
  have hu : √((m : ℝ) * c) ≤ m := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hv : √(c * (b + c - a)) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith
  dsimp
  refine ⟨by positivity, Nat.ceil_le.mpr ?_⟩
  push_cast
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)]

private theorem row {u v w Y : ℂ} {L : ℕ} (hL : 0 < L) (hv : 1 ≤ 4 * ‖v‖) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ i ∈ range L,
      ‖1 - q * root L i‖ ≤ 8 * ‖u + v * root L i + w * Y‖ := by
  let P (i : ℕ) := u + v * root L i + w * Y
  obtain ⟨j, _, hj⟩ := exists_min_image (range L) (fun i ↦ ‖P i‖) (nonempty_range_iff.mpr hL.ne')
  let Z := root L j
  have hZ : ‖Z‖ = 1 := norm_root hL j
  refine ⟨conj Z, by simp [hZ], ?_⟩
  intro i hi
  have hid : ‖P j - P i‖ = ‖v‖ * ‖1 - conj Z * root L i‖ := by
    rw [← one_mul ‖1 - _‖, ← hZ, ← norm_mul, mul_sub, mul_one, ← mul_assoc, Complex.mul_conj,
      ← Complex.sq_norm, hZ, one_pow, Complex.ofReal_one, one_mul, ← norm_mul]
    congr 1
    unfold P Z
    ring
  have hu := norm_sub_le (P j) (P i)
  rw [hid] at hu
  change ‖1 - conj Z * root L i‖ ≤ 8 * ‖P i‖
  linarith only [hu, hj i hi, mul_le_mul_of_nonneg_right hv (norm_nonneg (1 - conj Z * root L i))]

variable {u v w : ℂ} {L m : ℕ}

private theorem columns (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hg : a < b + c)
    (hs : a + b + c = 1) (hu : ‖u‖ = a) (hv : ‖v‖ = b) (hw : ‖w‖ = c)
    (hn : 0 ≤ n) (hm : 0 < m) (hmL : m ≤ L) (hL : 0 < L)
    (hm' : (m : ℝ) ≤ 1 + √(n * c) + n * √(c * (b + c - a)) + 1) :
    ∃ G : ℕ → ℝ, (∀ j, 0 ≤ G j) ∧ (∑ j ∈ range L, G j) ≤ 16448 * (m * (L : ℝ)) ∧
      ∀ j X, ‖X‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        n ^ 2 * ‖u + v * X + w * root L j‖ ^ 2 * t ≤ 1 → (m : ℝ) ^ 2 * t ≤ G j := by
  have hb := hc.trans_le hcb
  have ha := hb.trans_le hba
  obtain ⟨α, β, hα, hβ, h⟩ := phase ha hb hc hu hv hw
  obtain ⟨q, hq, _, he⟩ := unit_root ha hc hb (by linarith) (by linarith) (by linarith)
  obtain ⟨r, hr, hr', hrm, hgap⟩ := damping hm
  let z := (r : ℂ) * q * β
  let z' := (r : ℂ) * conj q * β
  have hz : ‖z‖ ≤ 1 := by
    simpa [z, hq, hβ, Complex.norm_real, Real.norm_of_nonneg hr] using hr'
  have hz' : ‖z'‖ ≤ 1 := by
    simpa [z', hq, hβ, Complex.norm_real, Real.norm_of_nonneg hr] using hr'
  refine ⟨kernel m L 8224 z z', fun j ↦ by unfold kernel; positivity, ?_, ?_⟩
  · exact (kernel_sum hmL hL (by norm_num : (0 : ℝ) < 8224) hz hz').trans_eq (by ring)
  intro j X hX t ht ht' htp
  have hX' : ‖α * X‖ = 1 := by simp [hα, hX]
  have hY : ‖β * root L j‖ = 1 := by simp [hβ, norm_root hL]
  have hnear := vertical hc hcb hba hg hs hq he hn hX' hY
  have hd := (mul_le_mul_of_nonneg_right hm'
    (le_min (norm_nonneg _) (norm_nonneg _))).trans hnear
  rw [← h X (root L j), mul_min_of_nonneg _ _ (Nat.cast_nonneg m)] at hd
  unfold kernel z z'
  rw [mul_assoc _ β, mul_assoc _ β]
  rcases min_le_iff.mp hd with hd | hd
  · exact (damped hm hr hr' hrm hgap hq hY hd ht ht' htp).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  · exact (damped hm hr hr' hrm hgap ((Complex.norm_conj q).trans hq) hY hd ht ht' htp).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))

private theorem sum_row (hs : a + b + c = 1) (hu : ‖u‖ = a) (hv : ‖v‖ = b) (hw : ‖w‖ = c)
    (hb : 1 ≤ 4 * b) (k j : ℕ) (hL : 0 < L) (hnL : 2 ^ k ≤ L)
    {G : ℝ} (hG : 0 ≤ G)
    (hcol : ∀ X, ‖X‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖u + v * X + w * root L j‖ ^ 2 * t ≤ 1 →
          (m : ℝ) ^ 2 * t ≤ G) :
    let n : ℝ := (2 ^ k : ℕ)
    (n * m) ^ 2 * ∑ i ∈ range L, ‖sample hL (i, j) (remainder (symbol u v w) (dual u v w) k)‖ ≤
      520 * (n * L) * G := by
  let n : ℕ := 2 ^ k
  obtain ⟨q, hq, hnear⟩ := row (u := u) (v := v) (w := w) (Y := root L j) hL (by rwa [hv])
  obtain ⟨r, hr, hr', hrn, hgap⟩ := damping (show 0 < n by unfold n; positivity)
  have hz : ‖(r : ℂ) * q‖ ≤ 1 := by
    simpa [hq, Complex.norm_real, Real.norm_of_nonneg hr] using hr'
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geometric hnL hL hz) (by norm_num : (0 : ℝ) ≤ 520)) hG
  apply le_trans _ he
  rw [mul_sum, mul_sum, sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  have hX := norm_root hL i
  have hY := norm_root hL j
  obtain ⟨t, ht, ht₀, ht₁, htp⟩ :=
    low_bounds (symbol_bound (hX := hX) (hY := hY) hu hv hw hs) dual_ev k
  rw [symbol_ev] at htp
  have hx := sum_bound hr hr' hrn hgap hq hX (hnear i hi) ht₀ ht₁ htp
  norm_num only [show (8 : ℝ) * (1 + 8 ^ 2) = 520 by norm_num] at hx
  rw [sample, remainder, map_pow, ht, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, sq t, mul_mul_mul_comm]
  exact mul_le_mul hx (hcol _ hX t ht₀ ht₁ htp) (by positivity) (by positivity)

/-- Uniform decay of the mean of the dyadic remainder. The grid may be
oversampled by an arbitrary factor. -/
theorem mean : ∃ K : ℝ, 0 < K ∧ ∀ {u v w : ℂ} {a b c : ℝ},
    0 < c → c ≤ b → b ≤ a → a < b + c → a + b + c = 1 → ‖u‖ = a → ‖v‖ = b → ‖w‖ = c →
    ∀ k L : ℕ, ∀ hL : 0 < L, 8 * 2 ^ k ≤ L →
      let n : ℝ := (2 ^ k : ℕ)
      n * (1 + √(n * c) + n * √(c * (b + c - a))) *
        ∑ j ∈ grid L, ‖sample hL j (remainder (symbol u v w) (dual u v w) k)‖ ≤ K * L ^ 2 := by
  refine ⟨520 * 16448, by norm_num, ?_⟩
  intro u v w a b c hc hcb hba hg hs hu hv hw k L hL hnL
  let n : ℝ := (2 ^ k : ℕ)
  let U := 1 + √(n * c) + n * √(c * (b + c - a))
  let m := ⌈U⌉₊
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨hm, hm'⟩ := width (show 0 < 2 ^ k by positivity) hc hcb hba hs
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨G, hG, hsum, hcol⟩ := columns hc hcb hba hg hs hu hv hw hn.le hm (hm'.trans hnL) hL
    (Nat.ceil_lt_add_one (show 0 ≤ U by unfold U; positivity)).le
  rw [grid, sum_product, sum_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.le_ceil U) hn.le)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)).trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos hn hm₀)
  rw [← mul_assoc, ← sq, mul_sum]
  have hb : 1 ≤ 4 * b := by linarith
  refine (sum_le_sum fun j _ ↦ sum_row hs hu hv hw hb k j hL (by omega) (hG j) (hcol j)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  unfold n m U
  ring

end TDCSG.Walls.TriangleUniform

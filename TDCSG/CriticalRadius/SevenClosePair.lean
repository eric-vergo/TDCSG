/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenLocalCopy

/-!
# A strict upper bound for the order-seven critical radius

Two valid even folded walks start at differently rotated copies of `1 / 2`. With
these initial rotations, their endpoint maps have distinct rotational parts and
sufficiently close values to apply the close-pair criterion. The kernel checks each
block on a dyadic grid, both at the original starts and at a shift approximating the
rotation center. The rounding error grows by at most the error in one root of unity per
switch.
-/

open Complex
open scoped ComplexConjugate Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7
local notation "θ" => (2 * Real.cos (2 * π / 7) : ℝ)
local notation "ε" => (0.0000000000000000025 : ℝ)

private def scale : ℕ := 4611686018427387904

/-- Coordinates on the `2⁻⁶²` grid, offset by two for natural number arithmetic. -/
private structure GridPoint where
  re : ℕ
  im : ℕ
  deriving DecidableEq

private def GridPoint.origin : GridPoint :=
  ⟨2 * scale, 2 * scale⟩

private noncomputable def GridPoint.value (p : GridPoint) : ℂ :=
  ⟨(p.re : ℝ) / scale - 2, (p.im : ℝ) / scale - 2⟩

-- The real and imaginary grid coordinates of the seven roots of unity.
private def root : ℕ → GridPoint
  | 0 => ⟨13835058055282163712, 9223372036854775808⟩
  | 1 => ⟨12098711238718759641, 12828933353318946327⟩
  | 2 => ⟨8197175356921036491, 13719433458438296007⟩
  | 3 => ⟨5068386505710837339, 11224307610166214912⟩
  | 4 => ⟨5068386505710837339, 7222436463543336704⟩
  | 5 => ⟨8197175356921036491, 4727310615271255609⟩
  | _ => ⟨12098711238718759641, 5617810720390605289⟩

private theorem zeta_norm : ‖ζ‖ = 1 :=
  Letter.norm_factor 7 .aInv

private theorem zeta_im_pos : 0 < (ζ).im := by
  have he : ζ = exp ((↑(2 * π / 7 : ℝ) : ℂ) * I) := by
    rw [FoldedWalk.zeta_eq_exp]
    push_cast
    ring_nf
  rw [he, exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private theorem first_root_error : ‖ζ - (root 1).value‖ ≤ 0.00000000000000000022 := by
  have hb : 1 < θ := lt_trans (by norm_num) Coeffs.theta_bounds.1
  have hp (x : ℝ) (hx : 1 < x) : 0 < x ^ 2 + x * θ + θ ^ 2 + x + θ - 2 := by
    have hmul : 0 ≤ x * θ :=
      mul_nonneg (zero_le_one.trans hx.le) (zero_le_one.trans hb.le)
    linarith only [hx, hb, hmul, sq_nonneg x, sq_nonneg (θ : ℝ)]
  have htlo : 1.24697960371746706105 < θ := by
    apply lt_of_sub_pos
    apply pos_of_mul_pos_left _ (hp 1.24697960371746706105 (by norm_num)).le
    linarith only [theta_polynomial]
  have hthi : θ < 1.24697960371746706106 := by
    apply lt_of_sub_pos
    apply pos_of_mul_pos_left _ (hp 1.24697960371746706106 (by norm_num)).le
    linarith only [theta_polynomial]
  have hrelo : 0.623489801858733530525 ≤ (ζ).re := by rw [Coeffs.zeta_re]; linarith only [htlo]
  have hrehi : (ζ).re ≤ 0.62348980185873353053 := by rw [Coeffs.zeta_re]; linarith only [hthi]
  have hsqlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.623489801858733530525) hrelo 2
  have hsqhi := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 0.623489801858733530525).trans hrelo)
    hrehi 2
  have hsq := Complex.sq_norm_sub_sq_re ζ
  rw [zeta_norm] at hsq
  have hlo : 0.78183148246802980870 ≤ (ζ).im :=
    (sq_le_sq₀ (by norm_num) zeta_im_pos.le).1 (by nlinarith only [hsq, hsqhi])
  have hhi : (ζ).im ≤ 0.78183148246802980871 :=
    (sq_le_sq₀ zeta_im_pos.le (by norm_num)).1 (by nlinarith only [hsq, hsqlo])
  have hre : |(ζ - (root 1).value).re| ≤ 0.00000000000000000012 := by
    rw [sub_re, abs_le]
    constructor <;> norm_num [root, GridPoint.value, scale] <;> linarith only [hrelo, hrehi]
  have him : |(ζ - (root 1).value).im| ≤ 0.00000000000000000010 := by
    rw [sub_im, abs_le]
    constructor <;> norm_num [root, GridPoint.value, scale] <;> linarith only [hlo, hhi]
  exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add hre him).trans (by norm_num))

private theorem pow_error {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ = 1)
    {e : ℝ} (hd : ‖z - a‖ ≤ e) (k : ℕ) : ‖z ^ k - a ^ k‖ ≤ (k : ℝ) * e := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hap : ‖a ^ k‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ha
    have heq : z ^ (k + 1) - a ^ (k + 1) = z * (z ^ k - a ^ k) + (z - a) * a ^ k := by
      simp only [pow_succ']
      ring_nf
    rw [heq]
    calc
      _ ≤ ‖z * (z ^ k - a ^ k)‖ + ‖(z - a) * a ^ k‖ := norm_add_le _ _
      _ ≤ (k : ℝ) * e + e := by
        simp only [norm_mul, hz, one_mul]
        exact add_le_add ih (mul_le_of_le_one_right (norm_nonneg _) hap |>.trans hd)
      _ = (↑(k + 1) : ℝ) * e := by push_cast; ring_nf

private theorem root_error (k : ℕ) (hk : k < 7) : ‖ζ ^ k - (root k).value‖ ≤ ε := by
  have ha : ‖(root 1).value‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
    norm_num [Complex.sq_norm, Complex.normSq_apply, root, GridPoint.value, scale]
  have hr : ‖(root 1).value ^ k - (root k).value‖ ≤ 0.000000000000000001 := by
    interval_cases k <;> refine (norm_le_abs_re_add_abs_im _).trans ?_ <;>
      norm_num [pow_succ, root, GridPoint.value, scale, mul_re, mul_im, one_re, one_im, sub_re,
        sub_im]
  have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast (show k ≤ 6 by omega)
  calc
    _ ≤ ‖ζ ^ k - (root 1).value ^ k‖ + ‖(root 1).value ^ k - (root k).value‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (k : ℝ) * 0.00000000000000000022 + 0.000000000000000001 :=
      add_le_add (pow_error ha zeta_norm first_root_error k) hr
    _ ≤ ε := by linarith only [hk']

private def GridPoint.half (p : GridPoint) : GridPoint :=
  ⟨p.re / 2 + scale, p.im / 2 + scale⟩

private theorem seed_error (k : ℕ) (hk : k < 7) :
    ‖ζ ^ k / 2 - (root k).half.value‖ ≤ ε := by
  have hr : ‖(root k).value / 2 - (root k).half.value‖ ≤ 0.000000000000000001 := by
    interval_cases k <;> refine (norm_le_abs_re_add_abs_im _).trans ?_ <;>
      norm_num [root, GridPoint.half, GridPoint.value, scale, sub_re, sub_im, div_ofNat_re,
        div_ofNat_im]
  have hhalf : ‖ζ ^ k / 2 - (root k).value / 2‖ ≤ ε / 2 := by
    rw [← sub_div, norm_div]
    simp only [Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (root_error k hk) (show (0 : ℝ) ≤ 2 by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hhalf hr).trans (by norm_num))

private def udiff (a b : ℕ) : ℕ :=
  (a - b) + (b - a)

private theorem udiff_sq (a b : ℕ) :
    (udiff a b : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold udiff
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, ← neg_sub (a : ℝ) (b : ℝ), neg_sq]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

private def GridPoint.distSq (p q : GridPoint) : ℕ :=
  udiff p.re q.re ^ 2 + udiff p.im q.im ^ 2

private theorem GridPoint.distSq_eq (p q : GridPoint) :
    (p.distSq q : ℝ) = ‖p.value - q.value‖ ^ 2 * (scale : ℝ) ^ 2 := by
  have hscale : (scale : ℝ) ≠ 0 := by norm_num [scale]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [GridPoint.value, GridPoint.distSq, sub_re, sub_im, Nat.cast_add, Nat.cast_pow,
    udiff_sq]
  field_simp
  ring_nf

-- The offset in the first word has positive real part. In the second it is negative.
-- The disk center is the negative of the offset, alternating sign after each step.
private def center (second shifted : Bool) (m : ℕ) : GridPoint :=
  if shifted then
    if m % 2 = 0 then
      ⟨if second then 2 * scale + 1531010731148 else 2 * scale - 1531010731148,
        2 * scale - 1220940316184⟩
    else
      ⟨if second then 2 * scale - 1531010731148 else 2 * scale + 1531010731148,
        2 * scale + 1220940316184⟩
  else .origin

private theorem center_succ (second shifted : Bool) (m : ℕ) :
    (center second shifted (m + 1)).value = -(center second shifted m).value := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    cases second <;> cases shifted <;> apply Complex.ext <;>
    norm_num [center, Nat.add_mod, hm, GridPoint.value, GridPoint.origin, scale]

private def GridPoint.inDisk (p : GridPoint) (second : Bool) (m : ℕ) : Bool :=
  decide (p.distSq origin * 10000000000000000 ≤ (81178712 * scale) ^ 2) &&
  decide (p.distSq (center second true m) * 10 ^ 30 ≤ (811787388530814 * scale) ^ 2)

private noncomputable def radius (shifted : Bool) : ℝ :=
  if shifted then 0.811787388531 else 0.81178713

private theorem GridPoint.norm_le {p : GridPoint} {second : Bool} {m : ℕ}
    (hp : p.inDisk second m = true) (shifted : Bool) :
    ‖p.value - (center second shifted m).value‖ ≤ radius shifted - 60001 * ε := by
  simp only [inDisk, Bool.and_eq_true, decide_eq_true_eq] at hp
  cases shifted
  · have hc : (p.distSq origin : ℝ) * 10000000000000000 ≤ (81178712 * (scale : ℝ)) ^ 2 := by
      exact_mod_cast hp.1
    rw [p.distSq_eq] at hc
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num [radius])).1
    norm_num [scale] at hc
    norm_num [radius, center]
    linarith only [hc]
  · have hc : (p.distSq (center second true m) : ℝ) * 10 ^ 30 ≤
        (811787388530814 * (scale : ℝ)) ^ 2 := by exact_mod_cast hp.2
    rw [p.distSq_eq] at hc
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num [radius])).1
    norm_num [scale] at hc
    norm_num [radius]
    linarith only [hc]

private def GridPoint.canStep (p : GridPoint) (k : ℕ) : Bool :=
  decide (p.re ≤ (root k).re + 2 * scale) &&
    decide (p.im ≤ (root k).im + 2 * scale)

private def GridPoint.step (p : GridPoint) (k : ℕ) : GridPoint :=
  ⟨(root k).re + 2 * scale - p.re, (root k).im + 2 * scale - p.im⟩

private theorem GridPoint.step_value {p : GridPoint} {k : ℕ} (h : p.canStep k = true) :
    (p.step k).value = (root k).value - p.value := by
  simp only [canStep, Bool.and_eq_true, decide_eq_true_eq] at h
  apply Complex.ext
  · simp only [value, step, sub_re, Nat.cast_sub h.1, Nat.cast_add, Nat.cast_mul]
    norm_num [scale]
    ring_nf
  · simp only [value, step, sub_im, Nat.cast_sub h.2, Nat.cast_add, Nat.cast_mul]
    norm_num [scale]
    ring_nf

/-- Decode octal digits in chronological order, starting with the least significant. -/
private def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, code => code % 8 :: digits n (code / 8)

private theorem digits_length (n code : ℕ) : (digits n code).length = n := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp only [digits, List.length_cons, ih]

private def check (second : Bool) (finish : GridPoint) : ℕ → ℕ → ℕ → GridPoint → Bool
  | m, 0, code, p => decide (code = 0) && p.inDisk second m && decide (p = finish)
  | m, n + 1, code, p =>
    let k := code % 8
    p.inDisk second m && decide (k < 7) && p.canStep k &&
      check second finish (m + 1) n (code / 8) (p.step k)

private theorem norm_le_of_error {m : ℕ} {p : GridPoint} {z : ℂ} {second shifted : Bool}
    (hm : m ≤ 60000) (hp : p.inDisk second m = true)
    (hz : ‖z - (p.value - (center second shifted m).value)‖ ≤ ((m + 1 : ℕ) : ℝ) * ε) :
    ‖z‖ ≤ radius shifted := by
  have hm' : ((m + 1 : ℕ) : ℝ) ≤ 60001 := by
    exact_mod_cast (show m + 1 ≤ 60001 by omega)
  have h := hz.trans (mul_le_mul_of_nonneg_right hm' (by norm_num))
  exact (norm_le_norm_sub_add z _).trans ((add_le_add h (p.norm_le hp shifted)).trans (by linarith))

private theorem check_sound {second shifted : Bool}
    {finish : GridPoint} {n code m : ℕ} {p : GridPoint} {z : ℂ}
    (h : check second finish m n code p = true) (hlen : m + n ≤ 60000)
    (hz : ‖z - (p.value - (center second shifted m).value)‖ ≤ ((m + 1 : ℕ) : ℝ) * ε) :
    FoldedWalk.WordValid 7 (radius shifted) (digits n code) z ∧
      ‖FoldedWalk.word 7 (digits n code) z -
        (finish.value - (center second shifted (m + n)).value)‖ ≤ ((m + n + 1 : ℕ) : ℝ) * ε := by
  induction n generalizing m code p z with
  | zero =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa only [digits, h.2, FoldedWalk.wordValid_nil, FoldedWalk.word_nil, add_zero]
      using And.intro (norm_le_of_error (by omega) h.1.2 hz) hz
  | succ n ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have hstep : ‖FoldedWalk.step 7 (code % 8) z -
        ((p.step (code % 8)).value - (center second shifted (m + 1)).value)‖ ≤
        (((m + 1) + 1 : ℕ) : ℝ) * ε := by
      rw [FoldedWalk.step_apply, GridPoint.step_value h.1.2, center_succ]
      rw [show ζ ^ (code % 8) - z - ((root (code % 8)).value - p.value -
          -(center second shifted m).value) =
          (ζ ^ (code % 8) - (root (code % 8)).value) -
            (z - (p.value - (center second shifted m).value)) by abel]
      refine (norm_sub_le _ _).trans ((add_le_add (root_error _ h.1.1.2) hz).trans_eq ?_)
      push_cast
      ring_nf
    obtain ⟨hpath, hend⟩ := ih h.2 (m := m + 1) (by omega) hstep
    refine ⟨⟨norm_le_of_error (by omega) h.1.1.1 hz, hpath⟩, ?_⟩
    rw [digits, FoldedWalk.word_cons, show m + (n + 1) = m + 1 + n by omega]
    exact hend

private theorem append_sound (shifted : Bool) (a b : List ℕ) (z : ℂ) :
    FoldedWalk.word 7 (a ++ b) z = FoldedWalk.word 7 b (FoldedWalk.word 7 a z) ∧
      (FoldedWalk.WordValid 7 (radius shifted) a z →
        FoldedWalk.WordValid 7 (radius shifted) b (FoldedWalk.word 7 a z) →
        FoldedWalk.WordValid 7 (radius shifted) (a ++ b) z) := by
  induction a generalizing z with
  | nil => simp
  | cons k a ih =>
    simp only [List.cons_append, FoldedWalk.word_cons, FoldedWalk.wordValid_cons]
    exact ⟨(ih _).1, fun ha hb ↦ ⟨ha.1, (ih _).2 ha.2 hb⟩⟩

/-- A chain of checked blocks with matching grid positions at the joins. The indices count
switches before the first point and before the last point. -/
private inductive Certificate (second : Bool) : ℕ → ℕ → GridPoint → GridPoint → Type
  | block {first : ℕ} (size code : ℕ) {p q : GridPoint}
      (valid : check second q first size code p = true) :
      Certificate second first (first + size) p q
  | append {first middle last : ℕ} {p q r : GridPoint} :
      Certificate second first middle p q → Certificate second middle last q r →
        Certificate second first last p r

private def Certificate.word {second : Bool} {m n : ℕ} {p q : GridPoint} :
    Certificate second m n p q → List ℕ
  | .block n code _ => digits n code
  | .append a b => a.word ++ b.word

private theorem Certificate.word_length {second : Bool} {m n : ℕ} {p q : GridPoint}
    (c : Certificate second m n p q) : m + c.word.length = n := by
  induction c with
  | block => rw [Certificate.word, digits_length]
  | append a b ha hb =>
    simp only [Certificate.word, List.length_append, ← add_assoc, ha, hb]

private theorem Certificate.sound {second shifted : Bool}
    {m n : ℕ} {p q : GridPoint} (c : Certificate second m n p q) (hn : n ≤ 60000) {z : ℂ}
    (hz : ‖z - (p.value - (center second shifted m).value)‖ ≤ ((m + 1 : ℕ) : ℝ) * ε) :
    FoldedWalk.WordValid 7 (radius shifted) c.word z ∧
      ‖FoldedWalk.word 7 c.word z - (q.value - (center second shifted n).value)‖ ≤
        ((n + 1 : ℕ) : ℝ) * ε := by
  induction c generalizing z with
  | block _ _ h => exact check_sound h hn hz
  | append a b ha hb =>
    have hmiddle := b.word_length
    obtain ⟨hva, hea⟩ := ha (by omega) hz
    obtain ⟨hvb, heb⟩ := hb hn hea
    obtain ⟨hend, hvalid⟩ := append_sound shifted a.word b.word z
    exact ⟨hvalid hva hvb, hend ▸ heb⟩

-- Pack the 256-bit limbs from least to most significant.
private def pack (limbs : List ℕ) : ℕ :=
  limbs.foldr (fun limb tail ↦ limb + (tail <<< 256)) 0

private def pEnd : GridPoint := ⟨12848359895795872016, 10133255385315485207⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks every switch in each 512-digit block.
private noncomputable opaque p : Certificate false 0 58470 (root 6).half pEnd :=
  .append (middle := 29696) (q := ⟨12614096482454036300, 9645049999321952189⟩)
    (.append (middle := 14848) (q := ⟨11053425378003650009, 11549741829096255453⟩)
      (.append (middle := 7680) (q := ⟨5984199476249091014, 10355003821121870635⟩)
        (.append (middle := 4096) (q := ⟨10232972123010297659, 12755490524322487656⟩)
          (.append (middle := 2048) (q := ⟨9140426868049963766, 7912124485771242807⟩)
            (.append (middle := 1024) (q := ⟨11111887887572756633, 7075943929467055630⟩)
              (.append (middle := 512) (q := ⟨12440370277344989735, 9433468155688970098⟩)
                (.block 512 (pack [
                  0x5c08d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4414e5c13970288,
                  0x7029a3acb814e60539758e5d634468d11acb8a688d632358d14ee1ac688b1a23,
                  0x77029cb191814e5c539702358d39702a5c0a71a1ae0539414e5c358d14e5c0b9,
                  0xa72829cb86ad14e5c0b97029a23597029cc0a72eb110539704e5c0a2358e5c0a,
                  0x88c0a2358d0d634414e5d63446b814e3446b111ac69cb1a72e054b814e3435c0,
                  0x1acb8a688d632358d14e34539702e5c0a68eb2e0539814e5d634414e5c139702])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x3970288b1cb814ee0539634e58d11ab446b1ca0a2358d0d634414e5d634468d1,
                  0x704e5c0a230288d634358d1054bac688d1a235970d65c0a73029cbac4414e5c1,
                  0xb1a234688d65c53446b191ac68a71a29cb8172e05347597029cc0a72eb110539,
                  0xa20a72e09cb814458e5c0a77029cb1a72c688d5a2358e50511ac686b1a20a72e,
                  0x814e34538d11ac446b1a72e046b1a20a72eb1a234688d65c3597029cc0a72eb1,
                  0xb1a234688d65c0a688d634e5c08d634758d11814460539714e5c08d1a72e054b])
                  (by decide +kernel)))
              (.append (middle := 1536) (q := ⟨11957930572068942308, 9347820980601066490⟩)
                (.block 512 (pack [
                  0x34e5c0a97029c688d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac72e,
                  0xd1d65c0a73029cbac68829cb8272e05116397029dc0a72c688c0a72e29cb811a,
                  0x29cb191814e5c5397023469cb8152e0538d0d7029ca0a72e1ac68a72e05cb814,
                  0x29cbac68829cb8272e051181446b1a1ac68829a20a72e09cb814458e5c0a770,
                  0x3029cb8a72e0468d39702a5c0a71a29c688d622358d39634e5c0a97029c688d7,
                  0x1ab4539702e5c0a688d65c0a73029cbac4414e5c13970288b1cb814ee0539632])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x8d639758e5c0a77029cb191814e5c5397023469cb8152e0538d0d7029ca0a72e,
                  0x634458d11ae046b814e5053970d63453970288d6397029dc0a72c69cb1a23568,
                  0xb1cb814ee05396323029cb8a72e0468d39702a5c0a71a1ae0539414e5c35970d,
                  0xc686b814e5053970d634539702e5c0a68eb2e0539814e5d634414e5c13970288,
                  0x9cbac4414e5c13970288d6397029dc0a72c6460539714e5c08d634e5c0a97029,
                  0xb1a3ac688c0a72c688d65c0a688d632358d14e34539702e5c0a688d65c0a7302])
                  (by decide +kernel))))
            (.append (middle := 3072) (q := ⟨10554872903811832748, 9025217121775421963⟩)
              (.append (middle := 2560) (q := ⟨11475490866792894881, 9237707266085101494⟩)
                (.block 512 (pack [
                  0x14e5c358d11814e58d11ab446b1cbac72e053b814e58c8c0a72e29cb811ae046,
                  0x634e58d39702a5c0a71a1ae0539414e5c358d14e5c0b97029a20a688d632358d,
                  0x539758e5d634468d11acb8a688d632358d14e5c358d1163446b8271a235888d,
                  0x58c8d63453b86b1a22c688d70235c0a72829cb86ad14e5c0b97029a3acb814e6,
                  0xd11ac446b1a72c69cb8152e0538d0d7029ca0a72e1ab4539702e5c0a68829a23,
                  0xd65c0a73029cbac72eb1a234688d65c53446b191ac68a72e1ac688b1a235c138])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x11ac72e0511ac68a72e1ac688b1a235c08d7029ca0a72e1ac68a72e05cb814d1,
                  0xb97029a23597029cc0a72eb110539704e5c0a22c72e053b814e58d3963446ad,
                  0xc0a77029cb1a23029cb8a72e0468d39702a5c0a71a235c0a72829cb86ad14e5c,
                  0x3446b191ac68a71a29cb8172e05347597029cc0a72eb1a20a72e09cb814458e5,
                  0x88d65c0a73029cbac4414e5c13970288c0a2358d0d6344152eb1a234688d65c5,
                  0xd65c0a688d632358d14ee1ac688b1a235c08d7029ca0a72e1ab4539702e5c0a6])
                  (by decide +kernel)))
              (.append (middle := 3584) (q := ⟨10894622770829056820, 12466637240867655231⟩)
                (.block 512 (pack [
                  0xcb814d1d65c0a73029cbac4414e5c13970288c0a2358d0d6344152eb1a234688,
                  0x35688d63941446b1a1ac68829cbac688d1a2359714d11ac646b1a29c68a72e05,
                  0x2358c8d63453b86b1a22c688d7029c688d622358d39811ac68eb1a23029cb1a2,
                  0xc72e053b814e58d3963446ad11ac728288d634358d1054bac688d1a23597029a,
                  0x88d65c53446b191ac68a72e1ac688b1a235c08d7029ca0a72e1ac68a72e0511a,
                  0x52e0538d0d7029ca0a72e1ac68a72e05cb814d1d65c0a73029cbac72eb1a2346])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x5c0b97029a20a688d632358d14ee1ac688b1a235c138d11ac446b1a72c69cb81,
                  0x758d11a3446b2e29a2358c8d63453b86b1a22c688d70235c0a72829cb86ad14e,
                  0x9634e5c0a97029c686b814e5053970d634539702e5c0a68eb2e0539814e5d639,
                  0xd634539702e5c0a68829a2358c8d63453970d634458d11ae09c688d622358d3,
                  0x2e29cb811ae046b1a3ac688c0b963446ad11ac72eb1cb814ee05396344605397,
                  0x52eb1a234688d65c0a688d632358d14e34539702e5c0a688d65c0a72c688c0a7])
                  (by decide +kernel)))))
          (.append (middle := 6144) (q := ⟨8738769714628837439, 11029700347866210293⟩)
            (.append (middle := 5120) (q := ⟨11650546894436221697, 6800740685366722376⟩)
              (.append (middle := 4608) (q := ⟨6352414063092318548, 11067582707934752117⟩)
                (.block 512 (pack [
                  0xe1ab4539702e5c0a688d65c0a73029cbac4414e5c13970288c0a2358d0d63441,
                  0x539758e5d634468d11acb8a688d632358d14ee1ac688b1a235c08d7029ca0a72,
                  0x686b1a20a9758d11a3446b2e29a2358c8d634538d14e5c0b97029a3acb814e60,
                  0x14e5053970d5a29cb8172e053446b2e0539814e5d6220a72e09cb814460511ac,
                  0x2e0539814e5d639758d11a3446b2e053446b191ac68a770d634458d11ae046b8,
                  0x446b8271a235888d634e6046b1a3ac688c0a23029cb8a72e046b1a72e053446b])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xb446b1ca0a2358d0d634414e5d634468d11acb8a688d632358d14e5c358d1163,
                  0xac646b1a29dc358d1163446b814e3446b111ac69cc08d634758d11814e58d11a,
                  0x688d622358d39634e5c0a97029c686b814e5053970d5a29cb8172e0534414d11,
                  0xeb2e0539814e5d639758d11a3446b2e29a2358c8d63453970d634458d11ae09c,
                  0xae09c688d622358d39634e5c0a97029c686b814e5053970d634539702e5c0a68,
                  0x538d11ae0539414e5c3568a72e05cb814d1053446b191ac68a770d634458d11])
                  (by decide +kernel)))
              (.append (middle := 5632) (q := ⟨11025670796242235834, 6307732961332530127⟩)
                (.block 512 (pack [
                  0x60539758d10539704e5c0a22c72e053b814e58d11814e5c5397023469cb8152e,
                  0x9cb8a72e0468d39702a5c0a71a1ae0539414e5c358d14e5c0b97029a3acb814e,
                  0x446b2e0539814e5d639758d11a3446b2e053446b1a72e046b1a3ac688c0a2302,
                  0x6b2e053446b191ac68a770d634458d11ae046b814e5053970d5a29cb8172e053,
                  0xe5c0a68eb2e0539814e5d6220a72e09cb814460511ac686b1a20a9758d11a344,
                  0xc0b97029a3acb814e60539758e5d634468d11acb8a688d632358d14e34539702])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xc688d1a23597029a2358c8d63453b86b1a22c688d70235c0a72829cb86ad14e5,
                  0xd14e5c0b97029a23597029cc0a72eb110539704e5c0a230288d634358d1054ba,
                  0x5396323029cb8a72e046b811ac68eb1a23029cb1a23597029a2358c8d634538,
                  0x5053970d634539702e5c0a68eb2e0539814e5d634414e5c13970288b1cb814ee,
                  0xe5c13970288d6397029dc0a72c6460539714e5c08d634e5c0a97029c686b814e,
                  0x4e5c0a97029c688d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4414])
                  (by decide +kernel))))
            (.append (middle := 7168) (q := ⟨12376157187129542837, 7424795297655280533⟩)
              (.append (middle := 6656) (q := ⟨9099497403525805550, 5616307179882379542⟩)
                (.block 512 (pack [
                  0x5c3597029cc0a72eb110539704e5c0a22c72e053b814e58c8c0a72e29cb811a3,
                  0x758d11814460539714e5c08d634e5c0a688d65c0a73029cbac72eb1a234688d6,
                  0x539814e5d6220a72e09cb814458e5c0a77029cb191814e5c53970235c08d634,
                  0x8c0a72e29cb811a34e5c0a97029c686b814e5053970d634539702e5c0a68eb2e,
                  0x634414e5c13970288c0a2358d0d634414d10539704e5c0a22c72e053b814e58c,
                  0xc5397023469cb8152e0538d14e3446b111ac69cb1a72e054b814e3446b814e5d])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xcb8172e053446b2e0539814e5d6220a72e09cb814458e5c0a77029cb191814e5,
                  0x1cb814ee0539634460539714e5c08d1a72e054b814e3446b814e5053970d5a29,
                  0x46b814e5053970d634539702e5c0a68eb2e0539814e5d634414e5c13970288b,
                  0x272e05116397029dc0a72c69cb1a235688d63970288d63453970d634458d11ae,
                  0xae0539414e5c35970d634458d11ae0538d11ac72e0511ac686b1a20a68829cb8,
                  0x538d11ac446b1a7302358d1d634460511814e5c5397023469cb8152e0538d11])
                  (by decide +kernel)))
              (.block 512 (pack [
                0xa71a1ae0539414e5c3568a72e05cb814d1053446b191ac68a770d634458d11ae,
                0x7029c686b814e5053970d65c358d1163446b8271a235888d634e58d39702a5c0,
                0x22c688d7029c688d622358d39811ac68eb1a230288c0a72e29cb811a34e5c0a9,
                0x5c0a97029c688d7029ca0a72e1ab4539702e5c0a68829a2358c8d63453b86b1a,
                0x7588829cb8272e051181446b1a1ac68829cbac688d7029c688d622358d39634e,
                0x9702358d39702a5c0a71a1ae0539414e5c358d14e5c0b97029a3acb814e60539])
                (by decide +kernel)))))
        (.append (middle := 11264) (q := ⟨7620381584824785302, 10112440735800760004⟩)
          (.append (middle := 9728) (q := ⟨10847029340211149594, 11418929159555908280⟩)
            (.append (middle := 8704) (q := ⟨11111177749508167346, 11912463168263309512⟩)
              (.append (middle := 8192) (q := ⟨8307621662146377788, 8311689902750109474⟩)
                (.block 512 (pack [
                  0xb97029a23597029cc0a72eb110539704e5c0a2358e5c0a77029cb191814e5c53,
                  0xd11a3446b2e29a2358c8d63453b86b1a22c688d70235c0a72829cb86ad14e5c0,
                  0x4e5c0a97029c686b814e5053970d634539702e5c0a68eb2e0539814e5d639758,
                  0x39758d11a3446b2e29a2358c8d63453970d634458d11ae09c688d622358d3963,
                  0xd14ee1ac688b1a235c08d7029ca0a72e1ab4539702e5c0a68eb2e0539814e5d6,
                  0x8d118172c688d5a2358e5c0a2358d0d6344152eb1a234688d65c0a688d632358])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x68d11acb8a688d632358d14e5c358d1163446b8271a235888d634e5c08d63475,
                  0x634e5c0a97029c688d7029cbac68829cb8272e051181446b1a1ac6882a5d6344,
                  0x1ab4539702e5c0a68829a2358c8d63453b86b1a22c688d7029c688d622358d39,
                  0x58d39811ac68eb1a230288c0a72e29cb811a34e5c0a97029c688d7029ca0a72e,
                  0x88d634e58d39702a5c0a71a1ae0539414e5c35970d634458d11ae09c688d6223,
                  0x4e5053970d5a29cb8172e0534414d11ac646b1a29dc358d1163446b8271a2358])
                  (by decide +kernel)))
              (.append (middle := 9216) (q := ⟨12222648467877585554, 11445760800836869152⟩)
                (.block 512 (pack [
                  0x3446b111ac69cc08d634758d11814460539714e5c08d1a72e054b814e3446b81,
                  0x8829a20a72e09cb81446b1cb814e3446b814e5053970d65c358d1163446b814e,
                  0x4e5053970d63453970288d6397029dc0a72c69cb1a235688d63941446b1a1ac6,
                  0x8d634358d10539758d11a3446b2e29a2358c8d63453970d634458d11ae046b81,
                  0x70d634458d11ae0538d11ac446b1a7302358d1d63446053963446ad11ac72828,
                  0x18172c688d5a2358e50511ac686b1a20a9758d11a3446b2e053446b191ac68a7])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x11ae0538d11ac446b1a72c69cb8152e0538d14e3446b111ac69cc08d634758d1,
                  0xd11ab446b1ca0a2358d0d634414d10539704e5c0a230288d634358d10539758d,
                  0x29a2358c8d63453970d634458d11ae09c688d622358d39811ac68eb1a2302e58,
                  0x235c08d634758d118172c688d5a2358e50511ac686b1a20a9758d11a3446b2e,
                  0x9cc0a72eb1cbac688d1a23597029a2358d39702358d1d634460511814e5c5397,
                  0x1ac68eb1a2302e58d11ab446b1ca0a2358d0d6344152eb1a234688d65c359702])
                  (by decide +kernel))))
            (.append (middle := 10752) (q := ⟨8282032232643544463, 8352301564965601293⟩)
              (.append (middle := 10240) (q := ⟨6187263530994716924, 8025857987401417292⟩)
                (.block 512 (pack [
                  0x4bac688d1a23597029a2358c8d63453b86b1a22c688d7029c688d622358d3981,
                  0xae09c688d622358d39702358d1d6344605cb1a235688d63970288d634358d105,
                  0x4ee053963446053970d634539702e5c0a68829a2358c8d63453970d634458d11,
                  0x8d65c0a72c688c0a72e29cb811ae046b1a3ac688c0b963446ad11ac72eb1cb81,
                  0xe5c0a2358d0d6344152eb1a234688d65c0a688d632358d14e34539702e5c0a68,
                  0x970d65c358d1163446b8271a235888d634e5c08d634758d118172c688d5a2358])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x22358d39811ac68eb1a230288c0a72e29cb811a34e5c0a97029c686b814e5053,
                  0x9ca0a72e1ab4539702e5c0a68829a2358c8d63453b86b1a22c688d7029c688d6,
                  0x181446b1a1ac68829cbac688d7029c688d622358d39634e5c0a97029c688d702,
                  0xa71a1ae0539414e5c358d14e5c0b97029a3acb814e605397588829cb8272e051,
                  0xa72eb110539704e5c0a2358e5c0a77029cb191814e5c539702358d39702a5c0,
                  0xb8a72e0468d39702a5c0a71a235c0a72829cb86ad14e5c0b97029a23597029cc])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x829a2358c8d63453970d63446053963446ad11ac72eb1cb814ee05396323029c,
                0x2c6460539714e5c08d634e5c0a97029c686b814e5053970d634539702e5c0a68,
                0x8d1054bac688d1a235970d65c0a73029cbac4414e5c13970288d6397029dc0a7,
                0x60539758d10539704e5c0a22c72e053b814e58d3963446ad11ac728288d63435,
                0xe5c539702358d39702a5c0a71a1ae0539414e5c358d14e5c0b97029a3acb814e,
                0x47597029cc0a72eb1cbac688d1a23597029a2358d39702358d1d634460511814])
                (by decide +kernel))))
          (.append (middle := 13312) (q := ⟨8081843468221088690, 5976047182479026925⟩)
            (.append (middle := 12288) (q := ⟨11072097396071849405, 7125255495706917667⟩)
              (.append (middle := 11776) (q := ⟨5799097301507075213, 10082951926707709400⟩)
                (.block 512 (pack [
                  0x39634460539714e5c08d1a72e054b814e3446b814e5053970d5a29cb8172e053,
                  0x63446053963446ad11ac728288d634358d10534414e5c13970288b1cb814ee05,
                  0x29dc0a72c6460539714e5c08d1a72e054b814e34538d11ac446b1a7302358d1d,
                  0x58d1163446b8271a235888d634e5c08d634758d118172c688d5a2358e5d63970,
                  0x5cb1a235688d63941446b1a1ac6882a5d634468d11acb8a688d632358d14e5c3,
                  0x688d65c0a688d634e5c08d634758d11814460539714e5c08d702358d1d634460])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x6ad11ac728288d634358d1054bac688d1a235970d65c0a73029cbac72eb1a234,
                  0x88d632358d14ee1ac688b1a235c0a71a235888d634e6046b1a3ac688c0b96344,
                  0xd6397029dc0a72c69cb1a235688d63941446b1a1ac6882a5d634468d11acb8a6,
                  0x6b1a29c68a72e05cb814d1053446b191ac68a72e1ac688c0a72c688d5a2358e5,
                  0x1a3ac688c0b963446ad11ac728288d634358d1054bac688d1a2359714d11ac64,
                  0xb1a234688d65c53446b191ac68a72e1ac688b1a235c138d11ac446b1a72e046b])
                  (by decide +kernel)))
              (.append (middle := 12800) (q := ⟨11093075217951593444, 9133636287781416984⟩)
                (.block 512 (pack [
                  0x271a235888d634e6046b1a3ac688c0a72c688d5a2358e50511ac686b1a20a72e,
                  0x63941446b1a1ac68829cbac688d1a2359714d11ac646b1a29dc358d1163446b8,
                  0x29cb86b2e1ac688b1a235c138d11ac446b1a7302358d1d6344605cb1a235688d,
                  0x58c8d63453b86b1a22c688d704e3446b111ac69cb1a72e054b814e3435c0a728,
                  0x46b1a3ac688c0b963446ad11ac72e0511ac686b1a20a9758d11a3446b2e29a23,
                  0xd5a29cb8172e0534414d11ac646b1a29dc358d1163446b8271a235888d634e60])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x344152eb1a234688d65c53446b191ac68a770d634458d11ae046b814e5053970,
                  0x2c688d704e3446b111ac69cc08d634758d11814e58d11ab446b1ca0a2358d0d6,
                  0x446ad11ac728288d634358d10539758d11a3446b2e29a2358c8d63453b86b1a2,
                  0x3446b191ac68a770d634458d11ae0538d11ac446b1a7302358d1d63446053963,
                  0x9cc08d634758d118172c688d5a2358e50511ac686b1a20a9758d11a3446b2e05,
                  0x8d1054bac688d1a2359714d11ac646b1a29dc358d1163446b814e3446b111ac6])
                  (by decide +kernel))))
            (.append (middle := 14336) (q := ⟨6614826155089417151, 8115766928767082398⟩)
              (.append (middle := 13824) (q := ⟨10739834427000884756, 12631214772868503256⟩)
                (.block 512 (pack [
                  0xd634414d10539704e5c0a22c72e053b814e58d3963446ad11ac728288d63435,
                  0x634458d11ae09c688d622358d39811ac68eb1a2302e58d11ab446b1ca0a2358d,
                  0x72c688d5a2358e50511ac686b1a20a9758d11a3446b2e29a2358c8d63453970d,
                  0xa23597029a2358d39702358d1d634460511814e5c53970235c08d634758d1181,
                  0xab446b1ca0a2358d0d6344152eb1a234688d65c3597029cc0a72eb1cbac688d1,
                  0x2358c8d63453b86b1a22c688d7029c688d622358d39811ac68eb1a2302e58d11])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x2358d1d6344605cb1a235688d63970288d634358d1054bac688d1a23597029a,
                  0x4152eb1a234688d65c53446b191ac68a770d634458d11ae09c688d622358d397,
                  0x22c688d7029c688d63970288d634358d10534414e5c13970288c0a2358d0d634,
                  0x34468d11acb8a688d632358d14ee1ac688b1a235c08d7029ca0a72e1acb86b1a,
                  0x9c688d622358d39811ac68eb1a23029cb1a235688d63941446b1a1ac6882a5d6,
                  0x970d65c0a73029cbac72eb1a234688d65c53446b191ac68a770d634458d11ae0])
                  (by decide +kernel)))
              (.block 512 (pack [
                0xc446b1a72c69cb8152e0538d14e3446b111ac69cb811ac68829cbac688d1a235,
                0x46b1a1ac6882a5d634468d11acb8a688d632358d14ee1ac688b1a235c138d11a,
                0xb86b1a22c688d704e3446b111ac69cb811ac68eb1a2302e58d11ab446b1cb814,
                0xa7302358d1d634460511814e5c5397023469cb8152e0538d0d7029ca0a72e1ac,
                0xe5c3568a72e05cb814d1053446b191ac68a770d634458d11ae0538d11ac446b1,
                0x4e5c0a22c72e053b814e58d11814e5c5397023469cb8152e0538d11ae0539414])
                (by decide +kernel))))))
      (.append (middle := 22528) (q := ⟨8041370696420634842, 12414300777901903755⟩)
        (.append (middle := 18944) (q := ⟨10431881262856538651, 7826257379059009214⟩)
          (.append (middle := 16896) (q := ⟨11067942481172464487, 7129153061690628654⟩)
            (.append (middle := 15872) (q := ⟨6411762100343791241, 7600351414108849247⟩)
              (.append (middle := 15360) (q := ⟨10657202764058123381, 11019435876911901876⟩)
                (.block 512 (pack [
                  0x38d11ac446b1a72e046b1a20a72eb1a234688d65c3597029cc0a72eb11053970,
                  0x6220a72e09cb81446b1cb814ee05396323029cb8a72e046b1a72e054b814e345,
                  0x68a770d634458d11ae046b814e5053970d5a29cb8172e053446b2e0539814e5d,
                  0xa72e1ac68a72e05cb814d1d65c0a73029cbac72eb1a234688d65c53446b191ac,
                  0x8272e0511ac72e053b814e58c8c0a72e29cb811ac69cb8152e0538d0d7029ca0,
                  0x1ae0539414e5c35970d634458d11ae0538d11ac72e0511ac686b1a20a68829cb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xeb1a20a72e09cb814458e5c0a77029cb1a23029cb8a72e0468d39702a5c0a71a,
                  0x2e046b1a72e054b814e3435c0a72829cb86b1a29cb8172e05347597029cc0a72,
                  0x2e5c0a68eb2e0539814e5d6220a72e09cb81446b1cb814ee05396323029cb8a7,
                  0x8c0a72e29cb811ae046b1a3ac688c0a72c688d65c0a688d632358d14e3453970,
                  0xac68a72e05cb814d1d65c0a73029cbac68829cb8272e05116397029dc0a72c68,
                  0x8d14ee1ac688b1a235c138d11ac446b1a72c69cb8152e0538d0d7029ca0a72e1])
                  (by decide +kernel)))
              (.append (middle := 16384) (q := ⟨9126225806051889863, 5661180608375632859⟩)
                (.block 512 (pack [
                  0xa72e0468d39702a5c0a71a235c0a72829cb86ad14e5c0b97029a20a688d63235,
                  0x34688d65c3597029cc0a72eb1a20a72e09cb814458e5c0a77029cb1a23029cb8,
                  0x6460539714e5c08d1a72e054b814e34538d11ac446b1a72e046b1a20a72eb1a2,
                  0xe1ab4539702e5c0a688d65c0a73029cbac4414e5c13970288d6397029dc0a72c,
                  0x2e05116397029dc0a72c688c0a72e29cb811a34e5c0a97029c688d7029ca0a72,
                  0xc53970235c08d634758d118172c688d5a2358e50511ac686b1a20a68829cb827])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa234688d65c3597029cc0a72eb110539704e5c0a2358e5c0a77029cb191814e5,
                  0x814e5c53970235c08d634758d118172c688d5a2358e5c0a2358d0d6344152eb1,
                  0x29cb1a235688d63941446b1a1ac68829a20a72e09cb814458e5c0a77029cb191,
                  0x597029a2358c8d63453b86b1a22c688d7029c688d622358d39811ac68eb1a230,
                  0x46b1a7302358d1d6344605cb1a235688d63970288d634358d1054bac688d1a23,
                  0xb1a234688d65c3597029cc0a72eb1a20a72e046b1a72e054b814e34538d11ac4])
                  (by decide +kernel))))
            (.append (middle := 17920) (q := ⟨11636345832438147794, 11666118211448830920⟩)
              (.append (middle := 17408) (q := ⟨8919576322918504529, 7414166626406921605⟩)
                (.block 512 (pack [
                  0xa20a72e09cb814458e5c0a77029cb1a72c688d5a2358e50511ac686b1a20a72e,
                  0x4152eb1a234688d65c53446b191ac68a71a29cb8172e05347597029cc0a72eb1,
                  0x8d1054bac688d1a235970d65c0a73029cbac4414e5c13970288c0a2358d0d634,
                  0x60539758d10539704e5c0a22c72e053b814e58d3963446ad11ac728288d63435,
                  0x634358d10539758d11a3446b2e29a2358c8d634538d14e5c0b97029a3acb814e,
                  0xc138d11ac446b1a72c69cb8152e0538d11ae0539758d10539704e5c0a230288d])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xd634414d10539704e5c0a2358e5c0a71a235c0a72829cb86b2e1ac688b1a235,
                  0xa77029cb191814e5c53970235c08d634758d118172c688d5a2358e5c0a2358d,
                  0x2358d0d6344152eb1a234688d65c3597029cc0a72eb110539704e5c0a2358e5c,
                  0x8288d634358d10534414e5c13970288b1cb814ee0539634e58d11ab446b1ca0a,
                  0x511ac72e053b814e58c8c0a72e29cb811ae046b1a3ac688c0b963446ad11ac72,
                  0x1ac72e0511ac686b1a20a9758d11a3446b2e1acb814e605397588829cb8272e0])
                  (by decide +kernel)))
              (.append (middle := 18432) (q := ⟨11066093370084624212, 6335058784487573286⟩)
                (.block 512 (pack [
                  0xc688b1a235c08d7029ca0a72e1ac68a72e0511ac72e053b814e58d3963446ad1,
                  0xe58d11ab446b1ca0a2358d0d634414e5d634468d11acb8a688d632358d14ee1a,
                  0xb814d11ac646b1a29dc358d1163446b814e3446b111ac69cc08d634758d11814,
                  0x29a3acb814e605397588829cb8272e051181446b1a1ac6882a5d634468d11ac,
                  0xd11ac728288d634358d10539758d11a3446b2e29a2358c8d634538d14e5c0b97,
                  0xc0b97029a3acb814e60539758d10539704e5c0a22c72e053b814e58d3963446a])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa72e09cb814460511ac686b1a20a9758d11a3446b2e29a2358c8d634538d14e5,
                  0x1a72e054b814e3446b814e5053970d5a29cb8172e053446b2e0539814e5d6220,
                  0x68eb2e0539814e5d634414e5c13970288b1cb814ee0539634460539714e5c08d,
                  0x6ad11ac72e0511ac68a72e1ac688b1a235c08d7029ca0a72e1ab4539702e5c0a,
                  0xd11a3446b2e1acb814e605397588829cb8272e0511ac72e053b814e58d396344,
                  0xc0a72e29cb811ae046b1a3ac688c0b963446ad11ac72e0511ac686b1a20a9758])
                  (by decide +kernel)))))
          (.append (middle := 20992) (q := ⟨8712357353273493701, 7570570539056608395⟩)
            (.append (middle := 19968) (q := ⟨10882727512642527560, 6966558615539191656⟩)
              (.append (middle := 19456) (q := ⟨9311074535453020745, 10501071128482388745⟩)
                (.block 512 (pack [
                  0x34e58d11ab446b1ca0a2358d0d634414d10539704e5c0a22c72e053b814e58c8,
                  0xd1054bac688d1a235970d65c0a73029cbac4414e5c13970288b1cb814ee05396,
                  0xc0a72c6460539714e5c08d702358d1d6344605cb1a235688d63970288d634358,
                  0x6b1a22c688d7029c688d63970288d634358d10534414e5c13970288d6397029d,
                  0xd10539758d11ae0538d11ac446b1a72c69cb8152e0538d0d7029ca0a72e1acb8,
                  0x4e5c358d14e5c0b97029a3acb814e60539758d10539704e5c0a230288d634358])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x4e5c0a2358e5c0a77029cb191814e5c539702358d39702a5c0a71a1ae053941,
                  0x2e054b814e3435c0a72829cb86ad14e5c0b97029a23597029cc0a72eb1105397,
                  0x8e5c0a77029cb1a72c688d5a2358e5d6397029dc0a72c6460539714e5c08d1a7,
                  0x29c686b814e5053970d65c358d1163446b811ae0539414e5c358d14e5c0a235,
                  0xe60539758d10539704e5c0a22c72e053b814e58c8c0a72e29cb811a34e5c0a97,
                  0x539714e5c08d1a72e054b814e3435c0a72829cb86ad14e5c0b97029a3acb814])
                  (by decide +kernel)))
              (.append (middle := 20480) (q := ⟨8712357353273493701, 5886268222693393595⟩)
                (.block 512 (pack [
                  0xa29c68a72e05cb814d11acb814e58d11814e5c53970235c08d634758d1181446,
                  0x9cb811a34e5c0a97029c686b814e5053970d5a29cb8172e0534414d11ac646b1,
                  0x5cb814d11acb814e605397588829cb8272e0511ac72e053b814e58c8c0a72e2,
                  0xe053b814e58d11814e5c5397023469cb8152e0538d11ae0539414e5c3568a72e,
                  0xd39702358d10539758d11a3446b2e1acb814e60539758d10539704e5c0a22c72,
                  0xb1a72e046b1a3ac688c0a23029cb8a72e0468d39702a5c0a71a29c688d622358])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x14e5053970d5a29cb8172e053446b2e0539814e5d639758d11a3446b2e053446,
                  0x511ac686b1a20a9758d11a3446b2e053446b191ac68a770d634458d11ae046b8,
                  0xb8a688d632358d14e34539702e5c0a68eb2e0539814e5d6220a72e09cb814460,
                  0x8d70235c0a72829cb86ad14e5c0b97029a3acb814e60539758e5d634468d11ac,
                  0xe5c0a230288d634358d1054bac688d1a23597029a2358c8d63453b86b1a22c68,
                  0xb1a23597029a2358c8d634538d14e5c0b97029a23597029cc0a72eb110539704])
                  (by decide +kernel))))
            (.append (middle := 22016) (q := ⟨11069425353131498717, 7124437145074518436⟩)
              (.append (middle := 21504) (q := ⟨11085222080876527976, 9339337479581277061⟩)
                (.block 512 (pack [
                  0x34414e5c13970288b1cb814ee05396323029cb8a72e046b811ac68eb1a23029c,
                  0x8d634e5c0a97029c686b814e5053970d634539702e5c0a68eb2e0539814e5d6,
                  0x235970d65c0a73029cbac4414e5c13970288d6397029dc0a72c6460539714e5c,
                  0x4e5c0a22c72e053b814e58d3963446ad11ac728288d634358d1054bac688d1a,
                  0xd11a3446b2e29a2358c8d634538d14e5c0b97029a3acb814e60539758d105397,
                  0x539704e5c0a22c72e053b814e58d3963446ad11ac728288d634358d10539758])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x172c688d5a2358e5c0a2358d0d6344152eb1a234688d65c3597029cc0a72eb11,
                  0xacb8a688d632358d14e5c358d1163446b8271a235888d634e5c08d634758d118,
                  0x72e046b811ac68eb1a2302e58d11ab446b1ca0a2358d0d634414e5d634468d11,
                  0xc688d1a23597029a2358c8d634538d14e5c0b97029a23597029cb1a23029cb8a,
                  0xd14e5c0b97029a23597029cc0a72eb110539704e5c0a230288d634358d1054ba,
                  0xd639758d11a3446b2e29a2358c8d63453b86b1a22c688d70235c0a72829cb86a])
                  (by decide +kernel)))
              (.block 512 (pack [
                0xc6882a5d634468d11acb8a688d632358d14e34539702e5c0a68eb2e0539814e5,
                0x414e5c3568a72e05cb814d11acb814e605397588829cb8272e051181446b1a1a,
                0x4e60539758e5d634468d11acb814d11ac646b1a29dc358d1163446b811ae0539,
                0xa29c688d622358d39811ac68eb1a230288c0a72e29cb811ac69cb814d11acb81,
                0x358d10539758d11a3446b2e1acb814e60539758d10539702358d39702a5c0a71,
                0x4458d11ae0538d11ac446b1a7302358d1d63446053963446ad11ac728288d634])
                (by decide +kernel)))))
        (.append (middle := 26112) (q := ⟨8734818047112271970, 11463874722384021860⟩)
          (.append (middle := 24576) (q := ⟨9780023316795583556, 5640099637347762225⟩)
            (.append (middle := 23552) (q := ⟨10444549254937512854, 8798637074862583291⟩)
              (.append (middle := 23040) (q := ⟨7072589816310039989, 8154903974096934227⟩)
                (.block 512 (pack [
                  0x3446ad11ac72e0511ac686b1a20a9758d11a3446b2e053446b191ac68a770d63,
                  0x414d11ac646b1a29dc358d1163446b8271a235888d634e6046b1a3ac688c0b96,
                  0x4e5c08d702358d1d63446053963446b2e053446b191ac68a71a29cb8172e0534,
                  0x58c8d63453b86b1a22c688d704e3446b111ac69cc08d634758d1181446053971,
                  0x46b1a3ac688c0b963446ad11ac728288d634358d10539758d11a3446b2e29a23,
                  0x970d634458d11ae046b814e5053970d65c358d1163446b8271a235888d634e60])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x58d118172c688d5a2358e5d6397029dc0a72c69cb1a235688d63970288d63453,
                  0x88d1a23597029a2358c8d63453b86b1a22c688d704e3446b111ac69cc08d6347,
                  0x688d622358d39702358d1d6344605cb1a235688d63970288d634358d1054bac6,
                  0x8288d634358d10539758d11a3446b2e29a2358c8d63453970d634458d11ae09c,
                  0x86b2e1ac688b1a235c138d11ac446b1a7302358d1d63446053963446ad11ac72,
                  0xd5a2358e5c0a2358d0d634414d10539704e5c0a2358e5c0a71a235c0a72829cb])
                  (by decide +kernel)))
              (.append (middle := 24064) (q := ⟨7582214616835876097, 10104833432658541319⟩)
                (.block 512 (pack [
                  0x39704e5c0a2358e5c0a77029cb191814e5c53970235c08d634758d118172c688,
                  0xe58d11ab446b1ca0a2358d0d6344152eb1a234688d65c3597029cc0a72eb1105,
                  0xc0b963446ad11ac728288d634358d10534414e5c13970288b1cb814ee0539634,
                  0x397588829cb8272e0511ac72e053b814e58c8c0a72e29cb811ae046b1a3ac688,
                  0x814e58d3963446ad11ac72e0511ac686b1a20a9758d11a3446b2e1acb814e605,
                  0x688d632358d14ee1ac688b1a235c08d7029ca0a72e1ac68a72e0511ac72e053b])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xcc08d634758d11814e58d11ab446b1ca0a2358d0d634414e5d634468d11acb8a,
                  0x882a5d634468d11acb814d11ac646b1a29dc358d1163446b814e3446b111ac69,
                  0xd634538d14e5c0b97029a3acb814e605397588829cb8272e051181446b1a1ac6,
                  0x3b814e58d3963446ad11ac728288d634358d10539758d11a3446b2e29a2358c8,
                  0x358c8d634538d14e5c0b97029a3acb814e60539758d10539704e5c0a22c72e05,
                  0xb2e0539814e5d6220a72e09cb814460511ac686b1a20a9758d11a3446b2e29a2])
                  (by decide +kernel))))
            (.append (middle := 25600) (q := ⟨6220543105826629121, 10452502249920316480⟩)
              (.append (middle := 25088) (q := ⟨12826180505063021333, 10174933903967083742⟩)
                (.block 512 (pack [
                  0x34460539714e5c08d1a72e054b814e3446b814e5053970d5a29cb8172e053446,
                  0x2e1ab4539702e5c0a68eb2e0539814e5d634414e5c13970288b1cb814ee05396,
                  0x53b814e58d3963446ad11ac72e0511ac68a72e1ac688b1a235c08d7029ca0a7,
                  0x11ac686b1a20a9758d11a3446b2e1acb814e605397588829cb8272e0511ac72e,
                  0x2c72e053b814e58c8c0a72e29cb811ae046b1a3ac688c0b963446ad11ac72e05,
                  0x288b1cb814ee0539634e58d11ab446b1ca0a2358d0d634414d10539704e5c0a2])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x8d63970288d634358d1054bac688d1a235970d65c0a73029cbac4414e5c13970,
                  0x13970288d6397029dc0a72c6460539714e5c08d702358d1d6344605cb1a23568,
                  0xd7029ca0a72e1acb86b1a22c688d7029c688d63970288d634358d10534414e5c,
                  0x5c0a230288d634358d10539758d11ae0538d11ac446b1a72c69cb8152e0538d0,
                  0xa3446b2e29a2358c8d634538d14e5c0b97029a3acb814e60539758d10539704e,
                  0x9704e5c0a22c72e053b814e58d3963446ad11ac728288d634358d10539758d11])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x14e5c13970288c0a2358d0d6344152eb1a234688d65c3597029cc0a72eb11053,
                0x9cbac688d1a2359714d11ac646b1a29c68a72e05cb814d1d65c0a73029cbac44,
                0xbac68829cb8272e05116397029dc0a72c69cb1a235688d63941446b1a1ac6882,
                0x152e0538d14e3446b111ac69cb811ac68829cbac688d1a235970d65c0a73029c,
                0x7029cc0a72eb110539704e5c0a2358e5c0a77029cb191814e5c5397023469cb8,
                0x23029cb8a72e0468d39702a5c0a71a235c0a72829cb86ad14e5c0b97029a2359])
                (by decide +kernel))))
          (.append (middle := 28160) (q := ⟨8729383507636672271, 6474279292093100429⟩)
            (.append (middle := 27136) (q := ⟨12439040454810709484, 9428954354987751919⟩)
              (.append (middle := 26624) (q := ⟨8711534421420983288, 11425101877348220542⟩)
                (.block 512 (pack [
                  0x605cb1a235688d63941446b1a1ac68829a20a72e09cb814458e5c0a77029cb1a,
                  0x9cbac4414e5c13970288d6397029dc0a72c6460539714e5c08d702358d1d6344,
                  0xd6344605cb1a235688d63970288d634358d1054bac688d1a235970d65c0a7302,
                  0xc686b1a20a68829cb8272e05116397029dc0a72c6460539714e5c08d702358d1,
                  0xac688b1a235c0a71a235888d634e6046b1a3ac688c0a72c688d5a2358e50511a,
                  0x72c688d5a2358e5c0a2358d0d6344152eb1a234688d65c0a688d632358d14ee1])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x29cbac68829cb811ac69cb8152e0538d14e3446b111ac69cc08d634758d1181,
                  0x9dc0a72c69cb1a235688d63941446b1a1ac68829cbac688d1a235970d65c0a73,
                  0x1ac646b1a29c68a72e05cb814d1d65c0a73029cbac68829cb8272e0511639702,
                  0x597029cc0a72eb110539704e5c0a230288d634358d1054bac688d1a2359714d1,
                  0x88b1cb814ee0539634e58d11ab446b1ca0a2358d0d6344152eb1a234688d65c3,
                  0x1acb8a688d632358d14e34539702e5c0a68eb2e0539814e5d634414e5c139702])
                  (by decide +kernel)))
              (.append (middle := 27648) (q := ⟨12720011771088086357, 9915699411185333697⟩)
                (.block 512 (pack [
                  0xe054b814e3446b814e5d634414e5c13970288c0a2358d0d634414e5d634468d1,
                  0xac688d1a23597029a2358c8d63453b86b1a22c688d704e3446b111ac69cb1a72,
                  0x9c688d622358d39702358d1d6344605cb1a235688d63970288d634358d1054b,
                  0xa68eb2e0539814e5d639758d11a3446b2e29a2358c8d63453970d634458d11ae,
                  0x88d65c0a688d632358d14ee1ac688b1a235c08d7029ca0a72e1ab4539702e5c0,
                  0x2e5c0a688d65c0a73029cbac4414e5c13970288c0a2358d0d6344152eb1a2346])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x34468d11acb8a688d632358d14ee1ac688b1a235c08d7029ca0a72e1ab453970,
                  0xd39702a5c0a71a1ae0539414e5c358d14e5c0b97029a3acb814e60539758e5d6,
                  0x23597029cc0a72eb110539704e5c0a2358e5c0a77029cb191814e5c539702358,
                  0x6b814e3446b111ac69cb1a72e054b814e3435c0a72829cb86ad14e5c0b97029a,
                  0x702e5c0a68eb2e0539814e5d634414e5c13970288c0a2358d0d634414e5d6344,
                  0x8d11ab446b1ca0a2358d0d634414e5d634468d11acb8a688d632358d14e34539])
                  (by decide +kernel))))
            (.append (middle := 29184) (q := ⟨8088710681697657149, 5994453169985369881⟩)
              (.append (middle := 28672) (q := ⟨8067732859817913110, 12408168091645325060⟩)
                (.block 512 (pack [
                  0x4bac688d1a235970d65c0a73029cbac4414e5c13970288b1cb814ee0539634e5,
                  0x8a71a29cb8172e05347597029cc0a72eb110539704e5c0a230288d634358d105,
                  0x29cb1a72c688d5a2358e50511ac686b1a20a72eb1a234688d65c53446b191ac6,
                  0x6b1a20a72eb1a234688d65c3597029cc0a72eb1a20a72e09cb814458e5c0a770,
                  0x8d634758d11814460539714e5c08d1a72e054b814e34538d11ac446b1a72e04,
                  0x72e1ab4539702e5c0a688d65c0a73029cbac72eb1a234688d65c0a688d634e5c])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xd6344152eb1a234688d65c0a688d632358d14ee1ac688b1a235c08d7029ca0a,
                  0xac646b1a29c68a72e05cb814d1d65c0a73029cbac4414e5c13970288c0a2358d,
                  0xb814e5053970d5a29cb8172e05347597029cc0a72eb1cbac688d1a2359714d11,
                  0x60511ac686b1a20a9758d11a3446b2e053446b191ac68a770d634458d11ae046,
                  0x2e053446b191ac68a71a29cb8172e053446b2e0539814e5d6220a72e09cb8144,
                  0xb8272e05116397029dc0a72c6460539714e5c08d702358d1d63446053963446b])
                  (by decide +kernel)))
              (.block 512 (pack [
                0xcb8152e0538d0d7029ca0a72e1ac68a72e05cb814d1d65c0a73029cbac68829c,
                0xacb814e605397588829cb8272e0511ac72e053b814e58c8c0a72e29cb811ac69,
                0x4458e5c0a77029cb1a72c688d5a2358e50511ac686b1a20a9758d11a3446b2e1,
                0x8d65c53446b191ac68a71a29cb8172e05347597029cc0a72eb1a20a72e09cb81,
                0x9cb814458e5c0a77029cb1a72c688d5a2358e50511ac686b1a20a72eb1a23468,
                0x1ab446b1cb81446b1a1ac6882a5d634468d11acb86b2e0539814e5d6220a72e0])
                (by decide +kernel)))))))
    (.append (middle := 44544) (q := ⟨8547866761282415894, 6542656640712295377⟩)
      (.append (middle := 37376) (q := ⟨11962351330181002331, 9342578779311747289⟩)
        (.append (middle := 33792) (q := ⟨10519897267316834255, 9695691913777733690⟩)
          (.append (middle := 31744) (q := ⟨6309382042139435138, 7416369643880662617⟩)
            (.append (middle := 30720) (q := ⟨12211413149797580111, 11418897056756781584⟩)
              (.append (middle := 30208) (q := ⟨7124084716486447214, 6258241495004071672⟩)
                (.block 512 (pack [
                  0x11ac646b1a29cb86b1a22c688d704e3446b111ac69cb811ac68eb1a2302e58d1,
                  0x702358d1d6344605cb1a235688d63941446b1a1ac68829cbac688d1a2359714d,
                  0x446b2e053446b191ac68a71a29cb8172e053446b2e0539634460539714e5c08d,
                  0x172e053446b2e0539814e5d6220a72e09cb814460511ac686b1a20a9758d11a3,
                  0x1a234688d65c53446b191ac68a770d634458d11ae046b814e5053970d5a29cb8,
                  0xbac688d1a2359714d11ac646b1a29c68a72e05cb814d1d65c0a73029cbac72eb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x6ad14e5c0b97029a23597029cc0a72eb110539704e5c0a230288d634358d1054,
                  0x2eb1cbac688d1a23597029a2358c8d63453b86b1a22c688d70235c0a72829cb8,
                  0x1ac446b1a7302358d1d634460511814e5c539702358d397029a23597029cc0a7,
                  0x11ac686b1a20a72eb1a234688d65c53446b191ac68a72e1ac688b1a235c138d1,
                  0xee1ac688b1a235c0a71a235888d634e6046b1a3ac688c0a72c688d5a2358e505,
                  0x18172c688d5a2358e5c0a2358d0d6344152eb1a234688d65c0a688d632358d14])
                  (by decide +kernel)))
              (.append (middle := 31232) (q := ⟨10835794022131144151, 11445728698037742456⟩)
                (.block 512 (pack [
                  0x5c0a68829a2358c8d63453b86b1a22c688d704e3446b111ac69cc08d634758d1,
                  0xa72e29cb811ae046b1a3ac688c0a72c688d65c0a688d632358d14e34539702e,
                  0xc53446b191ac68a770d634458d11ae09c688d622358d39811ac68eb1a230288c,
                  0xc69cc08d634758d118172c688d5a2358e50511ac686b1a20a72eb1a234688d65,
                  0xac68a72e1ac688b1a235c08d7029ca0a72e1acb86b1a22c688d704e3446b111a,
                  0x1ac68eb1a2302e58d11ab446b1cbac72e053b814e58d3963446ad11ac72e0511])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa9758d11a3446b2e053446b191ac68a770d634458d11ae09c688d622358d3981,
                  0x35c138d11ac446b1a72e046b1a3ac688c0b963446ad11ac72e0511ac686b1a20,
                  0xb814460511ac686b1a20a72eb1a234688d65c53446b191ac68a72e1ac688b1a2,
                  0x58d1163446b8271a235888d634e58d39702a5c0a71a235c0a72eb1a20a72e09c,
                  0x1cb81446b1a1ac68829a20a72e09cb81446b1cb814e3446b814e5053970d65c3,
                  0xb81446b1cb814ee05396323029cb8a72e046b811ac68eb1a2302e58d11ab446b])
                  (by decide +kernel))))
            (.append (middle := 32768) (q := ⟨7153118922824076170, 12191474028303055544⟩)
              (.append (middle := 32256) (q := ⟨5984149278291025544, 10312593373262421882⟩)
                (.block 512 (pack [
                  0x5688d63941446b1a1ac6882a5d634468d11acb86b2e0539814e5d6220a72e09c,
                  0x88d5a2358e50511ac686b1a20a68829cb8272e05116397029dc0a72c69cb1a23,
                  0x539704e5c0a2358e5c0a77029cb191814e5c53970235c08d634758d118172c6,
                  0xa72c688d5a2358e5c0a2358d0d6344152eb1a234688d65c3597029cc0a72eb11,
                  0x46b1a29dc358d1163446b811ae0539414e5c358d14e5c0a2358e5c0a77029cb1,
                  0x68eb1a23029cb1a235688d63941446b1a1ac68829cbac688d1a2359714d11ac6])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xc688d1a23597029a2358c8d63453b86b1a22c688d7029c688d622358d39811ac,
                  0x9c688d622358d39702358d1d6344605cb1a235688d63970288d634358d1054ba,
                  0x288c0a2358d0d6344152eb1a234688d65c53446b191ac68a770d634458d11ae0,
                  0xca0a72e1acb86b1a22c688d7029c688d63970288d634358d10534414e5c13970,
                  0x46b1a1ac6882a5d634468d11acb8a688d632358d14ee1ac688b1a235c08d7029,
                  0x770d634458d11ae09c688d622358d39811ac68eb1a23029cb1a235688d639414])
                  (by decide +kernel)))
              (.append (middle := 33280) (q := ⟨11092455533481902480, 12090280149435790751⟩)
                (.block 512 (pack [
                  0x829cbac688d1a235970d65c0a73029cbac72eb1a234688d65c53446b191ac68a,
                  0x88b1a235c138d11ac446b1a72c69cb8152e0538d14e3446b111ac69cb811ac68,
                  0x8d11ab446b1cb81446b1a1ac6882a5d634468d11acb8a688d632358d14ee1ac6,
                  0x14d11ac646b1a29cb86b1a22c688d704e3446b111ac69cb811ac68eb1a2302e5,
                  0xd39811ac68eb1a23029cb1a235688d63941446b1a1ac68829cbac688d1a23597,
                  0x4e5d639758d11a3446b2e29a2358c8d63453b86b1a22c688d7029c688d622358])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x11ac446b1a72e046b1a3ac688c0a23029cb8a72e046b1a72e053446b2e053981,
                  0x3029cb8a72e046b1a72e054b814e3435c0a72829cb86b2e1ac688b1a235c138d,
                  0x68a71a235888d634e6046b1a3ac688c0b963446ad11ac72eb1cb814ee0539632,
                  0x11ae09c688d622358d39811ac68eb1a230288c0a72e29cb811a34e5c0a97029c,
                  0x7029cb191814e5c539702358d39702a5c0a71a1ae0539414e5c35970d634458d,
                  0x2a5c0a71a29c688d622358d39702358d1d6344605cb1a235688d639758e5c0a7])
                  (by decide +kernel)))))
          (.append (middle := 35840) (q := ⟨5580186321058354574, 8537725849280301217⟩)
            (.append (middle := 34816) (q := ⟨12805518724354017869, 10183911586860955458⟩)
              (.append (middle := 34304) (q := ⟨10317402699082833839, 9932356531556284361⟩)
                (.block 512 (pack [
                  0x60511ac686b1a20a9758d11a3446b2e1acb814e60539758d10539702358d3970,
                  0x1a235c0a71a235888d634e58d39702a5c0a71a235c0a72eb1a20a72e09cb8144,
                  0xd5a2358e5c0a2358d0d6344152eb1a234688d65c0a688d632358d14ee1ac688b,
                  0x8d632358d14e5c358d1163446b8271a235888d634e5c08d634758d118172c688,
                  0x702358d1d6344605cb1a235688d63941446b1a1ac6882a5d634468d11acb8a68,
                  0x29cbac72eb1a234688d65c0a688d634e5c08d634758d11814460539714e5c08d])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa3ac688c0b963446ad11ac728288d634358d1054bac688d1a235970d65c0a730,
                  0x634468d11acb8a688d632358d14ee1ac688b1a235c0a71a235888d634e6046b1,
                  0x72c688d5a2358e5d6397029dc0a72c69cb1a235688d63941446b1a1ac6882a5d,
                  0xa2359714d11ac646b1a29c68a72e05cb814d1053446b191ac68a72e1ac688c0a,
                  0xac446b1a72e046b1a3ac688c0b963446ad11ac728288d634358d1054bac688d1,
                  0x1ac686b1a20a72eb1a234688d65c53446b191ac68a72e1ac688b1a235c138d11])
                  (by decide +kernel)))
              (.append (middle := 35328) (q := ⟨11048194085910869759, 11883104340750290684⟩)
                (.block 512 (pack [
                  0xe1ac688b1a235c0a71a235888d634e6046b1a3ac688c0a72c688d5a2358e5051,
                  0x46b1ca0a2358d0d634414d10539704e5c0a2358e5c0a71a235c0a72829cb86b2,
                  0xb1a22c688d70235c0a72829cb86b1a29cb81446b1cb814ee0539634e58d11ab4,
                  0xcb1a235688d63941446b1a1ac68829cbac688d1a2359714d11ac646b1a29cb86,
                  0x6323029cb8a72e0468d39702a5c0a71a29c688d622358d39811ac68eb1a23029,
                  0x235c138d11ac446b1a72e046b1a3ac688c0b963446ad11ac72eb1cb814ee0539])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xc688c0a23029cb8a72e046b1a72e054b814e3435c0a72829cb86b2e1ac688b1a,
                  0x539702e5c0a68eb2e0539814e5d639758d11a3446b2e053446b1a72e046b1a3a,
                  0x16397029dc0a72c688c0a72e29cb811a34e5c0a97029c688d7029ca0a72e1ab4,
                  0x38d0d7029ca0a72e1ac68a72e05cb814d1d65c0a73029cbac68829cb8272e051,
                  0x634414d10539704e5c0a22c72e053b814e58c8c0a72e29cb811ac69cb8152e05,
                  0x9702a5c0a71a235c0a72829cb86b2e1ac688b1a235c0a71a2358e5c0a2358d0d])
                  (by decide +kernel))))
            (.append (middle := 36864) (q := ⟨9161670533142382910, 5639137018045642468⟩)
              (.append (middle := 36352) (q := ⟨9793007350047298334, 5620933146454191551⟩)
                (.block 512 (pack [
                  0x597029cc0a72eb1a20a72e09cb814458e5c0a77029cb1a23029cb8a72e0468d3,
                  0x88c0a2358d0d6344152eb1a234688d65c53446b191ac68a71a29cb8172e05347,
                  0x29c688d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4414e5c139702,
                  0xc688c0a72c688d5a2358e5d6397029dc0a72c688c0a72e29cb811a34e5c0a970,
                  0xd39702a5c0a71a1ae0539414e5c3568a72e05cb814d1053446b191ac68a72e1a,
                  0xc3597029cc0a72eb110539704e5c0a2358e5c0a77029cb191814e5c539702358])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x235c08d634758d118172c688d5a2358e5c0a2358d0d6344152eb1a234688d65,
                  0x88d63941446b1a1ac68829a20a72e09cb814458e5c0a77029cb191814e5c5397,
                  0x8c8d63453b86b1a22c688d7029c688d622358d39811ac68eb1a23029cb1a2356,
                  0x5c0a77029cb1a72c688d5a2358e50511ac686b1a20a9758d11a3446b2e29a235,
                  0x8a71a29cb8172e0534414d11ac646b1a29cb86b1a23029cb1a235688d639758e,
                  0xb1a2302e58d11ab446b1ca0a2358d0d6344152eb1a234688d65c53446b191ac6])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x11a3446b2e29a2358c8d63453b86b1a22c688d704e3446b111ac69cb811ac68e,
                0x814e3446b1cb81446b1a1ac68829a20a72e09cb814460511ac686b1a20a9758d,
                0xd65c53446b191ac68a770d634458d11ae046b814e5053970d65c358d1163446b,
                0x11ac69cc08d634758d11814e58d11ab446b1ca0a2358d0d6344152eb1a234688,
                0x1a1ac6882a5d634468d11acb814d11ac646b1a29dc358d1163446b814e3446b1,
                0xd634458d11ae09c688d622358d39811ac68eb1a2302e58d11ab446b1cb81446b])
                (by decide +kernel)))))
        (.append (middle := 40960) (q := ⟨12484897568128697561, 9003667713319513859⟩)
          (.append (middle := 39424) (q := ⟨10209181606637239139, 10136146771841593674⟩)
            (.append (middle := 38400) (q := ⟨11606804735418749000, 11612454928886909176⟩)
              (.append (middle := 37888) (q := ⟨7547035732958058155, 9931992331262233850⟩)
                (.block 512 (pack [
                  0x172c688d5a2358e50511ac686b1a20a9758d11a3446b2e053446b191ac68a770,
                  0x460511814e5c5397023469cb8152e0538d14e3446b111ac69cc08d634758d118,
                  0x8d11acb8a688d632358d14ee1ac688b1a235c138d11ac446b1a7302358d1d634,
                  0x8d622358d39811ac68eb1a2302e58d11ab446b1ca0a2358d0d634414e5d63446,
                  0x1a235888d634e58d39702a5c0a71a1ae0539414e5c35970d634458d11ae09c68,
                  0x970288d634358d1054bac688d1a2359714d11ac646b1a29dc358d1163446b827])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x58d14ee1ac688b1a235c138d11ac446b1a7302358d1d6344605cb1a235688d63,
                  0x758d118172c688d5a2358e5c0a2358d0d6344152eb1a234688d65c0a688d6323,
                  0x4468d11acb8a688d632358d14e5c358d1163446b8271a235888d634e5c08d634,
                  0xc688d622358d39702358d1d6344605cb1a235688d63941446b1a1ac6882a5d63,
                  0x88c0a2358d0d6344152eb1a234688d65c53446b191ac68a770d634458d11ae09,
                  0x1ac728288d634358d1054bac688d1a235970d65c0a73029cbac4414e5c139702])
                  (by decide +kernel)))
              (.append (middle := 38912) (q := ⟨9144847626162023789, 10685839146543847910⟩)
                (.block 512 (pack [
                  0x32358d14ee1ac688b1a235c0a71a235888d634e6046b1a3ac688c0b963446ad1,
                  0x7029dc0a72c69cb1a235688d63941446b1a1ac6882a5d634468d11acb8a688d6,
                  0x29c68a72e05cb814d1053446b191ac68a72e1ac688c0a72c688d5a2358e5d639,
                  0xc688c0b963446ad11ac728288d634358d1054bac688d1a2359714d11ac646b1a,
                  0x34688d65c53446b191ac68a72e1ac688b1a235c138d11ac446b1a72e046b1a3a,
                  0x4e5c53970235c08d634758d118172c688d5a2358e50511ac686b1a20a72eb1a2])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x82a5d634468d11acb814d11ac646b1a29c68a72e05cb814d11acb814e58d1181,
                  0xe5c3568a72e05cb814d11acb814e605397588829cb8272e051181446b1a1ac68,
                  0x688d639758e5c0a77029cb191814e5c5397023469cb8152e0538d11ae0539414,
                  0x5c0a72829cb86b1a29cb8172e0534414d11ac646b1a29cb86b1a23029cb1a235,
                  0x714d11ac646b1a29cb86b1a22c688d704e3446b111ac69cb1a72e054b814e343,
                  0x1ae046b814e5053970d5a29cb8172e05347597029cc0a72eb1cbac688d1a2359])
                  (by decide +kernel))))
            (.append (middle := 40448) (q := ⟨8736413712859227326, 6981214834351293347⟩)
              (.append (middle := 39936) (q := ⟨10899296974282001762, 5982075631601618661⟩)
                (.block 512 (pack [
                  0x11ac72e0511ac686b1a20a9758d11a3446b2e053446b191ac68a770d634458d1,
                  0xa72e046b1a72e054b814e34538d11ac446b1a72e046b1a3ac688c0b963446ad,
                  0x4e58d11ab446b1ca0a2358d0d6344152eb1a234688d65c3597029cc0a72eb1a2,
                  0xcb814d11ac646b1a29dc358d1163446b814e3446b111ac69cc08d634758d1181,
                  0x2e046b811ac68eb1a2302e58d11ab446b1cb81446b1a1ac6882a5d634468d11a,
                  0xad11ac728288d634358d10534414e5c13970288b1cb814ee05396323029cb8a7])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x39714e5c08d1a72e054b814e34538d11ac446b1a7302358d1d63446053963446,
                  0x63446ad11ac728288d634358d10534414e5c13970288b1cb814ee05396344605,
                  0x88829cb8272e0511ac72e053b814e58c8c0a72e29cb811ae046b1a3ac688c0b9,
                  0xa72c69cb8152e0538d11ae0539414e5c3568a72e05cb814d11acb814e6053975,
                  0x9cc0a72eb110539704e5c0a230288d634358d10539758d11ae0538d11ac446b1,
                  0xb1a72e054b814e34538d11ac446b1a72e046b1a20a72eb1a234688d65c359702])
                  (by decide +kernel)))
              (.block 512 (pack [
                0xa72e046b1a3ac688c0b963446ad11ac72eb1cb814ee05396323029cb8a72e046,
                0xe5c08d1a72e054b814e3435c0a72829cb86b2e1ac688b1a235c138d11ac446b1,
                0xc5397023469cb8152e0538d14e3446b111ac69cc08d634758d11814460539714,
                0x8d622358d39702358d1d6344605cb1a235688d639758e5c0a77029cb191814e5,
                0x814e5c539702358d39702a5c0a71a1ae0539414e5c35970d634458d11ae09c68,
                0x5347597029cc0a72eb1cbac688d1a23597029a2358d39702358d1d634460511])
                (by decide +kernel))))
          (.append (middle := 43008) (q := ⟨10619351837239954751, 7454017785235185706⟩)
            (.append (middle := 41984) (q := ⟨8924960664436038758, 5866939647420664449⟩)
              (.append (middle := 41472) (q := ⟨7772813926883347253, 12478546341823368981⟩)
                (.block 512 (pack [
                  0x39714e5c08d702358d1d63446053963446b2e053446b191ac68a71a29cb8172e,
                  0x63446ad11ac728288d634358d10534414e5c13970288b1cb814ee05396344605,
                  0x6460539714e5c08d1a72e054b814e34538d11ac446b1a7302358d1d634460539,
                  0xcb191814e5c53970235c08d634758d118172c688d5a2358e5d6397029dc0a72c,
                  0x1a23029cb1a235688d63941446b1a1ac68829a20a72e09cb814458e5c0a77029,
                  0x77029cb1a23029cb8a72e0468d39702a5c0a71a29c688d622358d39811ac68eb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa29cb8172e0534414d11ac646b1a29cb86b1a23029cb1a235688d639758e5c0a,
                  0xa72c69cb1a235688d63970288d63453970d634458d11ae046b814e5053970d5,
                  0xa0a72e1ab4539702e5c0a688d65c0a73029cbac4414e5c13970288d6397029dc,
                  0xcb8272e05116397029dc0a72c688c0a72e29cb811a34e5c0a97029c688d7029c,
                  0xd39702a5c0a71a1ae0539414e5c3568a72e05cb814d1d65c0a73029cbac68829,
                  0xc0a688d65c0a72c688c0a72e29cb811ae046b1a3ac688c0a23029cb8a72e0468])
                  (by decide +kernel)))
              (.append (middle := 42496) (q := ⟨7940383056580414646, 8824636078421456182⟩)
                (.block 512 (pack [
                  0x4b814e3435c0a72829cb86ad14e5c0b97029a20a688d632358d14e34539702e5,
                  0xa73029cbac4414e5c13970288d6397029dc0a72c6460539714e5c08d1a72e05,
                  0x71a235888d634e58d39702a5c0a71a1ae0539414e5c3568a72e05cb814d1d65c,
                  0x39758e5d634468d11acb86b2e0539814e5d634414e5c08d634e5c0a97029c68a,
                  0x714e5c08d1a72e054b814e3435c0a72829cb86ad14e5c0b97029a3acb814e605,
                  0x9702e5c0a68eb2e0539814e5d634414e5c13970288b1cb814ee0539634460539])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x397029dc0a72c6460539714e5c08d634e5c0a97029c686b814e5053970d63453,
                  0xd0d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4414e5c13970288d6,
                  0x4e5c0a230288d634358d10539758d11ae0538d11ac446b1a72c69cb8152e0538,
                  0x2a5c0a71a1ae0539414e5c358d14e5c0b97029a3acb814e60539758d1053970,
                  0x358d1d6344605cb1a235688d639758e5c0a77029cb191814e5c539702358d397,
                  0xb1cb814ee0539634460539714e5c08d1a72e054b814e34538d11ac446b1a7302])
                  (by decide +kernel))))
            (.append (middle := 44032) (q := ⟨7534824433600788320, 5915652794652457240⟩)
              (.append (middle := 43520) (q := ⟨8581055882519429768, 12138394877659514296⟩)
                (.block 512 (pack [
                  0xe046b814e5053970d634539702e5c0a68eb2e0539814e5d634414e5c13970288,
                  0x8272e05116397029dc0a72c69cb1a235688d63970288d63453970d634458d11a,
                  0xb8152e0538d11ae0539414e5c3568a72e05cb814d11acb814e605397588829cb,
                  0xcb814e60539758d10539704e5c0a22c72e053b814e58d11814e5c5397023469c,
                  0xa23029cb8a72e0468d39702a5c0a71a1ae0539414e5c358d14e5c0b97029a3a,
                  0x72e053446b2e0539814e5d639758d11a3446b2e053446b1a72e046b1a3ac688c])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x14ee0539634460539714e5c08d1a72e054b814e3446b814e5053970d5a29cb81,
                  0x46b1a3ac688c0b963446ad11ac728288d634358d10534414e5c13970288b1cb8,
                  0x1acb814e605397588829cb8272e0511ac72e053b814e58c8c0a72e29cb811ae0,
                  0xe0538d11ac446b1a72c69cb8152e0538d11ae0539414e5c3568a72e05cb814d1,
                  0x8172e05347597029cc0a72eb110539704e5c0a230288d634358d10539758d11a,
                  0xb814ee05396323029cb8a72e046b1a72e054b814e3435c0a72829cb86b1a29cb])
                  (by decide +kernel)))
              (.block 512 (pack [
                0xe1ac688b1a235c138d11ac446b1a72e046b1a3ac688c0b963446ad11ac72eb1c,
                0x9cc08d634758d11814460539714e5c08d1a72e054b814e3435c0a72829cb86b2,
                0x6882a5d634468d11acb814d11ac646b1a29dc358d1163446b814e3446b111ac6,
                0x4b814e34538d11ac446b1a7302358d1d6344605cb1a235688d63941446b1a1ac,
                0x414e5c13970288c0a2358d0d634414e5d63446b814e3446b111ac69cb1a72e05,
                0xb8271a235888d634e6046b1a3ac688c0b963446ad11ac728288d634358d10534])
                (by decide +kernel))))))
      (.append (middle := 51712) (q := ⟨10896737725129572200, 6904851695206140453⟩)
        (.append (middle := 48128) (q := ⟨12493410645310286846, 9446325588857114855⟩)
          (.append (middle := 46592) (q := ⟨12742015772203160258, 9908896171585825493⟩)
            (.append (middle := 45568) (q := ⟨7186764736784794412, 8206389983631159776⟩)
              (.append (middle := 45056) (q := ⟨12760687790271359654, 8540935046211644749⟩)
                (.block 512 (pack [
                  0x8d63941446b1a1ac6882a5d634468d11acb8a688d632358d14e5c358d1163446,
                  0x88d634e5c08d634758d11814460539714e5c08d702358d1d6344605cb1a23568,
                  0x288d634358d1054bac688d1a235970d65c0a73029cbac72eb1a234688d65c0a6,
                  0x14ee1ac688b1a235c0a71a235888d634e6046b1a3ac688c0b963446ad11ac728,
                  0xd118172c688d5a2358e5c0a2358d0d6344152eb1a234688d65c0a688d632358d,
                  0xd1a2359714d11ac646b1a29dc358d1163446b8271a235888d634e5c08d634758])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa71a2358e5c0a2358d0d634414d10539704e5c0a230288d634358d1054bac688,
                  0x2e29a2358c8d63453b86b1a22c688d70235c0a72829cb86b2e1ac688b1a235c0,
                  0xd634e6046b1a3ac688c0a72c688d5a2358e50511ac686b1a20a9758d11a3446b,
                  0xcc0a72eb1cbac688d1a2359714d11ac646b1a29dc358d1163446b8271a235888,
                  0x358d0d6344152eb1a234688d65c53446b191ac68a71a29cb8172e05347597029,
                  0xb86b1a22c688d704e3446b111ac69cb811ac68eb1a2302e58d11ab446b1ca0a2])
                  (by decide +kernel)))
              (.append (middle := 46080) (q := ⟨7865238291583912694, 8849466818143568081⟩)
                (.block 512 (pack [
                  0x8c0b963446ad11ac72e0511ac686b1a20a9758d11a3446b2e29a2358c8d63453,
                  0x88d65c53446b191ac68a72e1ac688b1a235c138d11ac446b1a72e046b1a3ac68,
                  0xb111ac69cc08d634758d118172c688d5a2358e50511ac686b1a20a72eb1a2346,
                  0x8d634358d1054bac688d1a2359714d11ac646b1a29cb86b1a22c688d704e3446,
                  0xac72e053b814e58c8c0a72e29cb811ae046b1a3ac688c0b963446ad11ac72828,
                  0x68a770d634458d11ae09c688d622358d39811ac68eb1a2302e58d11ab446b1cb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x58d118172c688d5a2358e50511ac686b1a20a9758d11a3446b2e053446b191ac,
                  0xd1d634460511814e5c5397023469cb8152e0538d14e3446b111ac69cc08d6347,
                  0xd634468d11acb8a688d632358d14ee1ac688b1a235c138d11ac446b1a7302358,
                  0xe09c688d622358d39811ac68eb1a2302e58d11ab446b1ca0a2358d0d634414e5,
                  0xac728288d634358d10539758d11a3446b2e29a2358c8d63453970d634458d11a,
                  0x1ac68a770d634458d11ae0538d11ac446b1a7302358d1d63446053963446ad11])
                  (by decide +kernel))))
            (.append (middle := 47616) (q := ⟨9673031650968138167, 8043431337185672267⟩)
              (.append (middle := 47104) (q := ⟨7596934967387510024, 8364560579125676804⟩)
                (.block 512 (pack [
                  0x14ee0539634e58d11ab446b1ca0a2358d0d6344152eb1a234688d65c53446b19,
                  0xe34539702e5c0a68829a2358c8d63453970d63446053963446ad11ac72eb1cb8,
                  0x44605cb1a235688d63941446b1a1ac6882a5d634468d11acb8a688d632358d14,
                  0x4688d65c53446b191ac68a770d634458d11ae09c688d622358d39702358d1d63,
                  0x9c688d63970288d634358d10534414e5c13970288c0a2358d0d6344152eb1a23,
                  0xb8a688d632358d14ee1ac688b1a235c08d7029ca0a72e1acb86b1a22c688d702])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x58d39811ac68eb1a23029cb1a235688d63941446b1a1ac6882a5d634468d11ac,
                  0xa72e1ab4539702e5c0a68829a2358c8d63453b86b1a22c688d7029c688d6223,
                  0xb191ac68a72e1ac688b1a235c138d11ac446b1a72c69cb8152e0538d0d7029ca,
                  0x29ca0a72e1ac68a72e05cb814d1d65c0a73029cbac72eb1a234688d65c53446,
                  0xd10539704e5c0a22c72e053b814e58c8c0a72e29cb811ac69cb8152e0538d0d7,
                  0xc0a71a235c0a72829cb86b2e1ac688b1a235c0a71a2358e5c0a2358d0d634414])
                  (by decide +kernel)))
              (.block 512 (pack [
                0xcc0a72eb1a20a72e09cb814458e5c0a77029cb1a23029cb8a72e0468d39702a5,
                0x358d0d6344152eb1a234688d65c53446b191ac68a71a29cb8172e05347597029,
                0xd7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4414e5c13970288c0a2,
                0xa72c688d5a2358e5d6397029dc0a72c688c0a72e29cb811a34e5c0a97029c688,
                0xa5c0a71a1ae0539414e5c3568a72e05cb814d1053446b191ac68a72e1ac688c0,
                0x29cc0a72eb110539704e5c0a2358e5c0a77029cb191814e5c539702358d39702])
                (by decide +kernel))))
          (.append (middle := 50176) (q := ⟨10463171075047646780, 9665604685676613840⟩)
            (.append (middle := 49152) (q := ⟨12076779695996641673, 6870048550488910385⟩)
              (.append (middle := 48640) (q := ⟨7091211636420173915, 6232286051600681544⟩)
                (.block 512 (pack [
                  0x29cb8a72e0468d39702a5c0a71a235c0a72829cb86ad14e5c0b97029a235970,
                  0xe5d634468d11acb86b2e0539814e5d6220a72e09cb814458e5c0a77029cb1a23,
                  0xc0a72c6460539714e5c08d634e5c0a97029c68a71a235888d634e5c08d634414,
                  0x1163446b8271a235888d634e5c08d634758d118172c688d5a2358e5d6397029d,
                  0xac68eb1a230288c0a72e29cb811a34e5c0a97029c686b814e5053970d65c358d,
                  0xbac688d1a23597029a2358c8d63453b86b1a22c688d7029c688d622358d39811])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x3970d63453970288d6397029dc0a72c69cb1a235688d63970288d634358d1054,
                  0xa72e1ac68a72e05cb814d1053446b191ac68a770d634458d11ae046b814e505,
                  0x71a235888d634e6046b1a3ac688c0a72c688d5a2358e5d6397029dc0a72c688c,
                  0x5c0a2358d0d6344152eb1a234688d65c0a688d632358d14ee1ac688b1a235c0a,
                  0x1a29dc358d1163446b8271a235888d634e5c08d634758d118172c688d5a2358e,
                  0xd634414d10539704e5c0a230288d634358d1054bac688d1a2359714d11ac646b])
                  (by decide +kernel)))
              (.append (middle := 49664) (q := ⟨8689023529624139549, 10966486707848392404⟩)
                (.block 512 (pack [
                  0x6b1a22c688d70235c0a72829cb86b2e1ac688b1a235c0a71a2358e5c0a2358d0,
                  0xa72c688d5a2358e50511ac686b1a20a9758d11a3446b2e29a2358c8d63453b8,
                  0x2359714d11ac646b1a29dc358d1163446b8271a235888d634e6046b1a3ac688c,
                  0x11ac446b1a72e046b1a20a72eb1a234688d65c3597029cc0a72eb1cbac688d1a,
                  0x9a2358c8d63453b86b1a22c688d704e3446b111ac69cb1a72e054b814e34538d,
                  0x72e046b1a3ac688c0b963446ad11ac72e0511ac686b1a20a9758d11a3446b2e2])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa20a72eb1a234688d65c53446b191ac68a72e1ac688b1a235c138d11ac446b1a,
                  0xa72c688c0a72e29cb811ae046b1a3ac688c0a72c688d5a2358e50511ac686b1,
                  0xb814e60539758e5d634468d11acb8a688d632358d14e34539702e5c0a688d65c,
                  0x8d704e3446b111ac69cb811ac68eb1a230288c0a72e29cb811ac69cb814d11ac,
                  0x814e58c8c0a72e29cb811ac69cb8152e0538d0d7029ca0a72e1acb86b1a22c68,
                  0x2a5c0a71a29c688d622358d39811ac68eb1a2302e58d11ab446b1cbac72e053b])
                  (by decide +kernel))))
            (.append (middle := 51200) (q := ⟨9838864463365286411, 5609413990238573129⟩)
              (.append (middle := 50688) (q := ⟨10460865271236102137, 10562075392673383743⟩)
                (.block 512 (pack [
                  0x58d1163446b8271a235888d634e6046b1a3ac688c0a23029cb8a72e0468d3970,
                  0x6397029dc0a72c6460539714e5c08d634e5c0a97029c686b814e5053970d65c3,
                  0xd634e5c0a97029c68a71a235888d634e5c08d634758d118172c688d5a2358e5d,
                  0x5688d63941446b1a1ac6882a5d634468d11acb86b2e0539814e5d634414e5c08,
                  0x358c8d63453b86b1a22c688d7029c688d622358d39811ac68eb1a23029cb1a23,
                  0x2358d1d6344605cb1a235688d63970288d634358d1054bac688d1a23597029a2])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x50511ac686b1a20a68829cb8272e05116397029dc0a72c6460539714e5c08d70,
                  0x811a34e5c0a97029c68a71a235888d634e6046b1a3ac688c0a72c688d5a2358e,
                  0x2358e50511ac686b1a20a68829cb8272e05116397029dc0a72c688c0a72e29cb,
                  0x4e5c0a2358e5c0a77029cb191814e5c53970235c08d634758d118172c688d5a,
                  0x702a5c0a71a235c0a72829cb86ad14e5c0b97029a23597029cc0a72eb1105397,
                  0xb2e0539814e5d6220a72e09cb814458e5c0a77029cb1a23029cb8a72e0468d39])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x5c08d634e5c0a97029c68a71a235888d634e5c08d634414e5d634468d11acb86,
                0x88d634e5c08d634758d118172c688d5a2358e5d6397029dc0a72c6460539714e,
                0x72e29cb811a34e5c0a97029c686b814e5053970d65c358d1163446b8271a2358,
                0x29cb8a72e0468d39702a5c0a71a29c688d622358d39811ac68eb1a230288c0a,
                0x138d11ac446b1a72e046b1a3ac688c0b963446ad11ac72eb1cb814ee05396323,
                0xc0a23029cb8a72e046b1a72e054b814e3435c0a72829cb86b2e1ac688b1a235c])
                (by decide +kernel)))))
        (.append (middle := 55296) (q := ⟨8731091967171548753, 10499290158547869757⟩)
          (.append (middle := 53760) (q := ⟨6754906546237745474, 11936825470557383941⟩)
            (.append (middle := 52736) (q := ⟨8842645042664017958, 5815277266417591678⟩)
              (.append (middle := 52224) (q := ⟨11575211279928690482, 9220289642326923112⟩)
                (.block 512 (pack [
                  0x2e5c0a68eb2e0539814e5d639758d11a3446b2e053446b1a72e046b1a3ac688,
                  0x88c0a72e29cb811ae046b1a3ac688c0a72c688d65c0a688d632358d14e345397,
                  0x1ac68a72e05cb814d1d65c0a73029cbac68829cb8272e05116397029dc0a72c6,
                  0xe0511ac72e053b814e58c8c0a72e29cb811ac69cb8152e0538d0d7029ca0a72e,
                  0x54b814e3435c0a72829cb86ad14e5c0b97029a3acb814e605397588829cb8272,
                  0xd65c0a73029cbac68829cb811ac69cb8152e0538d14e3446b111ac69cb1a72e0])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xc686b814e5053970d5a29cb8172e05347597029cc0a72eb1cbac688d1a235970,
                  0x5397588829cb8272e05116397029dc0a72c688c0a72e29cb811a34e5c0a97029,
                  0xa0a72e1acb86b1a22c688d70235c0a72829cb86ad14e5c0b97029a3acb814e60,
                  0x10539704e5c0a230288d634358d10534414e5c13970288d6397029c688d7029c,
                  0x8d634e5c0a97029c686b814e5053970d5a29cb8172e05347597029cc0a72eb1,
                  0xc0a688d65c0a73029cbac4414e5c13970288d6397029dc0a72c6460539714e5c])
                  (by decide +kernel)))
              (.append (middle := 53248) (q := ⟨8067592208264949317, 5996439784454530104⟩)
                (.block 512 (pack [
                  0xdc0a72c688c0a72e29cb811a34e5c0a97029c688d7029ca0a72e1ab4539702e5,
                  0x539414e5c3568a72e05cb814d1d65c0a73029cbac68829cb8272e05116397029,
                  0x2358e5c0a77029cb1a72c688d5a2358e5c0a2358d14e5c358d1163446b811ae0,
                  0x58e5c0a2358d0d6344152eb1a234688d65c3597029cc0a72eb110539704e5c0a,
                  0x9cb814458e5c0a77029cb191814e5c53970235c08d634758d118172c688d5a23,
                  0xb8272e05116397029dc0a72c69cb1a235688d63941446b1a1ac68829a20a72e0])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x3446ad11ac72e0511ac686b1a20a9758d11a3446b2e1acb814e605397588829c,
                  0x8829cb8272e0511ac72e053b814e58c8c0a72e29cb811ae046b1a3ac688c0b96,
                  0xc0a71a1ae0539414e5c35970d634458d11ae0538d11ac72e0511ac686b1a20a6,
                  0xcc0a72eb1a20a72e09cb814458e5c0a77029cb1a23029cb8a72e0468d39702a5,
                  0x9cb8a72e046b1a72e054b814e3435c0a72829cb86b1a29cb8172e05347597029,
                  0x71a235888d634e6046b1a3ac688c0b963446ad11ac72eb1cb814ee0539632302])
                  (by decide +kernel))))
            (.append (middle := 54784) (q := ⟨6365714137514773901, 7054556605390305998⟩)
              (.append (middle := 54272) (q := ⟨9379251691056823298, 12911133933584946728⟩)
                (.block 512 (pack [
                  0xa68829cb8272e05116397029dc0a72c688c0a72e29cb811a34e5c0a97029c68a,
                  0x9c68a71a235888d634e6046b1a3ac688c0a72c688d5a2358e50511ac686b1a20,
                  0xb1a2302e58d11ab446b1cbac72e053b814e58c8c0a72e29cb811a34e5c0a9702,
                  0x8d1a2359714d11ac646b1a29cb86b1a22c688d704e3446b111ac69cb811ac68e,
                  0x88d622358d39811ac68eb1a23029cb1a235688d63941446b1a1ac68829cbac68,
                  0x20a68829cb8272e0511ac72e0538d11ae0539414e5c35970d634458d11ae09c6])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x14e58c8c0a72e29cb811ae046b1a3ac688c0b963446ad11ac72e0511ac686b1a,
                  0x86b1a20a9758d11a3446b2e1acb814e605397588829cb8272e0511ac72e053b8,
                  0xb1a1ac68829a20a72e09cb814458e5c0a77029cb1a72c688d5a2358e50511ac6,
                  0x397029dc0a72c6460539714e5c08d702358d1d6344605cb1a235688d63941446,
                  0x70288d634358d1054bac688d1a235970d65c0a73029cbac4414e5c13970288d6,
                  0x8d11ae046b814e5053970d63453970288d6397029dc0a72c69cb1a235688d639])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x397029dc0a72c688c0a72e1ac68a72e05cb814d1053446b191ac68a770d63445,
                0xa34e5c0a97029c68a71a235888d634e6046b1a3ac688c0a72c688d5a2358e5d6,
                0x8e50511ac686b1a20a68829cb8272e05116397029dc0a72c688c0a72e29cb811,
                0x8d639758e5c0a77029cb191814e5c53970235c08d634758d118172c688d5a235,
                0x714e5c08d1a72e054b814e34538d11ac446b1a7302358d1d6344605cb1a23568,
                0x446ad11ac728288d634358d10534414e5c13970288b1cb814ee0539634460539])
                (by decide +kernel))))
          (.append (middle := 57344) (q := ⟨7511400156356535845, 12472867805905139006⟩)
            (.append (middle := 56320) (q := ⟨9881389593636399983, 10429553887533377845⟩)
              (.append (middle := 55808) (q := ⟨7211756822010959576, 10195546437566916906⟩)
                (.block 512 (pack [
                  0xa71a29cb8172e053446b2e0539634460539714e5c08d702358d1d63446053963,
                  0xd118172c688d5a2358e5c0a2358d0d6344152eb1a234688d65c53446b191ac68,
                  0x8d11acb8a688d632358d14e5c358d1163446b8271a235888d634e5c08d634758,
                  0x5c13970288b1cb814ee0539634e58d11ab446b1ca0a2358d0d634414e5d63446,
                  0x1a235688d63970288d634358d1054bac688d1a235970d65c0a73029cbac4414e,
                  0x4414e5c13970288d6397029dc0a72c6460539714e5c08d702358d1d6344605cb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x58d3963446ad11ac728288d634358d1054bac688d1a235970d65c0a73029cbac,
                  0xe5c358d14e5c0b97029a3acb814e60539758d10539704e5c0a22c72e053b814e,
                  0x4e5c0a2358e5c0a77029cb191814e5c539702358d39702a5c0a71a1ae0539414,
                  0x3963446b2e053446b191ac68a71a29cb8172e05347597029cc0a72eb11053970,
                  0x534414e5c13970288b1cb814ee0539634460539714e5c08d702358d1d6344605,
                  0x4e34538d11ac446b1a7302358d1d63446053963446ad11ac728288d634358d10])
                  (by decide +kernel)))
              (.append (middle := 56832) (q := ⟨10757746109046429395, 5840400072098893825⟩)
                (.block 512 (pack [
                  0x58d118172c688d5a2358e5d6397029dc0a72c6460539714e5c08d1a72e054b81,
                  0x1a1ac68829a20a72e09cb814458e5c0a77029cb191814e5c53970235c08d6347,
                  0x9702a5c0a71a29c688d622358d39811ac68eb1a23029cb1a235688d63941446b,
                  0xa29cb86b1a23029cb1a235688d639758e5c0a77029cb1a23029cb8a72e0468d3,
                  0x63453970d634458d11ae046b814e5053970d5a29cb8172e0534414d11ac646b1,
                  0xc0a73029cbac4414e5c13970288d6397029dc0a72c69cb1a235688d63970288d])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x8c0a72e29cb811a34e5c0a97029c688d7029ca0a72e1ab4539702e5c0a688d65,
                  0x3568a72e05cb814d1d65c0a73029cbac68829cb8272e05116397029dc0a72c68,
                  0xb811ae046b1a3ac688c0a23029cb8a72e0468d39702a5c0a71a1ae0539414e5c,
                  0x5c0b97029a20a688d632358d14e34539702e5c0a688d65c0a72c688c0a72e29c,
                  0x6397029dc0a72c6460539714e5c08d1a72e054b814e3435c0a72829cb86ad14e,
                  0x71a1ae0539414e5c3568a72e05cb814d1d65c0a73029cbac4414e5c13970288d])
                  (by decide +kernel))))
            (.append (middle := 58368) (q := ⟨7019624442046388720, 6229264683494541301⟩)
              (.append (middle := 57856) (q := ⟨11391958216274514956, 11550748008553857973⟩)
                (.block 512 (pack [
                  0x39814e5d634414e5c08d634e5c0a97029c68a71a235888d634e58d39702a5c0a,
                  0xa72829cb86ad14e5c0b97029a3acb814e60539758e5d634468d11acb86b2e05,
                  0x4414e5c13970288b1cb814ee0539634460539714e5c08d1a72e054b814e3435c,
                  0x8d634e5c0a97029c686b814e5053970d634539702e5c0a68eb2e0539814e5d63,
                  0x63970288d634358d10534414e5c13970288d6397029dc0a72c6460539714e5c0,
                  0x1ac446b1a72c69cb8152e0538d0d7029ca0a72e1acb86b1a22c688d7029c688d])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa3acb814e60539758d10539704e5c0a230288d634358d10539758d11ae0538d1,
                  0xac728288d634358d10539758d11a3446b2e29a2358c8d634538d14e5c0b97029,
                  0x688d65c3597029cc0a72eb110539704e5c0a22c72e053b814e58d3963446ad11,
                  0xe05cb814d1d65c0a73029cbac4414e5c13970288c0a2358d0d6344152eb1a234,
                  0x1a235688d63941446b1a1ac68829cbac688d1a2359714d11ac646b1a29c68a72,
                  0xbac688d1a235970d65c0a73029cbac68829cb8272e05116397029dc0a72c69cb])
                  (by decide +kernel)))
              (.block 102 (pack [
                0x29cb191814e5c5397023469cb8152e0538d14e3446b111ac69cb811ac68829c,
                0xa2358e5c0a77])
                (by decide +kernel)))))))

private def qEnd : GridPoint := ⟨12848362957817334311, 10133255385315485207⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks every switch in each 512-digit block.
private noncomputable opaque q : Certificate true 0 59472 (root 1).half qEnd :=
  .append (middle := 30208) (q := ⟨10296462677289365084, 10754302916587591871⟩)
    (.append (middle := 15360) (q := ⟨12401227328078816138, 11019435876911901876⟩)
      (.append (middle := 7680) (q := ⟨8307559066316522132, 12355939394433309739⟩)
        (.append (middle := 4096) (q := ⟨7187575270765514639, 8259429102738967457⟩)
          (.append (middle := 2048) (q := ⟨8280120525725848532, 12408185907354763006⟩)
            (.append (middle := 1024) (q := ⟨6308659506203055665, 11572005351050575829⟩)
              (.append (middle := 512) (q := ⟨10618059814791949784, 9433468155688970098⟩)
                (.block 512 (pack [
                  0x1181446b1a1ac6882a5d634468d11acb814d11ac646b1a29dc358d1163446b81,
                  0x46b2e29a2358c8d634538d14e5c0b97029a3acb814e605397588829cb8272e05,
                  0x446b1a7302358d1d63446053963446ad11ac728288d634358d10539758d11a34,
                  0xc686b1a20a9758d11a3446b2e053446b191ac68a770d634458d11ae0538d11ac,
                  0x811ae0539414e5c358d14e5c0a2358e5c0a77029cb1a72c688d5a2358e50511a,
                  0x29a3acb814e60539758e5d634468d11acb8a688d632358d14e5c358d1163446b])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x3446b8271a235888d634e58d39702a5c0a71a1ae0539414e5c358d14e5c0b970,
                  0x458d11ae046b814e5053970d5a29cb8172e0534414d11ac646b1a29dc358d116,
                  0x72e05cb814d1d65c0a73029cbac72eb1a234688d65c53446b191ac68a770d634,
                  0xe1ac688b1a235c138d11ac446b1a72c69cb8152e0538d0d7029ca0a72e1ac68a,
                  0x358e5d6397029dc0a72c688c0a72e1ac68a72e05cb814d1053446b191ac68a72,
                  0x72e05cb814d11acb814e58d11814e5c53970235c08d634758d118172c688d5a2])
                  (by decide +kernel)))
              (.append (middle := 1536) (q := ⟨11100499520067997211, 9347820980601066490⟩)
                (.block 512 (pack [
                  0x58d11ab446b1cb81446b1a1ac6882a5d634468d11acb814d11ac646b1a29c68a,
                  0x714d11ac646b1a29cb86b1a22c688d704e3446b111ac69cb811ac68eb1a2302e,
                  0xb1a7302358d1d6344605cb1a235688d63941446b1a1ac68829cbac688d1a2359,
                  0x6b1a29cb86b1a22c688d70235c0a72829cb86b2e1ac688b1a235c138d11ac446,
                  0x46b1a3ac688c0b963446ad11ac72eb1cb814ee0539634e58d11ab446b1cb8144,
                  0x2a5d634468d11acb814d11ac646b1a29dc358d1163446b8271a235888d634e60])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x14e34538d11ac446b1a7302358d1d6344605cb1a235688d63941446b1a1ac688,
                  0xe5c13970288c0a2358d0d634414e5d63446b814e3446b111ac69cb1a72e054b8,
                  0x71a235888d634e6046b1a3ac688c0b963446ad11ac728288d634358d10534414,
                  0xca0a2358d0d634414e5d634468d11acb8a688d632358d14e5c358d1163446b82,
                  0x1a29dc358d1163446b814e3446b111ac69cc08d634758d11814e58d11ab446b1,
                  0x72e29cb811ac69cb814d11acb814e60539758e5d634468d11acb814d11ac646b])
                  (by decide +kernel))))
            (.append (middle := 3072) (q := ⟨10767210371761702700, 12630778438239592482⟩)
              (.append (middle := 2560) (q := ⟨9846592408780640567, 12843268582549272013⟩)
                (.block 512 (pack [
                  0x58d10539702358d39702a5c0a71a29c688d622358d39811ac68eb1a230288c0a,
                  0xe58d3963446ad11ac728288d634358d10539758d11a3446b2e1acb814e605397,
                  0xd634538d14e5c0b97029a3acb814e60539758d10539704e5c0a22c72e053b814,
                  0x39814e5d6220a72e09cb814460511ac686b1a20a9758d11a3446b2e29a2358c8,
                  0x7029dc0a72c69cb1a235688d63941446b1a1ac6882a5d634468d11acb86b2e05,
                  0x4d11ac646b1a29c68a72e05cb814d1d65c0a73029cbac68829cb8272e0511639])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x29c688d7029cbac68829cb8272e051181446b1a1ac68829cbac688d1a235971,
                  0xa3446b2e053446b191ac68a770d634458d11ae09c688d622358d39634e5c0a97,
                  0x1ac446b1a72e046b1a3ac688c0b963446ad11ac72e0511ac686b1a20a9758d11,
                  0x5c0a73029cbac72eb1a234688d65c53446b191ac68a72e1ac688b1a235c138d1,
                  0x814d11ac646b1a29dc358d1163446b811ae0539414e5c3568a72e05cb814d1d6,
                  0x4d11acb814e605397588829cb8272e051181446b1a1ac6882a5d634468d11acb])
                  (by decide +kernel)))
              (.append (middle := 3584) (q := ⟨6525924622946755478, 7970575819284135032⟩)
                (.block 512 (pack [
                  0xa2359714d11ac646b1a29dc358d1163446b811ae0539414e5c3568a72e05cb81,
                  0x54b814e3435c0a72829cb86b1a29cb8172e05347597029cc0a72eb1cbac688d1,
                  0x539814e5d6220a72e09cb81446b1cb814ee05396323029cb8a72e046b1a72e0,
                  0xc688d622358d39634e5c0a97029c686b814e5053970d5a29cb8172e053446b2e,
                  0x814d1d65c0a73029cbac68829cb8272e051181446b1a1ac68829cbac688d7029,
                  0x688d63941446b1a1ac68829cbac688d1a2359714d11ac646b1a29c68a72e05cb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x11a3446b2e1acb814e605397588829cb8272e05116397029dc0a72c69cb1a235,
                  0x539702e5c0a68eb2e0539814e5d6220a72e09cb814460511ac686b1a20a9758d,
                  0x4e58d11ab446b1ca0a2358d0d634414e5d634468d11acb8a688d632358d14e34,
                  0x14e5d634468d11acb86b2e0539814e5d634414e5c13970288b1cb814ee053963,
                  0x8eb1a230288c0a72e29cb811a34e5c0a97029c68a71a235888d634e5c08d6344,
                  0x68a72e05cb814d11acb814e60539758e5d634468d11acb814d11ac69cb811ac6])
                  (by decide +kernel)))))
          (.append (middle := 6144) (q := ⟨8681777679146974859, 6533638926282690094⟩)
            (.append (middle := 5120) (q := ⟨11407883197700717822, 6800740685366722376⟩)
              (.append (middle := 4608) (q := ⟨11068133330683493750, 6571521286351231918⟩)
                (.block 512 (pack [
                  0x82a5d634468d11acb814d11ac646b1a29dc358d1163446b811ae0539414e5c35,
                  0x634538d14e5c0b97029a3acb814e605397588829cb8272e051181446b1a1ac68,
                  0xa0a72e1ab4539702e5c0a68eb2e0539814e5d639758d11a3446b2e29a2358c8d,
                  0x58d0d6344152eb1a234688d65c0a688d632358d14ee1ac688b1a235c08d7029c,
                  0x88d632358d14e34539702e5c0a688d65c0a73029cbac4414e5c13970288c0a23,
                  0xc0a22c72e053b814e58c8c0a72e29cb811ae046b1a3ac688c0a72c688d65c0a6])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x5c0a71a1ae0539414e5c358d14e5c0b97029a3acb814e60539758d10539704e5,
                  0x9cc0a72eb110539704e5c0a2358e5c0a77029cb191814e5c539702358d39702a,
                  0xb814ee0539634e58d11ab446b1ca0a2358d0d6344152eb1a234688d65c359702,
                  0xa688d632358d14e34539702e5c0a68eb2e0539814e5d634414e5c13970288b1c,
                  0x88b1cb814ee0539634e58d11ab446b1ca0a2358d0d634414e5d634468d11acb8,
                  0xd63970288d634358d1054bac688d1a235970d65c0a73029cbac4414e5c139702])
                  (by decide +kernel)))
              (.append (middle := 5632) (q := ⟨10296412479331299614, 9913294277796700646⟩)
                (.block 512 (pack [
                  0x8d63453970d634458d11ae09c688d622358d39702358d1d6344605cb1a235688,
                  0x1a3ac688c0b963446ad11ac728288d634358d10539758d11a3446b2e29a2358c,
                  0xc0a688d632358d14e34539702e5c0a688d65c0a72c688c0a72e29cb811ae046b,
                  0xa688d65c0a73029cbac4414e5c13970288c0a2358d0d6344152eb1a234688d65,
                  0xd11acb8a688d632358d14ee1ac688b1a235c08d7029ca0a72e1ab4539702e5c0,
                  0x1a3446b2e29a2358c8d634538d14e5c0b97029a3acb814e60539758e5d634468])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xcb8172e053446b2e0539814e5d6220a72e09cb814460511ac686b1a20a9758d1,
                  0x758d11a3446b2e053446b191ac68a770d634458d11ae046b814e5053970d5a29,
                  0xd634e6046b1a3ac688c0a23029cb8a72e046b1a72e053446b2e0539814e5d639,
                  0xd634414e5d634468d11acb8a688d632358d14e5c358d1163446b8271a235888,
                  0xd1163446b814e3446b111ac69cc08d634758d11814e58d11ab446b1ca0a2358d,
                  0x8d11ab446b1cb81446b1a1ac6882a5d634468d11acb814d11ac646b1a29dc358])
                  (by decide +kernel))))
            (.append (middle := 7168) (q := ⟨10682272905007396682, 7424795297655280533⟩)
              (.append (middle := 6656) (q := ⟨12222585872047729898, 9221868496346550061⟩)
                (.block 512 (pack [
                  0x1053446b191ac68a770d634458d11ae09c688d622358d39811ac68eb1a2302e5,
                  0x53970235c08d634758d11814e58d11acb814d11ac646b1a29c68a72e05cb814d,
                  0xd632358d14ee1ac688b1a235c138d11ac446b1a7302358d1d634460511814e5c,
                  0x11ac68eb1a2302e58d11ab446b1ca0a2358d0d634414e5d634468d11acb8a688,
                  0xe5c358d1163446b811ae0539414e5c35970d634458d11ae09c688d622358d398,
                  0xd6344605cb1a235688d639758e5c0a77029cb1a72c688d5a2358e5c0a2358d14])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa234688d65c0a688d632358d14ee1ac688b1a235c138d11ac446b1a7302358d1,
                  0x1a235888d634e5c08d634758d118172c688d5a2358e5c0a2358d0d6344152eb1,
                  0xc0a2358d0d634414e5d634468d11acb8a688d632358d14e5c358d1163446b827,
                  0xc688d704e3446b111ac69cb1a72e054b814e3446b814e5d634414e5c13970288,
                  0x88d634358d10534414e5c13970288d6397029c688d7029ca0a72e1acb86b1a22,
                  0xd6397029dc0a72c6460539714e5c08d702358d1d6344605cb1a235688d639702])
                  (by decide +kernel)))
              (.block 512 (pack [
                0xc728288d634358d1054bac688d1a235970d65c0a73029cbac4414e5c13970288,
                0x46b1ca0a2358d0d634414d10539704e5c0a22c72e053b814e58d3963446ad11a,
                0x9cb81446b1cb814ee05396323029cb8a72e046b811ac68eb1a2302e58d11ab4,
                0x11ab446b1cb81446b1a1ac6882a5d634468d11acb86b2e0539814e5d6220a72e,
                0x53b86b1a22c688d70235c0a72829cb86b1a29cb81446b1cb814ee0539634e58d,
                0x446053963446ad11ac728288d634358d10539758d11a3446b2e29a2358c8d634])
                (by decide +kernel)))))
        (.append (middle := 11776) (q := ⟨8492661241058537933, 8082016353396270296⟩)
          (.append (middle := 9728) (q := ⟨12211400751925789925, 11418929159555908280⟩)
            (.append (middle := 8704) (q := ⟨6309369644267644952, 7416401746679789313⟩)
              (.append (middle := 8192) (q := ⟨5984136880419235358, 10312625476061548578⟩)
                (.block 512 (pack [
                  0x3446b2e053446b191ac68a770d634458d11ae0538d11ac446b1a7302358d1d63,
                  0x702e5c0a68eb2e0539814e5d6220a72e09cb814460511ac686b1a20a9758d11a,
                  0x8d11ab446b1ca0a2358d0d634414e5d634468d11acb8a688d632358d14e34539,
                  0x34539702e5c0a68eb2e0539814e5d634414e5c13970288b1cb814ee0539634e5,
                  0x7588829cb8272e051181446b1a1ac6882a5d634468d11acb8a688d632358d14e,
                  0x97023469cb8152e0538d11ae0539414e5c3568a72e05cb814d11acb814e60539])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xb97029a3acb814e60539758d10539704e5c0a22c72e053b814e58d11814e5c53,
                  0xe58d11ab446b1cb81446b1a29cb86b1a22c688d70235c0a72829cb86ad14e5c0,
                  0x2a5d634468d11acb86b2e0539814e5d6220a72e09cb81446b1cb814ee0539634,
                  0x396323029cb8a72e046b811ac68eb1a2302e58d11ab446b1cb81446b1a1ac688,
                  0x814e58d3963446ad11ac728288d634358d10534414e5c13970288b1cb814ee05,
                  0x8d0d6344152eb1a234688d65c3597029cc0a72eb110539704e5c0a22c72e053b])
                  (by decide +kernel)))
              (.append (middle := 9216) (q := ⟨10835781624259353965, 11445760800836869152⟩)
                (.block 512 (pack [
                  0x5c0a77029cb191814e5c53970235c08d634758d118172c688d5a2358e5c0a235,
                  0x86b2e1ac688b1a235c0a71a2358e5c0a2358d0d634414d10539704e5c0a2358e,
                  0x8d0d634414e5d63446b814e3446b111ac69cb1a72e054b814e3435c0a72829cb,
                  0x14e5053970d634539702e5c0a68eb2e0539814e5d634414e5c13970288c0a235,
                  0x414e5c13970288d6397029dc0a72c6460539714e5c08d634e5c0a97029c686b8,
                  0x23469cb8152e0538d0d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x288d6397029dc0a72c69cb1a235688d639758e5c0a77029cb191814e5c53970,
                  0x702a5c0a71a1ae0539414e5c35970d634458d11ae046b814e5053970d6345397,
                  0xb2e0539814e5d634414e5c13970288b1cb814ee05396323029cb8a72e0468d39,
                  0x60511814e5c5397023469cb8152e0538d0d7029ca0a72e1ab4539702e5c0a68e,
                  0x191ac68a71a29cb8172e053446b2e0539634460539714e5c08d702358d1d6344,
                  0x29cb8a72e0468d39702a5c0a71a1ae0539414e5c3568a72e05cb814d1053446b])
                  (by decide +kernel))))
            (.append (middle := 10752) (q := ⟨9138515161132267835, 12848362986549121492⟩)
              (.append (middle := 10240) (q := ⟨8104495011570896222, 10026793560712856396⟩)
                (.block 512 (pack [
                  0xa29cb8172e053446b2e0539814e5d6220a72e09cb81446b1cb814ee053963230,
                  0x88b1cb814ee0539634460539714e5c08d1a72e054b814e3446b814e5053970d5,
                  0x888d634e5c08d634414e5d634468d11acb86b2e0539814e5d634414e5c139702,
                  0x14d11ac69cb811ac68eb1a230288c0a72e29cb811a34e5c0a97029c68a71a235,
                  0xd11ae0539414e5c3568a72e05cb814d11acb814e60539758e5d634468d11acb8,
                  0x4414d10539704e5c0a22c72e053b814e58d11814e5c5397023469cb8152e0538])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xe05396323029cb8a72e046b811ac68eb1a2302e58d11ab446b1ca0a2358d0d63,
                  0x1a1ac6882a5d634468d11acb86b2e0539814e5d6220a72e09cb81446b1cb814e,
                  0x235c0a72829cb86b1a29cb81446b1cb814ee0539634e58d11ab446b1cb81446b,
                  0xc728288d634358d10539758d11a3446b2e29a2358c8d63453b86b1a22c688d70,
                  0xac68a770d634458d11ae0538d11ac446b1a7302358d1d63446053963446ad11a,
                  0x3ac688c0b963446ad11ac72e0511ac686b1a20a9758d11a3446b2e053446b191])
                  (by decide +kernel)))
              (.append (middle := 11264) (q := ⟨9800165808951026996, 5616379314217239805⟩)
                (.block 512 (pack [
                  0x6b2e0539814e5d634414e5c08d634e5c0a97029c68a71a235888d634e6046b1a,
                  0x9cc08d634758d11814e58d11ab446b1ca0a2358d0d634414e5d634468d11acb8,
                  0x970d5a29cb8172e0534414d11ac646b1a29dc358d1163446b814e3446b111ac6,
                  0x8d63453970d634458d11ae09c688d622358d39634e5c0a97029c686b814e5053,
                  0xd1d63446053963446ad11ac728288d634358d10539758d11a3446b2e29a2358c,
                  0xc53446b191ac68a71a29cb8172e053446b2e0539634460539714e5c08d702358])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x34e5c08d634758d118172c688d5a2358e5c0a2358d0d6344152eb1a234688d65,
                  0xe5c08d634e5c0a97029c686b814e5053970d65c358d1163446b8271a235888d6,
                  0xb111ac69cc08d634758d118172c688d5a2358e5d6397029dc0a72c6460539714,
                  0x39704e5c0a22c72e053b814e58d11814e5c5397023469cb8152e0538d14e3446,
                  0x1a72e054b814e3435c0a72829cb86ad14e5c0b97029a3acb814e60539758d105,
                  0xb814d11acb814e58d11814e5c53970235c08d634758d11814460539714e5c08d])
                  (by decide +kernel)))))
          (.append (middle := 13824) (q := ⟨10582248848572650692, 9025653456404332737⟩)
            (.append (middle := 12800) (q := ⟨10229008057621942004, 12739197604245587503⟩)
              (.append (middle := 12288) (q := ⟨6348449997703962893, 11621316917290437866⟩)
                (.block 512 (pack [
                  0xa97029c686b814e5053970d5a29cb8172e0534414d11ac646b1a29c68a72e05c,
                  0x814e605397588829cb8272e0511ac72e053b814e58c8c0a72e29cb811a34e5c0,
                  0x4e3446b111ac69cb1a72e054b814e3435c0a72829cb86ad14e5c0b97029a3acb,
                  0xa72eb1cbac688d1a235970d65c0a73029cbac68829cb811ac69cb8152e0538d1,
                  0x2e29cb811a34e5c0a97029c686b814e5053970d5a29cb8172e05347597029cc0,
                  0x72e05cb814d1d65c0a73029cbac68829cb8272e05116397029dc0a72c688c0a7])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xc72e053b814e58c8c0a72e29cb811ac69cb8152e0538d0d7029ca0a72e1ac68a,
                  0xe3435c0a72829cb86b1a29cb8172e05347597029cc0a72eb110539704e5c0a22,
                  0xb1a20a68829cb8272e05116397029dc0a72c6460539714e5c08d1a72e054b814,
                  0x39814e5d6220a72e09cb814458e5c0a77029cb1a72c688d5a2358e50511ac686,
                  0xa72e29cb811a34e5c0a97029c688d7029ca0a72e1ab4539702e5c0a68eb2e05,
                  0x52eb1a234688d65c3597029cc0a72eb110539704e5c0a22c72e053b814e58c8c])
                  (by decide +kernel)))
              (.append (middle := 13312) (q := ⟨6209915074344524456, 7976982755790466029⟩)
                (.block 512 (pack [
                  0x5c3568a72e05cb814d1d65c0a73029cbac4414e5c13970288c0a2358d0d63441,
                  0x9cb814458e5c0a77029cb191814e5c539702358d39702a5c0a71a1ae0539414e,
                  0xc0a97029c686b814e5053970d634539702e5c0a68eb2e0539814e5d6220a72e0,
                  0x5c0a73029cbac4414e5c13970288d6397029dc0a72c6460539714e5c08d634e5,
                  0x191814e5c5397023469cb8152e0538d0d7029ca0a72e1ab4539702e5c0a688d6,
                  0x970d5a29cb8172e05347597029cc0a72eb110539704e5c0a2358e5c0a77029cb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x14e5c35970d634458d11ae09c688d622358d39634e5c0a97029c686b814e5053,
                  0xe5c13970288b1cb814ee05396323029cb8a72e0468d39702a5c0a71a1ae05394,
                  0x69cb8152e0538d0d7029ca0a72e1ab4539702e5c0a68eb2e0539814e5d634414,
                  0xe053446b2e0539634460539714e5c08d702358d1d634460511814e5c53970234,
                  0xa5c0a71a1ae0539414e5c3568a72e05cb814d1053446b191ac68a71a29cb8172,
                  0x539814e5d6220a72e09cb81446b1cb814ee05396323029cb8a72e0468d39702])
                  (by decide +kernel))))
            (.append (middle := 14848) (q := ⟨6367122015772162289, 7053680407512735254⟩)
              (.append (middle := 14336) (q := ⟨7676932387476195995, 10116702502078521502⟩)
                (.block 512 (pack [
                  0x60539714e5c08d1a72e054b814e3446b814e5053970d5a29cb8172e053446b2e,
                  0x3568a72e05cb814d1d65c0a73029cbac4414e5c13970288b1cb814ee05396344,
                  0x9cb81446b1cb814e3446b814e5053970d65c358d1163446b811ae0539414e5c,
                  0x5c0b97029a3acb814e605397588829cb8272e051181446b1a1ac68829a20a72e,
                  0x1cb814ee05396323029cb8a72e046b1a72e054b814e3435c0a72829cb86ad14e,
                  0x4414d11ac646b1a29c68a72e05cb814d1d65c0a73029cbac4414e5c13970288b])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xdc0a72c69cb1a235688d639758e5c0a77029cb1a23029cb86b1a29cb8172e053,
                  0xa72829cb86ad14e5c0b97029a3acb814e605397588829cb8272e05116397029,
                  0x20a72e09cb814458e5c0a77029cb1a23029cb8a72e0468d39702a5c0a71a235c,
                  0xc6460539714e5c08d702358d1d6344605cb1a235688d63941446b1a1ac68829a,
                  0xd1054bac688d1a235970d65c0a73029cbac4414e5c13970288d6397029dc0a72,
                  0x8d11ae09c688d622358d39702358d1d6344605cb1a235688d63970288d634358])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x397029dc0a72c688c0a72e1ac68a72e05cb814d1053446b191ac68a770d63445,
                0xee1ac688b1a235c0a71a235888d634e6046b1a3ac688c0a72c688d5a2358e5d6,
                0xbac4414e5c13970288c0a2358d0d6344152eb1a234688d65c0a688d632358d14,
                0xc68829cbac688d1a2359714d11ac646b1a29c68a72e05cb814d1d65c0a73029c,
                0x2c688d7029c688d622358d39811ac68eb1a23029cb1a235688d63941446b1a1a,
                0x288d634358d10534414e5c13970288d6397029c688d7029ca0a72e1acb86b1a2])
                (by decide +kernel))))))
      (.append (middle := 23040) (q := ⟨7219168726255573157, 10155839547408373331⟩)
        (.append (middle := 19456) (q := ⟨8109472858322791553, 6005009706898868546⟩)
          (.append (middle := 17408) (q := ⟨12402506952655030919, 11019727942871092124⟩)
            (.append (middle := 16384) (q := ⟨12195857469521645585, 9266741924839803378⟩)
              (.append (middle := 15872) (q := ⟨7879996442221821905, 9601286987420288351⟩)
                (.block 512 (pack [
                  0xa72e1ac688b1a235c138d11ac446b1a72e046b1a3ac688c0b963446ad11ac728,
                  0x88c0a72c688d5a2358e50511ac686b1a20a72eb1a234688d65c53446b191ac68,
                  0x8d11acb8a688d632358d14ee1ac688b1a235c0a71a235888d634e6046b1a3ac6,
                  0x11ac68eb1a230288c0a72e29cb811ac69cb814d11acb814e60539758e5d63446,
                  0x9cbac688d1a2359714d11ac646b1a29cb86b1a22c688d704e3446b111ac69cb8,
                  0x97588829cb8272e05116397029dc0a72c69cb1a235688d63941446b1a1ac6882])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xc688c0b963446ad11ac72e0511ac686b1a20a9758d11a3446b2e1acb814e6053,
                  0x5cb814d1053446b191ac68a72e1ac688b1a235c138d11ac446b1a72e046b1a3a,
                  0xc08d634758d118172c688d5a2358e5d6397029dc0a72c688c0a72e1ac68a72e0,
                  0x82a5d634468d11acb814d11ac646b1a29dc358d1163446b814e3446b111ac69c,
                  0x88d704e3446b111ac69cb811ac68eb1a2302e58d11ab446b1cb81446b1a1ac68,
                  0xd634460511814e5c5397023469cb8152e0538d0d7029ca0a72e1acb86b1a22c6])
                  (by decide +kernel)))
              (.append (middle := 16896) (q := ⟨6352604912603347811, 11625214483274148853⟩)
                (.block 512 (pack [
                  0xe05cb814d1053446b191ac68a770d634458d11ae0538d11ac446b1a7302358d1,
                  0x358d1d634460511814e5c5397023469cb8152e0538d11ae0539414e5c3568a72,
                  0xb1a72e054b814e3435c0a72829cb86b2e1ac688b1a235c138d11ac446b1a7302,
                  0x3446b2e0539814e5d6220a72e09cb81446b1cb814ee05396323029cb8a72e046,
                  0xa72c6460539714e5c08d1a72e054b814e3446b814e5053970d5a29cb8172e05,
                  0x72e05cb814d1053446b191ac68a72e1ac688c0a72c688d5a2358e5d6397029dc])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xe1ac688b1a235c138d11ac446b1a72c69cb8152e0538d0d7029ca0a72e1ac68a,
                  0x3568a72e05cb814d1d65c0a73029cbac72eb1a234688d65c53446b191ac68a72,
                  0x970d5a29cb8172e0534414d11ac646b1a29dc358d1163446b811ae0539414e5c,
                  0x8d63453970d634458d11ae09c688d622358d39634e5c0a97029c686b814e5053,
                  0xe5053970d634539702e5c0a68eb2e0539814e5d639758d11a3446b2e29a2358c,
                  0x16397029dc0a72c69cb1a235688d63970288d63453970d634458d11ae046b814])
                  (by decide +kernel))))
            (.append (middle := 18432) (q := ⟨10255989905488911236, 9940620100951743805⟩)
              (.append (middle := 17920) (q := ⟨11422084259698791725, 11666118211448830920⟩)
                (.block 512 (pack [
                  0x14e5c35970d634458d11ae0538d11ac72e0511ac686b1a20a68829cb8272e051,
                  0xac446b1a7302358d1d634460511814e5c5397023469cb8152e0538d11ae05394,
                  0x539414e5c3568a72e05cb814d1053446b191ac68a770d634458d11ae0538d11,
                  0x6b814e5053970d65c358d1163446b8271a235888d634e58d39702a5c0a71a1ae,
                  0x7029c688d622358d39811ac68eb1a230288c0a72e29cb811a34e5c0a97029c68,
                  0x29c688d7029ca0a72e1ab4539702e5c0a68829a2358c8d63453b86b1a22c688d])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xcb8272e051181446b1a1ac68829cbac688d7029c688d622358d39634e5c0a970,
                  0xd39702a5c0a71a1ae0539414e5c358d14e5c0b97029a3acb814e605397588829,
                  0x23597029cc0a72eb110539704e5c0a2358e5c0a77029cb191814e5c539702358,
                  0x6b2e29a2358c8d63453b86b1a22c688d70235c0a72829cb86ad14e5c0b97029a,
                  0x7029c686b814e5053970d634539702e5c0a68eb2e0539814e5d639758d11a344,
                  0x1a3446b2e29a2358c8d63453970d634458d11ae09c688d622358d39634e5c0a9])
                  (by decide +kernel)))
              (.append (middle := 18944) (q := ⟨10890202012716996797, 11431818695523179733⟩)
                (.block 512 (pack [
                  0xc688b1a235c08d7029ca0a72e1ab4539702e5c0a68eb2e0539814e5d639758d1,
                  0x2c688d5a2358e5c0a2358d0d6344152eb1a234688d65c0a688d632358d14ee1a,
                  0xb8a688d632358d14e5c358d1163446b8271a235888d634e5c08d634758d11817,
                  0xa97029c688d7029cbac68829cb8272e051181446b1a1ac6882a5d634468d11ac,
                  0x702e5c0a68829a2358c8d63453b86b1a22c688d7029c688d622358d39634e5c0,
                  0x1ac68eb1a230288c0a72e29cb811a34e5c0a97029c688d7029ca0a72e1ab4539])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x58d39702a5c0a71a1ae0539414e5c35970d634458d11ae09c688d622358d3981,
                  0x70d5a29cb8172e0534414d11ac646b1a29dc358d1163446b8271a235888d634e,
                  0x1ac69cc08d634758d11814460539714e5c08d1a72e054b814e3446b814e50539,
                  0xa72e09cb81446b1cb814e3446b814e5053970d65c358d1163446b814e3446b11,
                  0x70d63453970288d6397029dc0a72c69cb1a235688d63941446b1a1ac68829a20,
                  0x8d10539758d11a3446b2e29a2358c8d63453970d634458d11ae046b814e50539])
                  (by decide +kernel)))))
          (.append (middle := 21504) (q := ⟨11973208011260411543, 9339337479581277061⟩)
            (.append (middle := 20480) (q := ⟨8708190040502318597, 10382329644276913794⟩)
              (.append (middle := 19968) (q := ⟨12175702579494411959, 6966558615539191656⟩)
                (.block 512 (pack [
                  0x58d11ae0538d11ac446b1a7302358d1d63446053963446ad11ac728288d63435,
                  0x88d5a2358e50511ac686b1a20a9758d11a3446b2e053446b191ac68a770d6344,
                  0x8d11ac446b1a72c69cb8152e0538d14e3446b111ac69cc08d634758d118172c6,
                  0x6b1ca0a2358d0d634414d10539704e5c0a230288d634358d10539758d11ae053,
                  0xc8d63453970d634458d11ae09c688d622358d39811ac68eb1a2302e58d11ab44,
                  0xd634758d118172c688d5a2358e50511ac686b1a20a9758d11a3446b2e29a2358])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xeb1cbac688d1a23597029a2358d39702358d1d634460511814e5c53970235c08,
                  0x1a2302e58d11ab446b1ca0a2358d0d6344152eb1a234688d65c3597029cc0a72,
                  0xd1a23597029a2358c8d63453b86b1a22c688d7029c688d622358d39811ac68eb,
                  0x8d622358d39702358d1d6344605cb1a235688d63970288d634358d1054bac688,
                  0x63446053970d634539702e5c0a68829a2358c8d63453970d634458d11ae09c68,
                  0x72c688c0a72e29cb811ae046b1a3ac688c0b963446ad11ac72eb1cb814ee0539])
                  (by decide +kernel)))
              (.append (middle := 20992) (q := ⟨8708190040502318597, 12066631960640128594⟩)
                (.block 512 (pack [
                  0x58d0d6344152eb1a234688d65c0a688d632358d14e34539702e5c0a688d65c0a,
                  0x7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4414e5c13970288c0a23,
                  0x3acb814e60539758e5d634468d11acb8a688d632358d14ee1ac688b1a235c08d,
                  0x14460511ac686b1a20a9758d11a3446b2e29a2358c8d634538d14e5c0b97029a,
                  0xd11ae046b814e5053970d5a29cb8172e053446b2e0539814e5d6220a72e09cb8,
                  0x72e053446b2e0539814e5d639758d11a3446b2e053446b191ac68a770d634458])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x5c358d1163446b8271a235888d634e6046b1a3ac688c0a23029cb8a72e046b1a,
                  0x814e58d11ab446b1ca0a2358d0d634414e5d634468d11acb8a688d632358d14e,
                  0x534414d11ac646b1a29dc358d1163446b814e3446b111ac69cc08d634758d11,
                  0x58d11ae09c688d622358d39634e5c0a97029c686b814e5053970d5a29cb8172e,
                  0x702e5c0a68eb2e0539814e5d639758d11a3446b2e29a2358c8d63453970d6344,
                  0xd634458d11ae09c688d622358d39634e5c0a97029c686b814e5053970d634539])
                  (by decide +kernel))))
            (.append (middle := 22528) (q := ⟨9379176697355177456, 7918239356318383556⟩)
              (.append (middle := 22016) (q := ⟨10252657922442036731, 10729998461538688955⟩)
                (.block 512 (pack [
                  0x469cb8152e0538d11ae0539414e5c3568a72e05cb814d1053446b191ac68a770,
                  0x9a3acb814e60539758d10539704e5c0a22c72e053b814e58d11814e5c5397023,
                  0x688c0a23029cb8a72e0468d39702a5c0a71a1ae0539414e5c358d14e5c0b9702,
                  0xcb8172e053446b2e0539814e5d639758d11a3446b2e053446b1a72e046b1a3ac,
                  0x758d11a3446b2e053446b191ac68a770d634458d11ae046b814e5053970d5a29,
                  0x4e34539702e5c0a68eb2e0539814e5d6220a72e09cb814460511ac686b1a20a9])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xcb86ad14e5c0b97029a3acb814e60539758e5d634468d11acb8a688d632358d1,
                  0x358d1054bac688d1a23597029a2358c8d63453b86b1a22c688d70235c0a72829,
                  0x8c8d634538d14e5c0b97029a23597029cc0a72eb110539704e5c0a230288d634,
                  0xeb1cb814ee05396323029cb8a72e046b811ac68eb1a23029cb1a23597029a235,
                  0x53970d634539702e5c0a68829a2358c8d63453970d63446053963446ad11ac72,
                  0xc13970288d6397029dc0a72c6460539714e5c08d634e5c0a97029c686b814e50])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x5c0a97029c688d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4414e5,
                0x3597029cc0a72eb110539704e5c0a22c72e053b814e58c8c0a72e29cb811a34e,
                0x8d11814460539714e5c08d634e5c0a688d65c0a73029cbac72eb1a234688d65c,
                0x39814e5d6220a72e09cb814458e5c0a77029cb191814e5c53970235c08d63475,
                0xa72e29cb811a34e5c0a97029c686b814e5053970d634539702e5c0a68eb2e05,
                0x4414e5c13970288c0a2358d0d634414d10539704e5c0a22c72e053b814e58c8c])
                (by decide +kernel)))))
        (.append (middle := 26624) (q := ⟨5580224121144629858, 9424166304036781438⟩)
          (.append (middle := 25088) (q := ⟨8495902770510514115, 6569372587502913223⟩)
            (.append (middle := 24064) (q := ⟨6709543925729737049, 8103897859347102215⟩)
              (.append (middle := 23552) (q := ⟨10877534020636022594, 12404198391326753810⟩)
                (.block 512 (pack [
                  0x397023469cb8152e0538d14e3446b111ac69cb1a72e054b814e3446b814e5d63,
                  0x8172e053446b2e0539814e5d6220a72e09cb814458e5c0a77029cb191814e5c5,
                  0xb814ee0539634460539714e5c08d1a72e054b814e3446b814e5053970d5a29cb,
                  0x6b814e5053970d634539702e5c0a68eb2e0539814e5d634414e5c13970288b1c,
                  0xa68829cb8272e05116397029dc0a72c6460539714e5c08d634e5c0a97029c68,
                  0x52e0538d11ae0539414e5c35970d634458d11ae0538d11ac72e0511ac686b1a2])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x34458d11ae0538d11ac446b1a7302358d1d634460511814e5c5397023469cb81,
                  0xd39702a5c0a71a1ae0539414e5c3568a72e05cb814d1053446b191ac68a770d6,
                  0x1a34e5c0a97029c686b814e5053970d65c358d1163446b8271a235888d634e58,
                  0x3453b86b1a22c688d7029c688d622358d39811ac68eb1a230288c0a72e29cb81,
                  0x358d39634e5c0a97029c688d7029ca0a72e1ab4539702e5c0a68829a2358c8d6,
                  0xb814e605397588829cb8272e051181446b1a1ac68829cbac688d7029c688d622])
                  (by decide +kernel)))
              (.append (middle := 24576) (q := ⟨7640524076980228742, 10136161058931282424⟩)
                (.block 512 (pack [
                  0x91814e5c539702358d39702a5c0a71a1ae0539414e5c358d14e5c0b97029a3ac,
                  0x86ad14e5c0b97029a23597029cc0a72eb110539704e5c0a2358e5c0a77029cb1,
                  0x4e5d639758d11a3446b2e29a2358c8d63453b86b1a22c688d70235c0a72829cb,
                  0x22358d39634e5c0a97029c686b814e5053970d634539702e5c0a68eb2e053981,
                  0x539814e5d639758d11a3446b2e29a2358c8d63453970d634458d11ae09c688d6,
                  0x688d632358d14ee1ac688b1a235c08d7029ca0a72e1ab4539702e5c0a68eb2e0])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x5c08d634758d118172c688d5a2358e5c0a2358d0d6344152eb1a234688d65c0a,
                  0x882a5d634468d11acb8a688d632358d14e5c358d1163446b8271a235888d634e,
                  0xd622358d39634e5c0a97029c688d7029cbac68829cb8272e051181446b1a1ac6,
                  0x29ca0a72e1ab4539702e5c0a68829a2358c8d63453b86b1a22c688d7029c688,
                  0x9c688d622358d39811ac68eb1a230288c0a72e29cb811a34e5c0a97029c688d7,
                  0xb8271a235888d634e58d39702a5c0a71a1ae0539414e5c35970d634458d11ae0])
                  (by decide +kernel))))
            (.append (middle := 26112) (q := ⟨12587265228461263478, 7858313405919851341⟩)
              (.append (middle := 25600) (q := ⟨8071215436738984025, 12453437823231755584⟩)
                (.block 512 (pack [
                  0x14e3446b814e5053970d5a29cb8172e0534414d11ac646b1a29dc358d1163446,
                  0x63446b814e3446b111ac69cc08d634758d11814460539714e5c08d1a72e054b8,
                  0x446b1a1ac68829a20a72e09cb81446b1cb814e3446b814e5053970d65c358d11,
                  0x11ae046b814e5053970d63453970288d6397029dc0a72c69cb1a235688d63941,
                  0xe5c0a68eb2e0539814e5d639758d11a3446b2e29a2358c8d63453970d634458d,
                  0x4458d11ae09c688d622358d39634e5c0a97029c686b814e5053970d634539702])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x58d1163446b811ae0539414e5c3568a72e05cb814d1053446b191ac68a770d63,
                  0x1a29cb8172e05347597029cc0a72eb1cbac688d1a2359714d11ac646b1a29dc3,
                  0x29cb86b1a22c688d704e3446b111ac69cb1a72e054b814e3435c0a72829cb86b,
                  0x5688d639758e5c0a77029cb1a23029cb86b1a29cb8172e0534414d11ac646b1a,
                  0x46b191ac68a770d634458d11ae0538d11ac446b1a7302358d1d6344605cb1a23,
                  0x46b1a3ac688c0b963446ad11ac72e0511ac686b1a20a9758d11a3446b2e0534])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x8d1a72e054b814e3435c0a72829cb86b2e1ac688b1a235c138d11ac446b1a72e,
                0x1a29dc358d1163446b814e3446b111ac69cc08d634758d11814460539714e5c0,
                0x4e5c08d1a72e054b814e3446b814e5053970d5a29cb8172e0534414d11ac646b,
                0xca0a72e1acb86b1a22c688d704e3446b111ac69cc08d634758d1181446053971,
                0x9cb8272e0511ac72e053b814e58c8c0a72e29cb811ac69cb8152e0538d0d7029,
                0x69cb8152e0538d11ae0539414e5c3568a72e05cb814d11acb814e60539758882])
                (by decide +kernel))))
          (.append (middle := 28672) (q := ⟨6224025682747700036, 10407232518333885956⟩)
            (.append (middle := 27648) (q := ⟨8602071504485449091, 6310138094721163178⟩)
              (.append (middle := 27136) (q := ⟨10619389637326230035, 9428954354987751919⟩)
                (.block 512 (pack [
                  0x6b1a29cb86b1a23029cb1a235688d639758e5c0a77029cb191814e5c53970234,
                  0x111ac69cb1a72e054b814e3435c0a72829cb86b1a29cb8172e0534414d11ac64,
                  0x29cc0a72eb1cbac688d1a2359714d11ac646b1a29cb86b1a22c688d704e3446b,
                  0x3446b191ac68a770d634458d11ae046b814e5053970d5a29cb8172e053475970,
                  0x8271a235888d634e58d39702a5c0a71a1ae0539414e5c3568a72e05cb814d105,
                  0x29a3acb814e60539758e5d634468d11acb8a688d632358d14e5c358d1163446b])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x8d5a2358e5c0a2358d14e5c358d1163446b811ae0539414e5c358d14e5c0b970,
                  0x9cb8172e053446b2e0539814e5d6220a72e09cb814458e5c0a77029cb1a72c68,
                  0xb1cb814ee0539634460539714e5c08d1a72e054b814e3446b814e5053970d5a2,
                  0xcb8a688d632358d14e34539702e5c0a68eb2e0539814e5d634414e5c13970288,
                  0x814d11acb814e605397588829cb8272e051181446b1a1ac6882a5d634468d11a,
                  0x8d11acb814d11ac646b1a29dc358d1163446b811ae0539414e5c3568a72e05cb])
                  (by decide +kernel)))
              (.append (middle := 28160) (q := ⟨5562375034928940875, 8475214865404539533⟩)
                (.block 512 (pack [
                  0x5c0b97029a3acb814e605397588829cb8272e051181446b1a1ac6882a5d63446,
                  0x63446ad11ac728288d634358d10539758d11a3446b2e29a2358c8d634538d14e,
                  0x53446b191ac68a770d634458d11ae0538d11ac446b1a7302358d1d634460539,
                  0xa2358e5c0a77029cb1a72c688d5a2358e50511ac686b1a20a9758d11a3446b2e,
                  0x468d11acb8a688d632358d14e5c358d1163446b811ae0539414e5c358d14e5c0,
                  0x9702a5c0a71a1ae0539414e5c358d14e5c0b97029a3acb814e60539758e5d634])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa29cb8172e0534414d11ac646b1a29dc358d1163446b8271a235888d634e58d3,
                  0xac72eb1a234688d65c53446b191ac68a770d634458d11ae046b814e5053970d5,
                  0xb1a72c69cb8152e0538d0d7029ca0a72e1ac68a72e05cb814d1d65c0a73029cb,
                  0xa72e1ac68a72e05cb814d1053446b191ac68a72e1ac688b1a235c138d11ac446,
                  0x814e5c53970235c08d634758d118172c688d5a2358e5d6397029dc0a72c688c0,
                  0x6882a5d634468d11acb814d11ac646b1a29c68a72e05cb814d11acb814e58d11])
                  (by decide +kernel))))
            (.append (middle := 29696) (q := ⟨10444333609682903219, 9645049999321952189⟩)
              (.append (middle := 29184) (q := ⟨9331836712078155149, 10490514591568890080⟩)
                (.block 512 (pack [
                  0x14e5c3568a72e05cb814d11acb814e605397588829cb8272e051181446b1a1ac,
                  0x9cc0a72eb1cbac688d1a2359714d11ac646b1a29dc358d1163446b811ae05394,
                  0x2358d0d6344152eb1a234688d65c53446b191ac68a71a29cb8172e0534759702,
                  0x8d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4414e5c13970288c0a,
                  0x88d65c0a73029cbac72eb1a234688d65c0a688d632358d14ee1ac688b1a235c0,
                  0x22c688d704e3446b111ac69cc08d634758d11814460539714e5c08d634e5c0a6])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa235688d63941446b1a1ac68829cbac688d1a2359714d11ac646b1a29cb86b1a,
                  0x9a2358c8d63453b86b1a22c688d7029c688d622358d39811ac68eb1a23029cb1,
                  0xc138d11ac446b1a72c69cb8152e0538d0d7029ca0a72e1ab4539702e5c0a6882,
                  0x14d1d65c0a73029cbac72eb1a234688d65c53446b191ac68a72e1ac688b1a235,
                  0x1a235c138d11ac446b1a72c69cb8152e0538d0d7029ca0a72e1ac68a72e05cb8,
                  0x2a5c0a71a235c0a72829cb86ad14e5c0b97029a20a688d632358d14ee1ac688b])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x29cc0a72eb1a20a72e09cb814458e5c0a77029cb1a23029cb8a72e0468d3970,
                0x460539714e5c08d1a72e054b814e3435c0a72829cb86b1a29cb8172e05347597,
                0xc0a688d65c0a73029cbac72eb1a234688d65c0a688d634e5c08d634758d11814,
                0x4688d65c0a688d632358d14ee1ac688b1a235c08d7029ca0a72e1ab4539702e5,
                0x2e05cb814d1d65c0a73029cbac4414e5c13970288c0a2358d0d6344152eb1a23,
                0x29cb8172e05347597029cc0a72eb1cbac688d1a2359714d11ac646b1a29c68a7])
                (by decide +kernel)))))))
    (.append (middle := 45056) (q := ⟨8561395485302175794, 12146496362675815268⟩)
      (.append (middle := 37888) (q := ⟨6744722809607554991, 11932927904573672954⟩)
        (.append (middle := 34304) (q := ⟨11004680576490701609, 6326795215092113842⟩)
          (.append (middle := 32256) (q := ⟨8307609264274587602, 8311657799950982778⟩)
            (.append (middle := 31232) (q := ⟨12222636070005795368, 11445728698037742456⟩)
              (.append (middle := 30720) (q := ⟨10847016942339359408, 11418897056756781584⟩)
                (.block 512 (pack [
                  0xa9758d11a3446b2e053446b191ac68a770d634458d11ae046b814e5053970d5a,
                  0x8a71a29cb8172e053446b2e0539814e5d6220a72e09cb814460511ac686b1a20,
                  0x29dc0a72c6460539714e5c08d702358d1d63446053963446b2e053446b191ac6,
                  0x29ca0a72e1ac68a72e05cb814d1d65c0a73029cbac68829cb8272e051163970,
                  0x8829cb8272e0511ac72e053b814e58c8c0a72e29cb811ac69cb8152e0538d0d7,
                  0x23469cb8152e0538d11ae0539414e5c3568a72e05cb814d11acb814e60539758])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x11acb86b2e0539814e5d6220a72e09cb814458e5c0a77029cb191814e5c53970,
                  0xac68eb1a230288c0a72e29cb811ac69cb814d11acb814e60539758e5d634468d,
                  0xd65c0a73029cbac4414e5c13970288b1cb814ee05396323029cb8a72e046b811,
                  0xcb191814e5c5397023469cb8152e0538d0d7029ca0a72e1ac68a72e05cb814d1,
                  0x9cbac68829cb8272e051181446b1a1ac68829a20a72e09cb814458e5c0a77029,
                  0x29cb8a72e0468d39702a5c0a71a29c688d622358d39634e5c0a97029c688d702])
                  (by decide +kernel)))
              (.append (middle := 31744) (q := ⟨11111165351636377160, 11912431065464182816⟩)
                (.block 512 (pack [
                  0xb4539702e5c0a688d65c0a73029cbac4414e5c13970288b1cb814ee053963230,
                  0x5116397029dc0a72c688c0a72e29cb811a34e5c0a97029c688d7029ca0a72e1a,
                  0x235c08d7029ca0a72e1ac68a72e05cb814d1d65c0a73029cbac68829cb8272e0,
                  0x39704e5c0a22c72e053b814e58d3963446ad11ac72e0511ac68a72e1ac688b1a,
                  0x1a235c0a72829cb86b2e1ac688b1a235c0a71a2358e5c0a2358d0d634414d105,
                  0x235c0a71a235888d634e6046b1a3ac688c0a23029cb8a72e0468d39702a5c0a7])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x4b814e3435c0a72829cb86ad14e5c0b97029a20a688d632358d14ee1ac688b1a,
                  0x8152e0538d0d7029ca0a72e1acb86b1a22c688d704e3446b111ac69cb1a72e05,
                  0xd634458d11ae0538d11ac446b1a7302358d1d634460511814e5c5397023469cb,
                  0xc69cb8152e0538d11ae0539414e5c3568a72e05cb814d1053446b191ac68a770,
                  0xa72eb110539704e5c0a230288d634358d10539758d11ae0538d11ac446b1a72,
                  0xb8a72e046b1a72e054b814e3435c0a72829cb86b1a29cb8172e05347597029cc])
                  (by decide +kernel))))
            (.append (middle := 33280) (q := ⟨6328091860293909818, 7594218727852270552⟩)
              (.append (middle := 32768) (q := ⟨7138639619741536976, 10190538454991616440⟩)
                (.block 512 (pack [
                  0xcb8172e053446b2e0539814e5d6220a72e09cb81446b1cb814ee05396323029c,
                  0x1cb814ee0539634460539714e5c08d1a72e054b814e3446b814e5053970d5a29,
                  0xb811ae0539414e5c3568a72e05cb814d1d65c0a73029cbac4414e5c13970288b,
                  0xa1ac68829a20a72e09cb81446b1cb814e3446b814e5053970d65c358d1163446,
                  0xa72829cb86ad14e5c0b97029a3acb814e605397588829cb8272e051181446b1,
                  0x4414e5c13970288b1cb814ee05396323029cb8a72e046b1a72e054b814e3435c])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x6b1a29cb8172e0534414d11ac646b1a29c68a72e05cb814d1d65c0a73029cbac,
                  0x8272e05116397029dc0a72c69cb1a235688d639758e5c0a77029cb1a23029cb8,
                  0x9702a5c0a71a235c0a72829cb86ad14e5c0b97029a3acb814e605397588829cb,
                  0x597029cc0a72eb1a20a72e09cb814458e5c0a77029cb1a23029cb8a72e0468d3,
                  0x6323029cb8a72e046b1a72e054b814e3435c0a72829cb86b1a29cb8172e05347,
                  0x8d14e34539702e5c0a68eb2e0539814e5d6220a72e09cb81446b1cb814ee0539])
                  (by decide +kernel)))
              (.append (middle := 33792) (q := ⟨10802186008256701193, 6090130597313563171⟩)
                (.block 512 (pack [
                  0x29dc0a72c688c0a72e29cb811ae046b1a3ac688c0a72c688d65c0a688d63235,
                  0x46b1a3ac688c0a72c688d5a2358e50511ac686b1a20a68829cb8272e05116397,
                  0xbac72e053b814e58c8c0a72e29cb811a34e5c0a97029c68a71a235888d634e60,
                  0x288b1cb814ee05396323029cb8a72e046b811ac68eb1a2302e58d11ab446b1c,
                  0x46b1a7302358d1d63446053963446ad11ac728288d634358d10534414e5c1397,
                  0xad11ac72eb1cb814ee0539634460539714e5c08d1a72e054b814e34538d11ac4])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x8d7029ca0a72e1ab4539702e5c0a68829a2358c8d63453970d63446053963446,
                  0x2e0511ac72e053b814e58d3963446ad11ac72e0511ac68a72e1ac688b1a235c0,
                  0x52e0538d11ae0539414e5c3568a72e05cb814d11acb814e605397588829cb827,
                  0x14e60539758d10539704e5c0a22c72e053b814e58d11814e5c5397023469cb81,
                  0x460539714e5c08d1a72e054b814e3435c0a72829cb86ad14e5c0b97029a3acb8,
                  0xb1a29c68a72e05cb814d11acb814e58d11814e5c53970235c08d634758d11814])
                  (by decide +kernel)))))
          (.append (middle := 36352) (q := ⟨11529075925526237114, 9226494462918362070⟩)
            (.append (middle := 35328) (q := ⟨10273889189662665689, 8277543024286120165⟩)
              (.append (middle := 34816) (q := ⟨10252911367782921650, 10183911586860955458⟩)
                (.block 512 (pack [
                  0xe29cb811a34e5c0a97029c686b814e5053970d5a29cb8172e0534414d11ac646,
                  0xe5c0b97029a3acb814e605397588829cb8272e0511ac72e053b814e58c8c0a72,
                  0x69cb8152e0538d14e3446b111ac69cb1a72e054b814e3435c0a72829cb86ad14,
                  0xe05347597029cc0a72eb1cbac688d1a235970d65c0a73029cbac68829cb811ac,
                  0x9dc0a72c688c0a72e29cb811a34e5c0a97029c686b814e5053970d5a29cb8172,
                  0x29ca0a72e1ac68a72e05cb814d1d65c0a73029cbac68829cb8272e0511639702])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x829cb8272e0511ac72e053b814e58c8c0a72e29cb811ac69cb8152e0538d0d70,
                  0xa71a1ae0539414e5c35970d634458d11ae0538d11ac72e0511ac686b1a20a68,
                  0x72e09cb814460511ac686b1a20a72eb1a235c0a71a235888d634e58d39702a5c,
                  0xa72e054b814e3435c0a72829cb86b1a29cb8172e05347597029cc0a72eb1a20a,
                  0xe6046b1a3ac688c0b963446ad11ac72eb1cb814ee05396323029cb8a72e046b1,
                  0x5116397029dc0a72c688c0a72e29cb811a34e5c0a97029c68a71a235888d634])
                  (by decide +kernel)))
              (.append (middle := 35840) (q := ⟨8711572221507258572, 10538661422591740321⟩)
                (.block 512 (pack [
                  0xcb811ae046b1a3ac688c0a72c688d5a2358e50511ac686b1a20a68829cb8272e,
                  0x634468d11acb8a688d632358d14e34539702e5c0a688d65c0a72c688c0a72e29,
                  0x4e3446b111ac69cb811ac68eb1a2302e58d11ab446b1cb81446b1a1ac6882a5d,
                  0x3941446b1a1ac68829cbac688d1a2359714d11ac646b1a29cb86b1a22c688d70,
                  0xe5c35970d634458d11ae09c688d622358d39811ac68eb1a23029cb1a235688d6,
                  0x446ad11ac72e0511ac686b1a20a68829cb8272e0511ac72e0538d11ae0539414])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x3446b191ac68a72e1ac688b1a235c138d11ac446b1a72e046b1a3ac688c0b963,
                  0x811ae0539414e5c3568a72e05cb814d1d65c0a73029cbac72eb1a234688d65c5,
                  0xb1cb81446b1a1ac6882a5d634468d11acb814d11ac646b1a29dc358d1163446b,
                  0xcb811ac69cb8152e0538d14e3446b111ac69cb811ac68eb1a2302e58d11ab446,
                  0x63446ad11ac728288d634358d1054bac688d1a235970d65c0a73029cbac68829,
                  0x53446b191ac68a770d634458d11ae0538d11ac446b1a7302358d1d634460539])
                  (by decide +kernel))))
            (.append (middle := 37376) (q := ⟨9359731945392533117, 12948140095775917808⟩)
              (.append (middle := 36864) (q := ⟨8258876860633429388, 10135198439629162667⟩)
                (.block 512 (pack [
                  0x60511814e5c5397023469cb8152e0538d11ae0539414e5c3568a72e05cb814d1,
                  0x814e3435c0a72829cb86b2e1ac688b1a235c138d11ac446b1a7302358d1d6344,
                  0x9814e5d6220a72e09cb81446b1cb814ee05396323029cb8a72e046b1a72e054b,
                  0x11ac446b1a72c69cb8152e0538d0d7029ca0a72e1ab4539702e5c0a68eb2e053,
                  0xac72eb1a234688d65c3597029cc0a72eb1a20a72e046b1a72e054b814e34538d,
                  0x72e0468d39702a5c0a71a1ae0539414e5c3568a72e05cb814d1d65c0a73029cb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x2e5c0a68eb2e0539814e5d6220a72e09cb814458e5c0a77029cb1a23029cb8a,
                  0x358e5c0a71a235c0a72829cb86b2e1ac688b1a235c08d7029ca0a72e1ab45397,
                  0x4d1d65c0a73029cbac4414e5c13970288c0a2358d0d634414d10539704e5c0a2,
                  0x29cb191814e5c539702358d39702a5c0a71a1ae0539414e5c3568a72e05cb81,
                  0x2829cb86ad14e5c0b97029a23597029cc0a72eb110539704e5c0a2358e5c0a77,
                  0x4e5c13970288b1cb814ee05396323029cb8a72e0468d39702a5c0a71a235c0a7])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x469cb8152e0538d0d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac441,
                0x8d702358d1d6344605cb1a235688d639758e5c0a77029cb191814e5c5397023,
                0x97029a3acb814e605397588829cb8272e05116397029dc0a72c6460539714e5c,
                0x14ee05396323029cb8a72e0468d39702a5c0a71a1ae0539414e5c358d14e5c0b,
                0x2e053b814e58d3963446ad11ac728288d634358d10534414e5c13970288b1cb8,
                0x446b814e5053970d5a29cb8172e05347597029cc0a72eb110539704e5c0a22c7])
                (by decide +kernel)))))
        (.append (middle := 41472) (q := ⟨6518944615682265893, 10477610768511929877⟩)
          (.append (middle := 39936) (q := ⟨6521250419493810536, 10478137053185138860⟩)
            (.append (middle := 38912) (q := ⟨8275699767613788509, 6189777724960327711⟩)
              (.append (middle := 38400) (q := ⟨11451625356718190519, 11612454928886909176⟩)
                (.block 512 (pack [
                  0x397588829cb8272e05116397029dc0a72c6460539714e5c08d1a72e054b814e3,
                  0x5397023469cb8152e0538d11ae0539414e5c3568a72e05cb814d11acb814e605,
                  0xc0b97029a3acb814e60539758d10539704e5c0a22c72e053b814e58d11814e5c,
                  0xcb814ee0539634460539714e5c08d1a72e054b814e3435c0a72829cb86ad14e5,
                  0x811ae0539414e5c3568a72e05cb814d1d65c0a73029cbac4414e5c13970288b1,
                  0x29c686b814e5053970d5a29cb8172e0534414d11ac646b1a29dc358d1163446b])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x605397588829cb8272e0511ac72e053b814e58c8c0a72e29cb811a34e5c0a970,
                  0x46b111ac69cb1a72e054b814e3435c0a72829cb86ad14e5c0b97029a3acb814e,
                  0xb1cbac688d1a235970d65c0a73029cbac68829cb811ac69cb8152e0538d14e34,
                  0xcb811a34e5c0a97029c686b814e5053970d5a29cb8172e05347597029cc0a72e,
                  0x5cb814d1d65c0a73029cbac68829cb8272e05116397029dc0a72c688c0a72e29,
                  0x8d1d634460511814e5c5397023469cb8152e0538d0d7029ca0a72e1ac68a72e0])
                  (by decide +kernel)))
              (.append (middle := 39424) (q := ⟨12849248485499700380, 10136146771841593674⟩)
                (.block 512 (pack [
                  0x6ad14e5c0b97029a23597029cc0a72eb1cbac688d1a23597029a2358d3970235,
                  0xd1054bac688d1a23597029a2358c8d63453b86b1a22c688d70235c0a72829cb8,
                  0xb814e34538d11ac446b1a7302358d1d6344605cb1a235688d63970288d634358,
                  0x11ac686b1a20a72eb1a234688d65c3597029cc0a72eb1a20a72e046b1a72e054,
                  0x7597029cc0a72eb1a20a72e09cb814458e5c0a77029cb1a72c688d5a2358e505,
                  0x288c0a2358d0d6344152eb1a234688d65c53446b191ac68a71a29cb8172e0534])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x29c688d7029ca0a72e1ab4539702e5c0a688d65c0a73029cbac4414e5c13970,
                  0xac688c0a72c688d5a2358e5d6397029dc0a72c688c0a72e29cb811a34e5c0a97,
                  0x8d39702a5c0a71a1ae0539414e5c3568a72e05cb814d1053446b191ac68a72e1,
                  0xa23597029cc0a72eb110539704e5c0a2358e5c0a77029cb191814e5c53970235,
                  0x88c0a23029cb8a72e0468d39702a5c0a71a235c0a72829cb86ad14e5c0b97029,
                  0x97029c686b814e5053970d65c358d1163446b8271a235888d634e6046b1a3ac6])
                  (by decide +kernel))))
            (.append (middle := 40960) (q := ⟨10573532524008241958, 9003667713319513859⟩)
              (.append (middle := 40448) (q := ⟨8684133680916584972, 11477276255934813546⟩)
                (.block 512 (pack [
                  0x34758d118172c688d5a2358e5d6397029dc0a72c6460539714e5c08d634e5c0a,
                  0xe5c0a97029c686b814e5053970d65c358d1163446b8271a235888d634e5c08d6,
                  0xb86b1a22c688d7029c688d622358d39811ac68eb1a230288c0a72e29cb811a34,
                  0xc69cb1a235688d63970288d634358d1054bac688d1a23597029a2358c8d63453,
                  0x191ac68a770d634458d11ae046b814e5053970d63453970288d6397029dc0a72,
                  0x72c688d5a2358e5d6397029dc0a72c688c0a72e1ac68a72e05cb814d1053446b])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xc688c0a72e29cb811a34e5c0a97029c68a71a235888d634e6046b1a3ac688c0a,
                  0xd118172c688d5a2358e50511ac686b1a20a68829cb8272e05116397029dc0a72,
                  0xd6344605cb1a235688d639758e5c0a77029cb191814e5c53970235c08d634758,
                  0x14ee0539634460539714e5c08d1a72e054b814e34538d11ac446b1a7302358d1,
                  0x358d1d63446053963446ad11ac728288d634358d10534414e5c13970288b1cb8,
                  0xd65c53446b191ac68a71a29cb8172e053446b2e0539634460539714e5c08d702])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x34758d11814460539714e5c08d634e5c0a688d65c0a73029cbac72eb1a234688,
                0xe5c0a97029c686b814e5053970d65c358d1163446b8271a235888d634e5c08d6,
                0xc08d634758d118172c688d5a2358e5d6397029dc0a72c6460539714e5c08d634,
                0xa7302358d1d634460511814e5c5397023469cb8152e0538d14e3446b111ac69c,
                0x2e046b1a72e054b814e3435c0a72829cb86b2e1ac688b1a235c138d11ac446b1,
                0x446b1a72e046b1a3ac688c0b963446ad11ac72eb1cb814ee05396323029cb8a7])
                (by decide +kernel))))
          (.append (middle := 43520) (q := ⟨5710702660046183378, 10137459304348075192⟩)
            (.append (middle := 42496) (q := ⟨6351375485985198500, 10825571651732895286⟩)
              (.append (middle := 41984) (q := ⟨12397122611137496690, 9472500963884834968⟩)
                (.block 512 (pack [
                  0xeb1a234688d65c3597029cc0a72eb1a20a72e046b1a72e054b814e34538d11ac,
                  0xac69cb1a72e054b814e3446b814e5d634414e5c13970288c0a2358d0d6344152,
                  0x1ac6882a5d634468d11acb814d11ac646b1a29dc358d1163446b814e3446b111,
                  0xa22c688d704e3446b111ac69cb811ac68eb1a2302e58d11ab446b1cb81446b1a,
                  0x63446ad11ac728288d634358d1054bac688d1a2359714d11ac646b1a29cb86b1,
                  0x1acb814d11ac69cb811ac68eb1a230288c0a72e29cb811ae046b1a3ac688c0b9])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xa2358e50511ac686b1a20a9758d11a3446b2e1acb814e60539758e5d634468d1,
                  0xac646b1a29dc358d1163446b814e3446b111ac69cc08d634758d118172c688d5,
                  0x72e053b814e58d3963446ad11ac728288d634358d1054bac688d1a2359714d11,
                  0x34538d14e5c0b97029a20a688d632358d14e5c358d11814e58d11ab446b1cbac,
                  0x758d118172c688d5a2358e50511ac686b1a20a9758d11a3446b2e29a2358c8d6,
                  0x4468d11acb8a688d632358d14e5c358d1163446b8271a235888d634e5c08d634])
                  (by decide +kernel)))
              (.append (middle := 43008) (q := ⟨6801195556535857547, 11950079206818705905⟩)
                (.block 512 (pack [
                  0x3446b111ac69cc08d634758d11814e58d11ab446b1ca0a2358d0d634414e5d63,
                  0x41446b1a1ac6882a5d634468d11acb814d11ac646b1a29dc358d1163446b814e,
                  0x8d11ae046b814e5053970d63453970288d6397029dc0a72c69cb1a235688d639,
                  0x6ad11ac728288d634358d10539758d11a3446b2e29a2358c8d63453970d63445,
                  0x539714e5c08d1a72e054b814e34538d11ac446b1a7302358d1d6344605396344,
                  0x71a235888d634e5c08d634758d118172c688d5a2358e5d6397029dc0a72c6460])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x8c0a2358d0d634414e5d634468d11acb8a688d632358d14e5c358d1163446b82,
                  0x2c688d704e3446b111ac69cb1a72e054b814e3446b814e5d634414e5c1397028,
                  0x235688d63970288d634358d1054bac688d1a23597029a2358c8d63453b86b1a2,
                  0xa2358c8d63453970d634458d11ae09c688d622358d39702358d1d6344605cb1a,
                  0xae046b1a3ac688c0b963446ad11ac728288d634358d10539758d11a3446b2e29,
                  0x688d65c0a688d632358d14e34539702e5c0a688d65c0a72c688c0a72e29cb811])
                  (by decide +kernel))))
            (.append (middle := 44544) (q := ⟨8872680632493396404, 11038718062295815576⟩)
              (.append (middle := 44032) (q := ⟨9885722960175023978, 10411714216235977439⟩)
                (.block 512 (pack [
                  0x5888d634e5c08d634758d118172c688d5a2358e5c0a2358d0d6344152eb1a234,
                  0xa72e29cb811a34e5c0a97029c686b814e5053970d65c358d1163446b8271a23,
                  0x29a2358c8d63453b86b1a22c688d7029c688d622358d39811ac68eb1a230288c,
                  0x8d6397029dc0a72c69cb1a235688d63970288d634358d1054bac688d1a235970,
                  0x34688d65c53446b191ac68a770d634458d11ae046b814e5053970d6345397028,
                  0x235888d634e6046b1a3ac688c0a72c688d5a2358e50511ac686b1a20a72eb1a2])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x829cb8272e05116397029dc0a72c688c0a72e29cb811a34e5c0a97029c68a71a,
                  0x191814e5c53970235c08d634758d118172c688d5a2358e50511ac686b1a20a68,
                  0xb86ad14e5c0b97029a23597029cc0a72eb110539704e5c0a2358e5c0a77029cb,
                  0xa2358e5d6397029dc0a72c6460539714e5c08d1a72e054b814e3435c0a72829c,
                  0x358d1163446b811ae0539414e5c358d14e5c0a2358e5c0a77029cb1a72c688d5,
                  0x22c72e053b814e58c8c0a72e29cb811a34e5c0a97029c686b814e5053970d65c])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x14e3435c0a72829cb86ad14e5c0b97029a3acb814e60539758d10539704e5c0a,
                0x814e58d11814e5c53970235c08d634758d11814460539714e5c08d1a72e054b8,
                0xb814e5053970d5a29cb8172e0534414d11ac646b1a29c68a72e05cb814d11acb,
                0x588829cb8272e0511ac72e053b814e58c8c0a72e29cb811a34e5c0a97029c686,
                0x7023469cb8152e0538d11ae0539414e5c3568a72e05cb814d11acb814e605397,
                0x72e05347597029cc0a72eb110539704e5c0a22c72e053b814e58d11814e5c539])
                (by decide +kernel))))))
      (.append (middle := 52736) (q := ⟨12479438232909517490, 9420838582881762197⟩)
        (.append (middle := 49152) (q := ⟨9245303579576893775, 10475609866953080904⟩)
          (.append (middle := 47104) (q := ⟨9823612426388302274, 12860622000709197003⟩)
            (.append (middle := 46080) (q := ⟨6426520250981700452, 6848531244832128977⟩)
              (.append (middle := 45568) (q := ⟨10233782656991017886, 12702451405214679975⟩)
                (.block 512 (pack [
                  0xc72e0538d11ae0539414e5c35970d634458d11ae046b814e5053970d5a29cb81,
                  0x8eb2e0539814e5d6220a72e09cb814460511ac686b1a20a68829cb8272e0511a,
                  0x4e58c8c0a72e29cb811ac69cb8152e0538d0d7029ca0a72e1ab4539702e5c0a6,
                  0x91ac68a71a29cb8172e05347597029cc0a72eb110539704e5c0a22c72e053b81,
                  0x539414e5c3568a72e05cb814d1d65c0a73029cbac72eb1a234688d65c53446b1,
                  0x20a72e09cb814458e5c0a77029cb1a23029cb8a72e0468d39702a5c0a71a1ae0])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x11a34e5c0a97029c688d7029ca0a72e1ab4539702e5c0a68eb2e0539814e5d62,
                  0x814d1d65c0a73029cbac68829cb8272e05116397029dc0a72c688c0a72e29cb8,
                  0x77029cb191814e5c5397023469cb8152e0538d0d7029ca0a72e1ac68a72e05cb,
                  0x14e5053970d5a29cb8172e05347597029cc0a72eb1a20a72e09cb814458e5c0a,
                  0x9c688d622358d39811ac68eb1a230288c0a72e29cb811a34e5c0a97029c686b8,
                  0xbac4414e5c13970288b1cb814ee05396323029cb8a72e0468d39702a5c0a71a2])
                  (by decide +kernel)))
              (.append (middle := 46592) (q := ⟨10316414319933779261, 9908896171585825493⟩)
                (.block 512 (pack [
                  0x397023469cb8152e0538d0d7029ca0a72e1ab4539702e5c0a688d65c0a73029c,
                  0x714e5c08d702358d1d6344605cb1a235688d639758e5c0a77029cb191814e5c5,
                  0x4e5c0b97029a3acb814e605397588829cb8272e05116397029dc0a72c6460539,
                  0x8b1cb814ee05396323029cb8a72e0468d39702a5c0a71a1ae0539414e5c358d1,
                  0x9c686b814e5053970d634539702e5c0a68eb2e0539814e5d634414e5c1397028,
                  0x29cbac4414e5c13970288d6397029dc0a72c6460539714e5c08d634e5c0a9702])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x5888d634e58d39702a5c0a71a1ae0539414e5c3568a72e05cb814d1d65c0a730,
                  0xe5d634468d11acb86b2e0539814e5d634414e5c08d634e5c0a97029c68a71a23,
                  0xc08d1a72e054b814e3435c0a72829cb86ad14e5c0b97029a3acb814e60539758,
                  0xcb814d1d65c0a73029cbac4414e5c13970288b1cb814ee0539634460539714e5,
                  0x1cb814e3446b814e5053970d65c358d1163446b811ae0539414e5c3568a72e05,
                  0x3acb814e605397588829cb8272e051181446b1a1ac68829a20a72e09cb81446b])
                  (by decide +kernel))))
            (.append (middle := 48128) (q := ⟨8828672630263248602, 5840764272392944336⟩)
              (.append (middle := 47616) (q := ⟨11649051624605397281, 11648992653649842786⟩)
                (.block 512 (pack [
                  0x396323029cb8a72e046b1a72e054b814e3435c0a72829cb86ad14e5c0b97029a,
                  0xac6882a5d634468d11acb86b2e0539814e5d6220a72e09cb81446b1cb814ee05,
                  0x73029cbac68829cb8272e05116397029dc0a72c69cb1a235688d63941446b1a1,
                  0x6b1a1ac68829cbac688d1a2359714d11ac646b1a29c68a72e05cb814d1d65c0a,
                  0x70d634458d11ae09c688d622358d39811ac68eb1a23029cb1a235688d6394144,
                  0x1ac72e0511ac686b1a20a68829cb8272e0511ac72e0538d11ae0539414e5c359])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x91ac68a72e1ac688b1a235c138d11ac446b1a72e046b1a3ac688c0b963446ad1,
                  0x539414e5c3568a72e05cb814d1d65c0a73029cbac72eb1a234688d65c53446b1,
                  0x446b1a1ac6882a5d634468d11acb814d11ac646b1a29dc358d1163446b811ae0,
                  0xc69cb8152e0538d14e3446b111ac69cb811ac68eb1a2302e58d11ab446b1cb81,
                  0xd11ac728288d634358d1054bac688d1a235970d65c0a73029cbac68829cb811a,
                  0xb191ac68a770d634458d11ae0538d11ac446b1a7302358d1d63446053963446a])
                  (by decide +kernel)))
              (.append (middle := 48640) (q := ⟨10329335757355638383, 10728347473184201743⟩)
                (.block 512 (pack [
                  0x6b1a3ac688c0b963446ad11ac72e0511ac686b1a20a9758d11a3446b2e053446,
                  0xd14e5c0b97029a20a688d632358d14ee1ac688b1a235c138d11ac446b1a72e04,
                  0x1ac69cc08d634758d11814e58d11ab446b1cbac72e053b814e58d11814e5c358,
                  0x4e5c0a22c72e053b814e58d11814e5c5397023469cb8152e0538d14e3446b11,
                  0x9cb8a72e046b811ac68eb1a2302e58d11ab446b1ca0a2358d0d634414d105397,
                  0x29cb8172e053446b2e0539814e5d6220a72e09cb81446b1cb814ee0539632302])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x34414e5d63446b814e3446b111ac69cb1a72e054b814e3446b814e5053970d5a,
                  0xac68829cbac688d1a235970d65c0a73029cbac4414e5c13970288c0a2358d0d6,
                  0x72e053b814e58c8c0a72e29cb811ac69cb8152e0538d14e3446b111ac69cb811,
                  0x11ae0539414e5c3568a72e05cb814d11acb814e605397588829cb8272e0511ac,
                  0x2eb110539704e5c0a22c72e053b814e58d11814e5c5397023469cb8152e0538d,
                  0x4e5c35970d634458d11ae046b814e5053970d5a29cb8172e05347597029cc0a7])
                  (by decide +kernel)))))
          (.append (middle := 51200) (q := ⟨7581682930410525887, 10105475411822093328⟩)
            (.append (middle := 50176) (q := ⟨10858912200525888668, 6060043369212443321⟩)
              (.append (middle := 49664) (q := ⟨5602735012941473597, 8965551134536953300⟩)
                (.block 512 (pack [
                  0xa72e09cb814460511ac686b1a20a68829cb8272e0511ac72e0538d11ae053941,
                  0xac69cb8152e0538d0d7029ca0a72e1ab4539702e5c0a68eb2e0539814e5d6220,
                  0x5347597029cc0a72eb110539704e5c0a22c72e053b814e58c8c0a72e29cb811,
                  0x29dc0a72c688c0a72e1ac68a72e05cb814d1053446b191ac68a71a29cb8172e,
                  0x2e0539814e5d6220a72e09cb814458e5c0a77029cb1a72c688d5a2358e5d6397,
                  0x688c0a72e29cb811a34e5c0a97029c688d7029ca0a72e1ab4539702e5c0a68eb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xe1ac68a72e05cb814d1d65c0a73029cbac68829cb8272e05116397029dc0a72c,
                  0xac69cb811ac68eb1a230288c0a72e29cb811ac69cb8152e0538d0d7029ca0a72,
                  0x2358c8d634538d14e5c0b97029a3acb814e60539758e5d634468d11acb814d11,
                  0x14458e5c0a77029cb1a23029cb8a72e046b811ac68eb1a23029cb1a23597029a,
                  0x358d39811ac68eb1a23029cb1a235688d63941446b1a1ac68829a20a72e09cb8,
                  0xad11ac72eb1cb814ee05396323029cb8a72e0468d39702a5c0a71a29c688d622])
                  (by decide +kernel)))
              (.append (middle := 50688) (q := ⟨10861218004337433311, 6956514076209213224⟩)
                (.block 512 (pack [
                  0x39704e5c0a22c72e053b814e58c8c0a72e29cb811ae046b1a3ac688c0b963446,
                  0xe3446b111ac69cc08d634758d11814e58d11ab446b1ca0a2358d0d634414d105,
                  0x4e58d11ab446b1cbac72e053b814e58d11814e5c5397023469cb8152e0538d14,
                  0x4b814e3435c0a72829cb86ad14e5c0b97029a20a688d632358d14e5c358d1181,
                  0x539814e5d6220a72e09cb81446b1cb814ee05396323029cb8a72e046b1a72e05,
                  0x539714e5c08d1a72e054b814e3446b814e5053970d5a29cb8172e053446b2e0])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xd7029ca0a72e1acb86b1a22c688d704e3446b111ac69cc08d634758d1181446,
                  0x302e58d11ab446b1cbac72e053b814e58c8c0a72e29cb811ac69cb8152e0538d,
                  0x538d0d7029ca0a72e1acb86b1a22c688d704e3446b111ac69cb811ac68eb1a2,
                  0x58d11ae0538d11ac446b1a7302358d1d634460511814e5c5397023469cb8152e,
                  0x46ad11ac72e0511ac686b1a20a9758d11a3446b2e053446b191ac68a770d6344,
                  0x688d632358d14ee1ac688b1a235c138d11ac446b1a72e046b1a3ac688c0b9634])
                  (by decide +kernel))))
            (.append (middle := 52224) (q := ⟨9746871995644844966, 12825850958791093631⟩)
              (.append (middle := 51712) (q := ⟨10425345550443963248, 10510413011670310972⟩)
                (.block 512 (pack [
                  0x11814e58d11ab446b1cbac72e053b814e58d11814e5c358d14e5c0b97029a20a,
                  0x814e58d11814e5c5397023469cb8152e0538d14e3446b111ac69cc08d634758d,
                  0x68eb1a2302e58d11ab446b1ca0a2358d0d634414d10539704e5c0a22c72e053b,
                  0x6b1a3ac688c0b963446ad11ac72eb1cb814ee05396323029cb8a72e046b811ac,
                  0x6397029dc0a72c688c0a72e29cb811a34e5c0a97029c68a71a235888d634e604,
                  0x1ae046b1a3ac688c0a72c688d5a2358e50511ac686b1a20a68829cb8272e0511])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x68d11acb8a688d632358d14e34539702e5c0a688d65c0a72c688c0a72e29cb81,
                  0x811ac68eb1a230288c0a72e29cb811ac69cb814d11acb814e60539758e5d6344,
                  0x29cbac688d1a2359714d11ac646b1a29cb86b1a22c688d704e3446b111ac69cb,
                  0x8d7029c688d622358d39811ac68eb1a23029cb1a235688d63941446b1a1ac688,
                  0x5a2358e50511ac686b1a20a9758d11a3446b2e29a2358c8d63453b86b1a22c68,
                  0x4d11ac646b1a29cb86b1a23029cb1a235688d639758e5c0a77029cb1a72c688d])
                  (by decide +kernel)))
              (.block 512 (pack [
                0xca0a2358d0d6344152eb1a234688d65c53446b191ac68a71a29cb8172e053441,
                0x63453b86b1a22c688d704e3446b111ac69cb811ac68eb1a2302e58d11ab446b1,
                0x1ac68829a20a72e09cb814460511ac686b1a20a9758d11a3446b2e29a2358c8d,
                0xd634458d11ae046b814e5053970d65c358d1163446b814e3446b1cb81446b1a,
                0x814e58d11ab446b1ca0a2358d0d6344152eb1a234688d65c53446b191ac68a77,
                0x1acb814d11ac646b1a29dc358d1163446b814e3446b111ac69cc08d634758d11])
                (by decide +kernel)))))
        (.append (middle := 56320) (q := ⟨7539157800139412315, 5933492465949857646⟩)
          (.append (middle := 54784) (q := ⟨7926044405050839245, 9055492178701745102⟩)
            (.append (middle := 53760) (q := ⟨7536851996327867672, 9935889897245944837⟩)
              (.append (middle := 53248) (q := ⟨9352955185510862981, 10492501206038050303⟩)
                (.block 512 (pack [
                  0x11ac69cb811ac68eb1a2302e58d11ab446b1cb81446b1a1ac6882a5d634468d1,
                  0x634358d1054bac688d1a2359714d11ac646b1a29cb86b1a22c688d704e3446b1,
                  0x538d11ac446b1a72c69cb8152e0538d11ae0539758d10539704e5c0a230288d,
                  0x38d11ae0539414e5c3568a72e05cb814d1053446b191ac68a770d634458d11ae,
                  0x1a235c138d11ac446b1a7302358d1d634460511814e5c5397023469cb8152e05,
                  0x22c688d704e3446b111ac69cb1a72e054b814e3435c0a72829cb86b2e1ac688b])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x5c0a97029c688d7029ca0a72e1ab4539702e5c0a68829a2358c8d63453b86b1a,
                  0x86b1a22c688d7029c688d622358d39811ac68eb1a230288c0a72e29cb811a34e,
                  0x1ac728288d634358d10534414e5c13970288d6397029c688d7029ca0a72e1acb,
                  0x91ac68a72e1ac688b1a235c138d11ac446b1a72e046b1a3ac688c0b963446ad1,
                  0x1a3ac688c0a72c688d5a2358e50511ac686b1a20a72eb1a234688d65c53446b1,
                  0x72e053b814e58c8c0a72e29cb811a34e5c0a97029c68a71a235888d634e6046b])
                  (by decide +kernel)))
              (.append (middle := 54272) (q := ⟨11942831584516712150, 9305572617120776209⟩)
                (.block 512 (pack [
                  0xcb86b1a22c688d704e3446b111ac69cb811ac68eb1a2302e58d11ab446b1cbac,
                  0x1cbac72e053b814e58c8c0a72e29cb811ac69cb8152e0538d0d7029ca0a72e1a,
                  0x72e0468d39702a5c0a71a29c688d622358d39811ac68eb1a2302e58d11ab446b,
                  0x172e05347597029cc0a72eb1a20a72e09cb814458e5c0a77029cb1a23029cb8a,
                  0x814ee05396323029cb8a72e046b1a72e054b814e3435c0a72829cb86b1a29cb8,
                  0x1acb86b1a22c688d7029c688d63970288d634358d10534414e5c13970288b1cb])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x58d39811ac68eb1a230288c0a72e29cb811a34e5c0a97029c688d7029ca0a72e,
                  0xa72e1ab4539702e5c0a68829a2358c8d63453b86b1a22c688d7029c688d6223,
                  0x72829cb86b2e1ac688b1a235c138d11ac446b1a72c69cb8152e0538d0d7029ca,
                  0x3446b111ac69cc08d634758d11814460539714e5c08d1a72e054b814e3435c0a,
                  0x46b814e5053970d5a29cb8172e0534414d11ac646b1a29dc358d1163446b814e,
                  0x970288c0a2358d0d634414e5d63446b814e3446b111ac69cb1a72e054b814e34])
                  (by decide +kernel))))
            (.append (middle := 55808) (q := ⟨10208790571764852722, 5699485015983396707⟩)
              (.append (middle := 55296) (q := ⟨8689455426604263545, 6003228736964349558⟩)
                (.block 512 (pack [
                  0x3446b111ac69cb811ac68829cbac688d1a235970d65c0a73029cbac4414e5c13,
                  0xe58d11ab446b1cbac72e053b814e58c8c0a72e29cb811ac69cb8152e0538d14e,
                  0x8d0d7029ca0a72e1acb86b1a22c688d704e3446b111ac69cb811ac68eb1a2302,
                  0x14e34538d11ac446b1a7302358d1d634460511814e5c5397023469cb8152e053,
                  0x758d118172c688d5a2358e5d6397029dc0a72c6460539714e5c08d1a72e054b8,
                  0xc0a97029c686b814e5053970d65c358d1163446b8271a235888d634e5c08d634])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xc72eb1a234688d65c0a688d634e5c08d634758d11814460539714e5c08d634e5,
                  0x7023469cb8152e0538d11ae0539414e5c3568a72e05cb814d1d65c0a73029cba,
                  0x97029a3acb814e60539758d10539704e5c0a22c72e053b814e58d11814e5c539,
                  0x1163446b8271a235888d634e58d39702a5c0a71a1ae0539414e5c358d14e5c0b,
                  0x2e054b814e3446b814e5053970d5a29cb8172e0534414d11ac646b1a29dc358d,
                  0xc358d1163446b814e3446b111ac69cc08d634758d11814460539714e5c08d1a7])
                  (by decide +kernel)))
              (.block 512 (pack [
                0x39634e5c0a97029c686b814e5053970d5a29cb8172e0534414d11ac646b1a29d,
                0xd10539758d11a3446b2e29a2358c8d63453970d634458d11ae09c688d622358d,
                0x8d11ae0538d11ac446b1a7302358d1d63446053963446ad11ac728288d634358,
                0x34e5c0a688d65c0a73029cbac72eb1a234688d65c53446b191ac68a770d63445,
                0x65c358d1163446b8271a235888d634e5c08d634758d11814460539714e5c08d6,
                0x8e5d6397029dc0a72c6460539714e5c08d634e5c0a97029c686b814e5053970d])
                (by decide +kernel))))
          (.append (middle := 58368) (q := ⟨10400922951729423578, 10725326105078061500⟩)
            (.append (middle := 57344) (q := ⟨6780358386209077301, 10471932232593699902⟩)
              (.append (middle := 56832) (q := ⟨10564337166527106053, 9445961388563064344⟩)
                (.block 512 (pack [
                  0x397023469cb8152e0538d14e3446b111ac69cc08d634758d118172c688d5a235,
                  0x2829cb86b2e1ac688b1a235c138d11ac446b1a7302358d1d634460511814e5c5,
                  0x446ad11ac72eb1cb814ee05396323029cb8a72e046b1a72e054b814e3435c0a7,
                  0xeb1a20a72e046b1a72e054b814e34538d11ac446b1a72e046b1a3ac688c0b963,
                  0xe5d634414e5c13970288c0a2358d0d6344152eb1a234688d65c3597029cc0a72,
                  0x1ac646b1a29dc358d1163446b814e3446b111ac69cb1a72e054b814e3446b814])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x11ac68eb1a2302e58d11ab446b1cb81446b1a1ac6882a5d634468d11acb814d1,
                  0x54bac688d1a2359714d11ac646b1a29cb86b1a22c688d704e3446b111ac69cb8,
                  0x230288c0a72e29cb811ae046b1a3ac688c0b963446ad11ac728288d634358d10,
                  0x11a3446b2e1acb814e60539758e5d634468d11acb814d11ac69cb811ac68eb1a,
                  0xe3446b111ac69cc08d634758d118172c688d5a2358e50511ac686b1a20a9758d,
                  0x728288d634358d1054bac688d1a2359714d11ac646b1a29dc358d1163446b814])
                  (by decide +kernel)))
              (.append (middle := 57856) (q := ⟨11666471875862424563, 11550748008553857973⟩)
                (.block 512 (pack [
                  0x32358d14e5c358d11814e58d11ab446b1cbac72e053b814e58d3963446ad11ac,
                  0xac686b1a20a9758d11a3446b2e29a2358c8d634538d14e5c0b97029a20a688d6,
                  0xc358d1163446b8271a235888d634e5c08d634758d118172c688d5a2358e50511,
                  0x14e58d11ab446b1ca0a2358d0d634414e5d634468d11acb8a688d632358d14e5,
                  0xe3446b814e5053970d65c358d1163446b814e3446b111ac69cc08d634758d118,
                  0x29dc0a72c69cb1a235688d63941446b1a1ac68829a20a72e09cb81446b1cb814])
                  (by decide +kernel))
                (.block 512 (pack [
                  0xe29a2358c8d63453970d634458d11ae046b814e5053970d63453970288d63970,
                  0x9c686b814e5053970d634539702e5c0a68eb2e0539814e5d639758d11a3446b2,
                  0xb814d1053446b191ac68a770d634458d11ae09c688d622358d39634e5c0a9702,
                  0x8d1a2359714d11ac646b1a29dc358d1163446b811ae0539414e5c3568a72e05c,
                  0x2e054b814e3435c0a72829cb86b1a29cb8172e05347597029cc0a72eb1cbac68,
                  0x29cb8172e0534414d11ac646b1a29cb86b1a22c688d704e3446b111ac69cb1a7])
                  (by decide +kernel))))
            (.append (middle := 59392) (q := ⟨7533407219493072041, 8528629642162753792⟩)
              (.append (middle := 58880) (q := ⟨7712618162035783775, 12537946007548692213⟩)
                (.block 512 (pack [
                  0x6b1a7302358d1d6344605cb1a235688d639758e5c0a77029cb1a23029cb86b1a,
                  0x86b1a20a9758d11a3446b2e053446b191ac68a770d634458d11ae0538d11ac44,
                  0x688b1a235c138d11ac446b1a72e046b1a3ac688c0b963446ad11ac72e0511ac6,
                  0xc688d5a2358e50511ac686b1a20a72eb1a234688d65c53446b191ac68a72e1ac,
                  0x8d7029ca0a72e1acb86b1a22c688d704e3446b111ac69cc08d634758d118172,
                  0x446b1cbac72e053b814e58d3963446ad11ac72e0511ac68a72e1ac688b1a235c])
                  (by decide +kernel))
                (.block 512 (pack [
                  0x6b191ac68a770d634458d11ae09c688d622358d39811ac68eb1a2302e58d11ab,
                  0x8d634758d118172c688d5a2358e50511ac686b1a20a9758d11a3446b2e05344,
                  0x8d10539758d11ae0538d11ac446b1a72c69cb8152e0538d14e3446b111ac69cc,
                  0xeb1a2302e58d11ab446b1ca0a2358d0d634414d10539704e5c0a230288d63435,
                  0xd11a3446b2e29a2358c8d63453970d634458d11ae09c688d622358d39811ac68,
                  0x8d11ac446b1a7302358d1d63446053963446ad11ac728288d634358d10539758])
                  (by decide +kernel)))
              (.block 80 (pack [
                0x1ac686b1a20a9758d11a3446b2e053446b191ac68a770d634458d11ae053])
                (by decide +kernel)))))))

private theorem rounded_gap :
    0.000000663 ≤ ‖pEnd.value - qEnd.value‖ ∧ ‖pEnd.value - qEnd.value‖ ≤ 0.000000664 := by
  constructor
  · refine le_trans ?_ (abs_re_le_norm _)
    norm_num [pEnd, qEnd, GridPoint.value, scale, sub_re]
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [pEnd, qEnd, GridPoint.value, scale, sub_re, sub_im]

private theorem endpoint_gap {x y : ℂ} (hx : ‖x - pEnd.value‖ ≤ 58471 * ε)
    (hy : ‖y - qEnd.value‖ ≤ 59473 * ε) :
    0 < ‖x - y‖ ∧ ‖x - y‖ ≤ 0.000000665 := by
  have hlo := dist_triangle4 pEnd.value x y qEnd.value
  have hhi := dist_triangle4 x pEnd.value qEnd.value y
  simp only [dist_eq_norm, norm_sub_rev pEnd.value x] at hlo
  simp only [dist_eq_norm, norm_sub_rev qEnd.value y] at hhi
  exact ⟨by linarith only [rounded_gap.1, hlo, hx, hy],
    by linarith only [rounded_gap.2, hhi, hx, hy]⟩

private theorem center_zero (second : Bool) (m : ℕ) : (center second false m).value = 0 := by
  apply Complex.ext <;> norm_num [center, GridPoint.origin, GridPoint.value, scale]

private theorem unshifted {second : Bool} {n k : ℕ} {a : GridPoint}
    (w : Certificate second 0 n (root k).half a) (hk : k < 7) (hn : n ≤ 60000) :
    FoldedWalk.WordValid 7 0.81178713 w.word (ζ ^ k / 2) ∧
      ‖FoldedWalk.word 7 w.word (ζ ^ k / 2) - a.value‖ ≤ ((n + 1 : ℕ) : ℝ) * ε := by
  have h := w.sound (shifted := false) hn (z := ζ ^ k / 2)
    (by simpa only [zero_add, Nat.cast_one, one_mul, center_zero, sub_zero] using seed_error k hk)
  simpa only [radius, Bool.false_eq_true, ite_false, center_zero, sub_zero] using h

private theorem even_p : Even p.word.length := by
  rw [show p.word.length = 58470 by simpa only [zero_add] using p.word_length]
  decide

private theorem even_q : Even q.word.length := by
  rw [show q.word.length = 59472 by simpa only [zero_add] using q.word_length]
  decide

private theorem gap :
    let d := ‖FoldedWalk.word 7 p.word (ζ ^ 6 / 2) - FoldedWalk.word 7 q.word (ζ ^ 1 / 2)‖
    0 < d ∧ d ≤ 0.000000665 :=
  endpoint_gap (by exact_mod_cast (unshifted p (by decide) (by decide)).2)
    (by exact_mod_cast (unshifted q (by decide) (by decide)).2)

/-- Two even order-seven folded words stay within the given radius and their endpoints
have a small, positive separation. -/
public theorem exists_close_folded_words :
    ∃ w v : List ℕ, Even w.length ∧ Even v.length ∧
      FoldedWalk.WordValid 7 0.81178713 w (ζ ^ 6 / 2) ∧
      FoldedWalk.WordValid 7 0.81178713 v (ζ / 2) ∧
      let d := ‖FoldedWalk.word 7 w (ζ ^ 6 / 2) - FoldedWalk.word 7 v (ζ / 2)‖
      0 < d ∧ d ≤ 0.000000665 := by
  refine ⟨p.word, q.word, even_p, even_q, (unshifted p (by decide) (by decide)).1, ?_, ?_⟩
  · simpa only [pow_one] using (unshifted q (by decide) (by decide)).1
  · simpa only [pow_one] using gap

local notation "β" => ((0.000000424624793969362 : ℂ) * I)

private theorem shifted_seed (second : Bool) (k : ℕ)
    (hk : (second = false ∧ k = 6) ∨ (second = true ∧ k = 1)) :
    ‖ζ ^ k / 2 + ζ ^ k * β - ((root k).half.value - (center second true 0).value)‖ ≤ ε := by
  have he := root_error k (by rcases hk with h | h <;> omega)
  have hr : ‖(root k).value / 2 + (root k).value * β -
      ((root k).half.value - (center second true 0).value)‖ ≤ 0.000000000000000001 := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine (norm_le_abs_re_add_abs_im _).trans ?_ <;>
      norm_num [GridPoint.value, GridPoint.half, root, center, scale, sub_re, sub_im, add_re,
        add_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im]
  have hb : ‖1 / 2 + β‖ ≤ 0.6 := by
    refine (norm_add_le _ _).trans ?_
    norm_num [norm_div, norm_mul]
  rw [show ζ ^ k / 2 + ζ ^ k * β = (ζ ^ k - (root k).value) * (1 / 2 + β) +
      ((root k).value / 2 + (root k).value * β) by ring, add_sub_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul he hb (norm_nonneg _) (by norm_num)) hr).trans (by norm_num)

/-- The shifted endpoints agree to within the combined grid errors. The residual
controls the distance from the rational imaginary shift to the exact rotation center. -/
public theorem exists_shifted_folded_words :
    ∃ w v : List ℕ, Even w.length ∧ Even v.length ∧
      FoldedWalk.WordValid 7 0.811787388531 w (ζ ^ 6 / 2 + ζ ^ 6 * β) ∧
      FoldedWalk.WordValid 7 0.811787388531 v (ζ ^ 1 / 2 + ζ ^ 1 * β) ∧
      let d := FoldedWalk.word 7 w (ζ ^ 6 / 2) - FoldedWalk.word 7 v (ζ ^ 1 / 2)
      d ≠ 0 ∧ ‖d - (ζ ^ 1 - ζ ^ 6) * β‖ ≤ 0.000000000000295 := by
  obtain ⟨hp, hp'⟩ := p.sound (shifted := true) (by decide)
    (z := ζ ^ 6 / 2 + ζ ^ 6 * β) (by simpa using shifted_seed false 6 (by decide))
  obtain ⟨hq, hq'⟩ := q.sound (shifted := true) (by decide)
    (z := ζ ^ 1 / 2 + ζ ^ 1 * β) (by simpa using shifted_seed true 1 (by decide))
  refine ⟨p.word, q.word, even_p, even_q, hp, hq, norm_pos_iff.mp gap.1, ?_⟩
  have hd : ‖(pEnd.value - (center false true 58470).value) -
      (qEnd.value - (center true true 59472).value)‖ ≤ 0.000000000000000001 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [GridPoint.value, pEnd, qEnd, center, scale, sub_re, sub_im]
  rw [LocalCopy.word_add, even_p.neg_one_pow, one_mul] at hp'
  rw [LocalCopy.word_add, even_q.neg_one_pow, one_mul] at hq'
  rw [show ∀ a b : ℂ, a - b - (ζ ^ 1 - ζ ^ 6) * β =
    (a + ζ ^ 6 * β) - (b + ζ ^ 1 * β) by intros; ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pEnd.value - (center false true 58470).value)
    _).trans ?_
  refine (add_le_add hp' (norm_sub_le_norm_sub_add_norm_sub _
    (qEnd.value - (center true true 59472).value) _)).trans ?_
  rw [norm_sub_rev (qEnd.value - _)]
  exact (add_le_add le_rfl (add_le_add hd hq')).trans (by norm_num)

/-- The folded close pair gives an upper bound for the order-seven critical radius. -/
public theorem criticalRadius_le_closePair : criticalRadius 7 ≤ 1.6235766 := by
  obtain ⟨w, v, hw, hv, hvalidw, hvalidv, hpos, hgap⟩ := exists_close_folded_words
  exact criticalRadius_le (infinite_GG_of_close_folded_words w v hw hv hvalidw hvalidv hpos hgap)

/-- The order-seven critical radius is strictly below the candidate from the infinite orbit. -/
public theorem criticalRadius_lt_candidate : criticalRadius 7 < candidate :=
  criticalRadius_le_closePair.trans_lt candidate_bounds.1

end TDCSG.Seven

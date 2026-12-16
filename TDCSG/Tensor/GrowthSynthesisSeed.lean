/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.GrowthHalf
import all TDCSG.Tensor.GrowthGrid
import TDCSG.Supercritical.Translations
import TDCSG.CriticalRadius.StrictOrbit

/-! # Minimum-width registers based at a prescribed seed -/

public section

open Complex Metric
open scoped Real

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Growth

open GrowthGrid

variable {m n N w k : ℕ} {r : ℝ} {z u v : ℂ}

private theorem translated {S : Set ℂ} {c : ℂ}
    (h : Bank {x | c + x ∈ S} (2 * k)) (hk : 2 ≤ k) : Fits S (2 * k) k := by
  obtain ⟨p, hi, hp, V, hV, hs, hr⟩ := h.fits (k := k) (by omega) le_rfl
  refine ⟨fun i ↦ c + p i, fun _ _ he ↦ hi (add_left_cancel he), hp, V, hV, ?_, hr⟩
  intro i w hw
  obtain ⟨θ, a, b, hb⟩ := hs i w hw
  refine ⟨θ, proj θ c + a, b, ?_⟩
  rw [← hb]
  ext j
  simp only [above, proj, add_re, add_mul, add_im, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private theorem repeat_from (h : Step m n r u) {B : ℝ} (hb : ‖u‖ ≤ B)
    {y : ℂ} (hy : y ∈ orbit m n r r z) (j : ℕ) (hj : ‖y‖ + j * B + 20 ≤ r) :
    y + j • u ∈ orbit m n r r z := by
  induction j with
  | zero => simpa
  | succ j ih =>
    push_cast at hj
    have hp := ih (by linarith [norm_nonneg u])
    have hd : ‖y + j • u‖ + 20 ≤ r := by
      have hu : ‖j • u‖ ≤ j * B := norm_nsmul_le.trans (by gcongr)
      linarith [norm_add_le y (j • u), norm_nonneg u]
    rw [succ_nsmul, ← add_assoc, ← CriticalRadius.orbit_eq_of_mem hp]
    exact (h.move _ hd).1

private theorem point_from (hu : Step m n r u) (hv : Step m n r v)
    (hr : ‖z‖ + 16 * N + 20 ≤ r) {p : ℕ × ℕ} (hp : p ∈ box N) :
    z + point u v p ∈ orbit m n r r z := by
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  have ha' : (p.1 : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2
  have hb' : (p.2 : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hb).2
  rw [point, ← add_assoc]
  apply repeat_from hv hv.bound
    (repeat_from hu hu.bound (mem_orbit_self ..) p.1 (by linarith))
  have ht : ‖p.1 • u‖ ≤ p.1 * (8 : ℝ) := norm_nsmul_le.trans (by gcongr; exact hu.bound)
  linarith [norm_add_le z (p.1 • u)]

/-- The same coefficient squares work at any starting point, at an extra cost
of at most the distance of the seed from the origin. -/
theorem grid (hm : 2 ≤ m) (hn : 2 ≤ n) (hl : 3 ≤ m.lcm n)
    (hr : ‖z‖ + 16 * N + 20 ≤ r) (hk : 2 ≤ k) (hc : 16 * k ≤ N ^ 2) :
    Fits (orbit m n r r z) (2 * k) k := by
  obtain ⟨u, hu, hb, hs⟩ := Supercritical.exists_local_translations_of_two_le hm hn
  let t := exp (-(2 * π * I / m.lcm n))
  have h₁ : Step m n r u :=
    ⟨hb, fun _ hz ↦ by simpa only [pow_zero, one_mul] using hs 0 hz⟩
  have h₂ : Step m n r (t * u) := by
    refine ⟨?_, fun _ hz ↦ by simpa only [pow_one] using hs 1 hz⟩
    rw [norm_mul, norm_exp_rotationAngle, one_mul]
    exact hb
  obtain ⟨a, ha, ha', hau⟩ := h₁.orient
  obtain ⟨b, hb, hb', hbv⟩ := h₂.orient
  refine translated (c := z) (bank_of_box ha' hb' ?_ (fun p hp ↦
    ⟨point_from ha hb hr hp, ?_⟩) (by omega) (by omega)) hk
  · have hd : u.re * (t * u).im - u.im * (t * u).re ≠ 0 := independent (root_nonreal hl) hu
    rcases hau with rfl | rfl <;> rcases hbv with rfl | rfl
    · exact hd
    all_goals
      simp only [neg_re, neg_im]
      intro he
      apply hd
      linarith
  · change z + -point a b p ∈ orbit m n r r z
    simpa [point, add_comm] using point_from ha.neg hb.neg hr hp

/-- Quadratic examples at minimum width, including mixed orders with one half turn. -/
theorem square (hm : 2 ≤ m) (hn : 2 ≤ n) (hl : 3 ≤ m.lcm n)
    (hr : ‖z‖ + 64 * N + 20 ≤ r) (hN : 2 ≤ N) :
    Fits (orbit m n r r z) (2 * N ^ 2) (N ^ 2) := by
  apply grid hm hn hl (N := 4 * N)
  · push_cast
    linarith
  · nlinarith
  · rw [mul_pow]
    exact le_rfl

open GrowthHalf

private theorem left (hy : u ∈ orbit 2 2 r r z) (hb : ‖u‖ + 1 ≤ r) :
    -2 - u ∈ orbit 2 2 r r z := by
  have hd : u ∈ leftDisk r := mem_closedBall.mpr (by
    rw [dist_eq_norm, leftCenter, sub_neg_eq_add]
    exact (norm_add_le _ _).trans (by simpa))
  have h := apply_mem_orbit (permA_mem_GG 2 2 r r) hy
  rw [permA_apply, genA, diskRotation_of_mem hd, rotation_two] at h
  simpa [leftCenter] using h

private theorem right (hy : u ∈ orbit 2 2 r r z) (hb : ‖u‖ + 1 ≤ r) :
    2 - u ∈ orbit 2 2 r r z := by
  have hd : u ∈ rightDisk r := mem_closedBall.mpr (by
    rw [dist_eq_norm, rightCenter]
    exact (norm_sub_le _ _).trans (by simpa))
  have h := apply_mem_orbit (permB_mem_GG 2 2 r r) hy
  rw [permB_apply, genB, diskRotation_of_mem hd, rotation_two] at h
  simpa [rightCenter] using h

private theorem stride (r : ℝ) : Step 2 2 r 4 := by
  refine ⟨by norm_num, fun z hz ↦ ?_⟩
  have h := mem_orbit_self 2 2 r r z
  constructor
  · rw [show z + 4 = 2 - (-2 - z) by ring]
    apply right (left h (by linarith))
    have hb := norm_sub_le (-2 : ℂ) z
    norm_num at hb
    linarith
  · rw [show z - 4 = -2 - (2 - z) by ring]
    apply left (right h (by linarith))
    have hb := norm_sub_le (2 : ℂ) z
    norm_num at hb
    linarith

private theorem pairs {S : Set ℂ} (hw : 0 < w) (p : Fin (2 * w) → ℂ)
    (hp : ∀ i, p i ∈ S ∧ -p i ∈ S) (hx : ∀ i, 0 < (p i).re)
    (hm : StrictMono fun i ↦ (p i).im / (p i).re) : Bank S w := by
  let a := fun x : Fin (2 * w) × Bool ↦ if x.2 then -p x.1 else p x.1
  refine ⟨a, ?_, fun e v ↦ ?_⟩
  · rintro ⟨i, _ | _⟩
    · exact (hp i).1
    · exact (hp i).2
  have he : a ∘ linkLabel e v = antipodal e v p := by
    funext x
    simp [a, linkLabel, antipodal]
  rw [he]
  exact (stable_antipodal hw e v hx hm).movable

private theorem track_mem (j : ℤ) (hj : ‖z‖ + |(j : ℝ)| * 4 + 20 ≤ r) :
    z + j * 4 ∈ orbit 2 2 r r z ∧ -2 - (z + j * 4) ∈ orbit 2 2 r r z := by
  have h : z + j * 4 ∈ orbit 2 2 r r z := by
    induction j using Int.induction_on with
    | zero => simpa using mem_orbit_self 2 2 r r z
    | succ i _ =>
      push_cast at hj ⊢
      rw [abs_of_nonneg (by positivity)] at hj
      simpa [nsmul_eq_mul] using repeat_from (stride r) (B := 4) (by norm_num)
        (mem_orbit_self 2 2 r r z) (i + 1) (by push_cast; linarith)
    | pred i _ =>
      push_cast at hj ⊢
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i])] at hj
      have h := repeat_from (stride r).neg (B := 4) (by norm_num)
        (mem_orbit_self 2 2 r r z) (i + 1) (by push_cast; linarith)
      rw [nsmul_eq_mul] at h
      push_cast at h
      convert h using 2
      ring
  refine ⟨h, left h ?_⟩
  have hb := norm_add_le z (j * (4 : ℂ))
  rw [norm_mul, Complex.norm_intCast, show ‖(4 : ℂ)‖ = 4 by norm_num] at hb
  linarith

private theorem rotated {S : Set ℂ} (h : Fits {x | -1 + I * x ∈ S} (2 * k) k) :
    Fits S (2 * k) k := by
  obtain ⟨p, hi, hp, V, hV, hs, hr⟩ := h
  refine ⟨fun i ↦ -1 + I * p i, fun _ _ he ↦ hi (mul_left_cancel₀ I_ne_zero (add_left_cancel he)),
    hp, V, hV, ?_, hr⟩
  intro i w hw
  obtain ⟨θ, a, b, hb⟩ := hs i w hw
  refine ⟨θ + π / 2, Real.sin θ + a, b, ?_⟩
  rw [← hb]
  ext j
  have he : proj (θ + π / 2) (-1 + I * p j) = Real.sin θ + proj θ (p j) := by
    simp [proj, Real.sin_add, Real.cos_add, mul_re, mul_im, add_mul]
    ring
  simp only [above, he, Set.mem_ofPred_eq, add_lt_add_iff_left]

private theorem tracks (hz : z.im ≠ 0) (hr : ‖z‖ + 4 * w + 20 ≤ r) (hw : 0 < w) :
    Bank {x | -1 + I * x ∈ orbit 2 2 r r z} w := by
  let p := fun i : Fin (2 * w) ↦ -I * (z + ((i.val : ℂ) - w) * 4 + 1)
  have hp (i : Fin (2 * w)) : -1 + I * p i ∈ orbit 2 2 r r z ∧
      -1 + I * -p i ∈ orbit 2 2 r r z := by
    have hi : (i.val : ℝ) < 2 * w := by exact_mod_cast i.isLt
    have h := track_mem (z := z) (r := r) ((i.val : ℤ) - w) (by
      push_cast
      have hh : |(i.val : ℝ) - w| ≤ w := abs_le.mpr
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val], by linarith⟩
      linarith)
    push_cast at h
    dsimp [p]
    rw [← mul_assoc, mul_neg, I_mul_I, mul_neg, ← mul_assoc, mul_neg, I_mul_I]
    convert h using 2 <;> ring
  have hx (i) : (p i).re = z.im := by norm_num [p, mul_re, mul_im]
  have hy : StrictAnti fun i ↦ (p i).im := by
    intro i j hij
    simpa [p, mul_re, mul_im] using hij
  rcases hz.lt_or_gt with hz | hz
  · apply pairs hw (fun i ↦ -p i) (fun i ↦ by simpa using (hp i).symm) (by simp [hx, hz])
    intro i j hij
    simp only [neg_im, neg_re, hx]
    exact div_lt_div_of_pos_right (neg_lt_neg (hy hij)) (neg_pos.mpr hz)
  · apply pairs hw (fun i ↦ p i.rev) (fun i ↦ hp i.rev) (by simp [hx, hz])
    intro i j hij
    simp only [hx]
    exact div_lt_div_of_pos_right (hy (Fin.rev_lt_rev.mpr hij)) hz

/-- For a nonreal seed the two tracks attain the sharp leading coefficient. -/
theorem half (hz : z.im ≠ 0) (hr : ‖z‖ + 8 * k + 20 ≤ r) (hk : 2 ≤ k) :
    Fits (orbit 2 2 r r z) (2 * k) k := by
  have ht := tracks (w := 2 * k) (r := r) hz (by push_cast; linarith) (by omega)
  exact rotated (ht.fits (by omega) le_rfl)

/-- For a real seed the two-half-turn orbit cannot support a nontrivial code. -/
theorem real (hz : z.im = 0) (hk : 2 ≤ k) : ¬Carries (orbit 2 2 r r z) k := by
  apply not_carries_on_line (0, 1) _ hk
  exact fun y hy ↦ ⟨y.re, Complex.ext (by simp) (by simpa using (orbit_im_eq_zero hz hy).symm)⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Growth

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Basic
import TDCSG.Supercritical.DescentAngle

/-!
# Crossing chords exclude a locally parallel frontier

A chord within unit distance of a disk centre intersects its one-step rotation inside
the disk. For a more distant chord meeting the open core, turn its nearest point toward
the other centre. The chord then comes within unit distance of that centre.
-/

public section

open Complex Metric Set Filter
open scoped Real ComplexConjugate Topology

namespace TDCSG.Supercritical

variable {m n : ℕ} {F : Set ℂ} {s d : ℝ} {c b u v x : ℂ}

/-- Oriented line with unit normal `u` and signed offset `d`, restricted to the disk. -/
private def Chord (F : Set ℂ) (s : ℝ) (c u : ℂ) (d : ℝ) : Prop :=
  ∀ x ∈ ball c s, ((x - c) * conj u).re = d → x ∈ F

private def Parallel (F : Set ℂ) (s : ℝ) : Prop :=
  ∀ x ∈ F ∩ openUnion s, ∀ v w : ℂ, v ≠ 0 → w ≠ 0 →
    (∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ F) → (∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ F) →
    ∃ a : ℝ, w = a • v

private theorem unit_mul_conj (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hu]; norm_num

private theorem unit_ne (hu : ‖u‖ = 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

private theorem chord_of_line (hu : ‖u‖ = 1)
    (hl : ∀ t : ℝ, x + t • (u * I) ∈ ball c s → x + t • (u * I) ∈ F) :
    Chord F s c u ((x - c) * conj u).re := by
  intro y hy he
  let z := (y - x) * conj u
  have hz : z.re = 0 := by
    rw [show z = (y - c) * conj u - (x - c) * conj u by unfold z; ring,
      sub_re, he, sub_self]
  have he' : (z.im : ℂ) * I = z := by
    simpa [hz] using re_add_im z
  have ha : x + z.im • (u * I) = y := by
    rw [real_smul, mul_left_comm, he', show u * z = (y - x) * (u * conj u) by unfold z; ring,
      unit_mul_conj hu, mul_one, add_sub_cancel]
  exact ha ▸ hl z.im (ha.symm ▸ hy)

private theorem chord_normal
    (hv : v ≠ 0) (hl : ∀ t : ℝ, x + t • v ∈ ball c s → x + t • v ∈ F) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ 0 ≤ ((x - c) * conj u).re ∧
      Chord F s c u ((x - c) * conj u).re := by
  let u := v / (‖v‖ : ℂ) / I
  have hu : ‖u‖ = 1 := by
    simp [u, div_self (norm_ne_zero_iff.mpr hv)]
  have hc : Chord F s c u ((x - c) * conj u).re := by
    apply chord_of_line hu
    intro t
    rw [show t • (u * I) = (t / ‖v‖) • v by
      unfold u; rw [div_mul_cancel₀ _ I_ne_zero, real_smul, real_smul, ofReal_div]; ring]
    exact hl _
  rcases le_total 0 ((x - c) * conj u).re with h | h
  · exact ⟨u, hu, h, hc⟩
  · refine ⟨-u, by simpa, by rw [map_neg, mul_neg, neg_re]; exact neg_nonneg.mpr h,
      fun y hy he ↦ hc y hy ?_⟩
    simpa only [map_neg, mul_neg, neg_re, neg_inj] using he

private theorem Chord.local_line (h : Chord F s c u d) (hu : ‖u‖ = 1)
    (hx : x ∈ ball c s) (he : ((x - c) * conj u).re = d) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • (u * I) ∈ F := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • (u * I)) := by fun_prop
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (show x + (0 : ℝ) • (u * I) ∈ ball c s by simpa))] with t ht
  apply h _ ht
  dsimp only
  rw [real_smul, show (x + (t : ℂ) * (u * I) - c) * conj u =
    (x - c) * conj u + (t : ℂ) * I * (u * conj u) by ring, unit_mul_conj hu]
  simpa using he

private theorem Chord.transfer (h : Chord F s c u d) (hu : ‖u‖ = 1)
    (hp : Parallel F s) (hs : ball c s ⊆ openUnion s) (hx : x ∈ ball c s)
    (he : ((x - c) * conj u).re = d) (hv : v ≠ 0)
    (hl : ∀ t : ℝ, x + t • v ∈ ball b s → x + t • v ∈ F) (hx' : x ∈ ball b s) :
    Chord F s b u ((x - b) * conj u).re := by
  have hv' : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ F := by
    have hc : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show x + (0 : ℝ) • v ∈ ball b s by simpa))] with t ht
    exact hl _ ht
  obtain ⟨a, ha⟩ := hp x ⟨h x hx he, hs hx⟩ v (u * I) hv (mul_ne_zero (unit_ne hu) I_ne_zero)
    hv' (h.local_line hu hx he)
  apply chord_of_line hu
  intro t
  rw [ha, smul_smul]
  exact hl _

private theorem Chord.rotate (h : Chord F s c u d)
    (hA : MapsTo (rotation m c) (F ∩ ball c s) F) (k : ℕ) :
    Chord F s c (exp (-(2 * π * I / m)) ^ k * u) d := by
  let z := exp (-(2 * π * I / m)) ^ k
  have hz : ‖z‖ = 1 := by simp [z, norm_pow, norm_exp_rotationAngle]
  have hmap : MapsTo (rotation m c) (F ∩ ball c s) (F ∩ ball c s) :=
    fun _ hy ↦ ⟨hA hy, by simpa [mem_ball] using hy.2⟩
  intro y hy he
  let w := c + conj z * (y - c)
  have hw : w ∈ ball c s := by
    simpa [mem_ball, w, dist_eq_norm, norm_mul, hz] using hy
  have hw' : w ∈ F := by
    apply h w hw
    change ((y - c) * conj (z * u)).re = d at he
    rw [map_mul] at he
    unfold w
    rwa [add_sub_cancel_left, mul_comm (conj z), mul_assoc]
  have hm := (hmap.iterate k (show w ∈ F ∩ ball c s from ⟨hw', hw⟩)).1
  rw [iterate_rotation] at hm
  change c + z * (w - c) ∈ F at hm
  simpa [w, ← mul_assoc, unit_mul_conj hz] using hm

private theorem Chord.far (h : Chord F s c u d) (hu : ‖u‖ = 1)
    (hm : 3 ≤ m) (hs : 2 < s) (hsub : ball c s ⊆ openUnion s)
    (hA : MapsTo (rotation m c) (F ∩ ball c s) F) (hp : Parallel F s) :
    1 < |d| := by
  by_contra! hd
  let θ := π / (m : ℝ)
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ π / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hm)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi ht.le (by linarith [Real.pi_pos]) ht'
  rw [Real.cos_pi_div_three] at hc
  let z := exp ((-θ : ℝ) * I)
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  have hz' : z.re = Real.cos θ := by unfold z; rw [exp_ofReal_mul_I_re, Real.cos_neg]
  let a := d / Real.cos θ
  have ha : a * Real.cos θ = d := div_mul_cancel₀ _ (by linarith)
  have ha' : |a| ≤ 2 := by
    rw [show |a| = |d| / Real.cos θ by
      unfold a; rw [abs_div, abs_of_pos (show 0 < Real.cos θ by linarith)]]
    exact (div_le_iff₀ (by linarith : 0 < Real.cos θ)).mpr (by linarith)
  let y := c + (a : ℂ) * z * u
  have hy : y ∈ ball c s := by
    simpa [y, mem_ball, dist_eq_norm, norm_mul, hz, hu] using ha'.trans_lt hs
  have he : ((y - c) * conj u).re = d := by
    unfold y
    rw [add_sub_cancel_left, mul_assoc, unit_mul_conj hu, mul_one]
    simpa [hz'] using ha
  let w := exp (-(2 * π * I / m))
  have hw : w = z * z := by
    unfold w z θ
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have hw' : ‖w * u‖ = 1 := by rw [norm_mul, hu, norm_exp_rotationAngle, one_mul]
  have hrot : Chord F s c (w * u) d := by simpa only [pow_one] using h.rotate hA 1
  have he' : ((y - c) * conj (w * u)).re = d := by
    have heq : (y - c) * conj (w * u) = (a : ℂ) * conj z := by
      unfold y
      rw [add_sub_cancel_left, hw, map_mul, map_mul]
      linear_combination (a : ℂ) * z * conj z * conj z * (unit_mul_conj hu) +
        (a : ℂ) * conj z * (unit_mul_conj hz)
    rw [heq]
    simpa [hz'] using ha
  obtain ⟨t, ht''⟩ := hp y ⟨h y hy he, hsub hy⟩ (u * I) (w * u * I)
    (mul_ne_zero (unit_ne hu) I_ne_zero) (mul_ne_zero (unit_ne hw') I_ne_zero)
    (h.local_line hu hy he) (hrot.local_line hw' hy he')
  have hwt : w = t := by
    rw [real_smul, ← mul_assoc] at ht''
    exact mul_right_cancel₀ (unit_ne hu) (mul_right_cancel₀ I_ne_zero ht'')
  have him : w.im = -Real.sin (2 * θ) := by
    rw [show w = exp (((-(2 * θ) : ℝ) : ℂ) * I) by unfold w θ; congr 1; push_cast; ring,
      exp_ofReal_mul_I_im, Real.sin_neg]
  rw [hwt, ofReal_im] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * θ) (by linarith [Real.pi_pos])]

private theorem exists_rotated_foot (hm : 3 ≤ m) (hu : ‖u‖ = 1) (hbc : dist b c = 2)
    (hd : 1 < d) (hd' : d < 2) (h : Chord F s c u d)
    (hA : MapsTo (rotation m c) (F ∩ ball c s) F) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ Chord F s c w d ∧
      c + (d : ℂ) * w ∈ ball b 2 ∧ |((c + (d : ℂ) * w - b) * conj w).re| ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_nearest_power hm (b - c) u
  let w := exp (-(2 * π * I / m)) ^ k * u
  have hw : ‖w‖ = 1 := by simp [w, norm_pow, norm_exp_rotationAngle, hu]
  rw [dist_eq_norm] at hbc
  change ‖b - c - w‖ ^ 2 ≤ _ at hk
  rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, hbc, hw, hu] at hk
  have hlo : 1 ≤ ((b - c) * conj w).re := by linarith
  have hhi : ((b - c) * conj w).re ≤ 2 := by
    simpa [norm_mul, hw, hbc] using re_le_norm ((b - c) * conj w)
  refine ⟨w, hw, h.rotate hA k, ?_, ?_⟩
  · have he : ‖b - c - (d : ℂ) * w‖ ^ 2 < 2 ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, hbc, norm_mul,
        hw, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < d),
        map_mul, conj_ofReal, mul_left_comm (b - c), mul_re, ofReal_im, ofReal_re, zero_mul,
        sub_zero]
      nlinarith
    rw [mem_ball, dist_comm, dist_eq_norm, ← sub_sub]
    nlinarith
  · rw [show (c + (d : ℂ) * w - b) * conj w =
        (d : ℂ) * (w * conj w) - (b - c) * conj w by ring, unit_mul_conj hw,
      mul_one, sub_re, ofReal_re]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem chord_false (hm : 3 ≤ m) (hn : 3 ≤ n) (hs : 2 < s)
    (hx : x ∈ F) (hxc : x ∈ ball c 2) (hbc : dist b c = 2)
    (hc : ball c s ⊆ openUnion s) (hb : ball b s ⊆ openUnion s)
    (hA : MapsTo (rotation m c) (F ∩ ball c s) F)
    (hB : MapsTo (rotation n b) (F ∩ ball b s) F)
    (hchord : ∀ a ∈ ({c, b} : Set ℂ), ∀ y ∈ F ∩ ball a s, ∃ v : ℂ, v ≠ 0 ∧
      ∀ t : ℝ, y + t • v ∈ ball a s → y + t • v ∈ F)
    (hp : Parallel F s) : False := by
  obtain ⟨v, hv, hl⟩ := hchord c (by simp) x ⟨hx, ball_subset_ball hs.le hxc⟩
  obtain ⟨u, hu, hd, h⟩ := chord_normal hv hl
  let d := ((x - c) * conj u).re
  have hd' : 1 < d := by simpa only [abs_of_nonneg hd] using h.far hu hm hs hc hA hp
  have hd'' : d < 2 := by
    apply (re_le_norm _).trans_lt
    simpa [norm_mul, hu, mem_ball, dist_eq_norm] using hxc
  obtain ⟨w, hw, hrot, hyb, hnear⟩ := exists_rotated_foot hm hu hbc hd' hd'' h hA
  let y := c + (d : ℂ) * w
  have hyc : y ∈ ball c s := by
    simpa [y, mem_ball, dist_eq_norm, norm_mul, hw, abs_of_pos (show 0 < d by linarith)]
      using hd''.trans hs
  have he : ((y - c) * conj w).re = d := by
    unfold y
    rw [add_sub_cancel_left, mul_assoc, unit_mul_conj hw, mul_one, ofReal_re]
  have hyb' := ball_subset_ball hs.le hyb
  obtain ⟨v', hv', hl'⟩ := hchord b (by simp) y ⟨hrot y hyc he, hyb'⟩
  exact hnear.not_gt ((hrot.transfer hw hp hc hyc he hv' hl' hyb').far hw hn hs hb hB hp)

/-- A set locally containing a unique line direction and containing its full chords
cannot meet the open core if both disk rotations preserve it in the interiors. -/
theorem chordGeometry_false (hm : 3 ≤ m) (hn : 3 ≤ n) (hs : 2 < s)
    (hmeet : (F ∩ openUnion 2).Nonempty)
    (hA : MapsTo (rotation m leftCenter) (F ∩ ball leftCenter s) F)
    (hB : MapsTo (rotation n rightCenter) (F ∩ ball rightCenter s) F)
    (hchord : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∀ x ∈ F ∩ ball c s,
      ∃ v : ℂ, v ≠ 0 ∧ ∀ t : ℝ, x + t • v ∈ ball c s → x + t • v ∈ F)
    (hpar : ∀ x ∈ F ∩ openUnion s, ∀ v w : ℂ, v ≠ 0 → w ≠ 0 →
      (∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ F) → (∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ F) →
      ∃ a : ℝ, w = a • v) : False := by
  have hbc : dist rightCenter leftCenter = 2 := by
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  obtain ⟨x, hx, h | h⟩ := hmeet
  · exact chord_false hm hn hs hx h hbc subset_union_left subset_union_right hA hB hchord hpar
  · exact chord_false hn hm hs hx h ((dist_comm _ _).trans hbc) subset_union_right
      subset_union_left hB hA (by rwa [pair_comm]) hpar

end TDCSG.Supercritical

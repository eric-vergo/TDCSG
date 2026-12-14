/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.AnnulusChord
public import TDCSG.Supercritical.AnnulusTransfer

/-!
# Excluding the frontier from both annuli

For a line passing through the central hole, choose the direction pointing
away from its nearest point to the centre. Follow its component to the
test point and turn the line into a crossing chord of the opposite disk.
-/

public section

open Complex Metric Set Filter
open scoped Real ComplexConjugate Topology

namespace TDCSG.Supercritical.Annulus

variable {m n : ℕ} {F : Set ℂ} {s a K : ℝ} {c b w x : ℂ}

/-- Orient the local segment so the first coordinate of the point in its
own frame is nonnegative. -/
private theorem orient (hx : x ∈ F) (hp : HasLinePatch F x) (c : ℂ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ 0 ≤ ((x - c) * conj w).re ∧
      ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ F := by
  obtain ⟨u, hu, d, hd, h⟩ := hp
  let v := u / (‖u‖ : ℂ)
  have hv : ‖v‖ = 1 := by simp [v, div_self (norm_ne_zero_iff.mpr hu)]
  have hline : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ F := by
    have ht : Tendsto (fun t : ℝ ↦ t / ‖u‖) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ ↦ t / ‖u‖) by fun_prop).tendsto 0
    filter_upwards [ht (ball_mem_nhds 0 hd)] with t htd
    rw [show t • v = (t / ‖u‖) • u by simp only [real_smul, v, ofReal_div]; ring]
    exact h x ⟨hx, mem_ball_self hd⟩ (t / ‖u‖) (mem_ball_zero_iff.mp htd)
  rcases le_total 0 ((x - c) * conj v).re with he | he
  · exact ⟨v, hv, he, hline⟩
  · refine ⟨-v, by simpa, by rw [map_neg, mul_neg, neg_re]; exact neg_nonneg.mpr he, ?_⟩
    have ht : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    simpa only [smul_neg, neg_smul] using ht.eventually hline

private theorem coordinate_sq (hw : ‖w‖ = 1) (x c : ℂ) (t : ℝ) :
    ‖x + t • w - c‖ ^ 2 =
      (((x - c) * conj w).re + t) ^ 2 + ((x - c) * conj w).im ^ 2 := by
  have he : w * conj w = 1 := by rw [mul_conj, normSq_eq_norm_sq, hw]; norm_num
  have hn : ‖x + t • w - c‖ = ‖(x + t • w - c) * conj w‖ := by
    rw [norm_mul, norm_conj, hw, mul_one]
  rw [hn, real_smul, add_sub_right_comm, add_mul, mul_assoc, he, mul_one,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero, sq]

/-- Extend a segment in one component of the annulus up to the transfer
point. Its line can meet the inner hole on the opposite side. -/
private theorem continue_to_test (P : Patches F n s a c) (B : Bounds n s a K)
    (hlo : a < ‖x - c‖) (hhi : ‖x - c‖ < s) (hw : ‖w‖ = 1)
    (hre : 0 ≤ ((x - c) * conj w).re) (hd : |((x - c) * conj w).im| ≤ a)
    (hl : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ F) :
    let d := ((x - c) * conj w).im
    let y := c + w * ((1.48 : ℂ) + (d : ℂ) * I)
    y ∈ ball c s ∧ ∀ᶠ t : ℝ in 𝓝 0, y + t • w ∈ F := by
  let u := ((x - c) * conj w).re
  let d := ((x - c) * conj w).im
  let v := 1.48 - u
  have hx : ‖x - c‖ ^ 2 = u ^ 2 + d ^ 2 := by
    simpa only [zero_smul, add_zero] using coordinate_sq hw x c 0
  have hx₁ : a ^ 2 < u ^ 2 + d ^ 2 := by
    rw [← hx]
    exact (sq_lt_sq₀ B.ha.le (norm_nonneg _)).mpr hlo
  have hx₂ : u ^ 2 + d ^ 2 < s ^ 2 := by
    rw [← hx]
    exact (sq_lt_sq₀ (norm_nonneg _) (by linarith [B.ha])).mpr hhi
  have hy₁ : a ^ 2 < 1.48 ^ 2 + d ^ 2 := by nlinarith [B.ha148, B.ha, sq_nonneg d]
  have hy₂ : 1.48 ^ 2 + d ^ 2 < s ^ 2 := by
    have h : d ^ 2 ≤ a ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
    linarith [B.h148]
  have hb (t : ℝ) (ht : t ∈ uIcc 0 v) : a < ‖x + t • w - c‖ ∧ ‖x + t • w - c‖ < s := by
    rw [← sq_lt_sq₀ B.ha.le (norm_nonneg _),
      ← sq_lt_sq₀ (norm_nonneg _) (by linarith [B.ha] : 0 ≤ s), coordinate_sq hw]
    change a ^ 2 < (u + t) ^ 2 + d ^ 2 ∧ (u + t) ^ 2 + d ^ 2 < s ^ 2
    change 0 ≤ u at hre
    rcases mem_uIcc.mp ht with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;>
      unfold v at * <;> constructor <;> nlinarith
  have hd' (t : ℝ) (ht : t ∈ uIcc 0 v) : HasLinePatch F (x + t • w) :=
    P.patch _ (hb t ht).1 (hb t ht).2
  have hseg := extend_local_line P.closed P.empty isPreconnected_uIcc left_mem_uIcc hl hd'
  have he : c + w * ((1.48 : ℂ) + (d : ℂ) * I) = x + v • w := by
    have he₀ : (u : ℂ) + (d : ℂ) * I = (x - c) * conj w := re_add_im _
    have he₁ : w * conj w = 1 := by rw [mul_conj, normSq_eq_norm_sq, hw]; norm_num
    rw [real_smul, show (v : ℂ) = 1.48 - (u : ℂ) by unfold v; push_cast; ring]
    linear_combination w * he₀ + (x - c) * he₁
  dsimp only
  rw [he]
  refine ⟨mem_ball.mpr (by rw [dist_eq_norm]; exact (hb v right_mem_uIcc).2), ?_⟩
  have ht : Tendsto (fun t : ℝ ↦ v + t) (𝓝 0) (𝓝 v) := by
    simpa using (show Continuous (fun t : ℝ ↦ v + t) by fun_prop).tendsto 0
  filter_upwards [ht (mem_interior_iff_mem_nhds.mp (hseg right_mem_uIcc))] with t ht'
  simpa only [mem_preimage, add_smul, add_assoc] using ht'

private theorem Patches.rotate_power (P : Patches F n s a c)
    (hx : x ∈ F) (hc : x ∈ ball c s) (j : ℕ) :
    c + Letter.factor n .a ^ j * (x - c) ∈ F := by
  have hmap : MapsTo (rotation n c) (F ∩ ball c s) (F ∩ ball c s) :=
    fun _ hy ↦ ⟨P.rotate hy, by simpa [mem_ball] using hy.2⟩
  have h := (hmap.iterate j (show x ∈ F ∩ ball c s from ⟨hx, hc⟩)).1
  rwa [iterate_rotation] at h

private theorem Patches.rotate_line (P : Patches F n s a c)
    (hc : x ∈ ball c s) (hl : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ F) (j : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, c + Letter.factor n .a ^ j * (x - c) +
      t • (Letter.factor n .a ^ j * w) ∈ F := by
  have ht : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ ↦ x + t • w) by fun_prop).tendsto 0
  filter_upwards [ht (isOpen_ball.mem_nhds hc), hl] with t htc htl
  convert P.rotate_power htl htc j using 1
  rw [real_smul, real_smul]
  ring

private theorem no_inner (B : Bounds n s a K) (D : Bounds m s a K)
    (P : Patches F n s a c) (Q : Patches F m s a b) (hbc : ‖b - c‖ = 2)
    (hx : x ∈ F) (hlo : a < ‖x - c‖) (hhi : ‖x - c‖ ≤ K) : False := by
  have hs := hhi.trans_lt B.hKs
  obtain ⟨w, hw, hre, hl⟩ := orient hx (P.patch x hlo hs) c
  rcases lt_or_ge a |((x - c) * conj w).im| with hd | hd
  · refine P.no_middle B hs hw hl hd ?_
    exact (Complex.abs_im_le_norm _).trans (by rw [norm_mul, norm_conj, hw, mul_one]; exact hhi)
  obtain ⟨hc, hl'⟩ := continue_to_test P B hlo hs hw hre hd hl
  obtain ⟨j, -, hhi', hd', hd''⟩ := B.transfer hbc hw hd
  have hrot := P.rotate_line hc hl' j
  rw [add_sub_cancel_left, ← mul_assoc] at hrot
  exact Q.no_middle D hhi' (by rw [norm_mul, norm_pow, Letter.norm_factor, hw, one_pow, mul_one])
    hrot hd' hd''

/-- The two systems of local patches and turn invariance exclude the
frontier from either annulus. The orders at the two centres may differ. -/
theorem Patches.exclude (P : Patches F n s a c) (Q : Patches F m s a b)
    (B : Bounds n s a K) (D : Bounds m s a K) (hbc : ‖b - c‖ = 2)
    (hlo : a < ‖x - c‖) (hhi : ‖x - c‖ < s) : x ∉ F := by
  intro hx
  rcases le_or_gt ‖x - c‖ K with h | h
  · exact no_inner B D P Q hbc hx hlo h
  obtain ⟨j, hy, hy'⟩ := B.outer hbc h hhi.le
  exact no_inner D B Q P (by rwa [norm_sub_rev])
    (P.rotate_power hx (mem_ball.mpr (by rwa [dist_eq_norm])) j) hy hy'

end TDCSG.Supercritical.Annulus

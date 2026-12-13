/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# A uniform obstruction to opposite disk cuts

A triple admitting two opposite cuts by disks of radius `r` lies
in a strip of width at most the translation length and close to a
circle of radius `r`. In the limit this forces it onto both a line
and a circle, even when the original triple is collinear.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped ComplexConjugate

namespace TDCSG.Triple

/-- Every original site is inside the disk, and all shifted sites
lie strictly outside the same disk. -/
def Cut (r : ℝ) (X : Fin 3 → ℂ) (δ : ℂ) : Prop :=
  ∃ c : ℂ, ∀ i, ‖X i - c‖ ≤ r ∧ r < ‖X i + δ - c‖

private theorem bisector_lt {c d x y : ℂ} (hx : ‖x - c‖ < ‖x - d‖)
    (hy : ‖y - d‖ < ‖y - c‖) :
    (x * conj (d - c)).re < (y * conj (d - c)).re := by
  have h₁ := pow_lt_pow_left₀ hx (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  have h₂ := pow_lt_pow_left₀ hy (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    linarith [Complex.sq_norm_sub_sq_re z]
  simp only [hn, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im] at h₁ h₂ ⊢
  linarith

/-- A pair of opposite cuts puts the triple in a thin strip orthogonal
to the line joining the first centre to the shifted second centre. -/
private theorem cuts_strip {r : ℝ} {X : Fin 3 → ℂ} {δ : ℂ} (h : Cut r X δ)
    (h' : Cut r X (-δ)) :
    ∃ c w : ℂ, ‖w‖ = 1 ∧ (∀ i, ‖X i - c‖ ≤ r ∧ r < ‖X i + δ - c‖) ∧
      ∀ i j, (X i * conj w).re < ((X j + δ) * conj w).re := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  have hx (i) : ‖X i - c‖ < ‖X i - (d + δ)‖ := by
    rw [show X i - (d + δ) = X i + -δ - d by abel]
    exact (hc i).1.trans_lt (hd i).2
  have hy (j) : ‖X j + δ - (d + δ)‖ < ‖X j + δ - c‖ := by
    rw [add_sub_add_right_eq_sub]
    exact (hd j).1.trans_lt (hc j).2
  let u := d + δ - c
  have hu : u ≠ 0 := by
    intro he
    have hne := hx 0
    rw [sub_eq_zero.mp he] at hne
    exact lt_irrefl _ hne
  have hp := norm_pos_iff.mpr hu
  refine ⟨c, (‖u‖⁻¹ : ℝ) * u, ?_, hc, fun i j ↦ ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  have hr (x : ℂ) : (x * conj ((‖u‖⁻¹ : ℝ) * u)).re = ‖u‖⁻¹ * (x * conj u).re := by
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
  rw [hr, hr]
  exact mul_lt_mul_of_pos_left (bisector_lt (hx i) (hy j)) (inv_pos.mpr hp)

/-- A perpendicular coordinate and a radius leave at most two choices
for a point in the plane. -/
private theorem no_circle_line {r : ℝ} {X : Fin 3 → ℂ} (hX : Function.Injective X)
    {c w : ℂ} (hw : ‖w‖ = 1) (hc : ∀ i, ‖X i - c‖ = r)
    (hline : ∀ i j, (X i * conj w).re = (X j * conj w).re) : False := by
  let Y (i : Fin 3) := (X i - c) * conj w
  have hi : Function.Injective Y := by
    intro i j he
    exact hX (sub_left_inj.mp (mul_right_cancel₀
      (show conj w ≠ 0 by simpa using norm_ne_zero_iff.mp (hw ▸ one_ne_zero : ‖w‖ ≠ 0)) he))
  have hre (i j) : (Y i).re = (Y j).re := by
    simp only [Y, sub_mul, Complex.sub_re, hline i j]
  have hn (i) : ‖Y i‖ = r := by simp [Y, hc, hw]
  have hop {i j} (hij : i ≠ j) : (Y i).im = -(Y j).im := by
    have he : (Y i).im ^ 2 = (Y j).im ^ 2 := by
      rw [← Complex.sq_norm_sub_sq_re, ← Complex.sq_norm_sub_sq_re, hn, hn, hre i j]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left fun him ↦
      hij (hi (Complex.ext (hre i j) him))
  have h₁ := hop (by decide : (0 : Fin 3) ≠ 1)
  have h₂ := hop (by decide : (0 : Fin 3) ≠ 2)
  exact (by decide : (1 : Fin 3) ≠ 2)
    (hi (Complex.ext (hre 1 2) (neg_injective (h₁.symm.trans h₂))))

/-- Arbitrarily short opposite cuts would put the original triple
simultaneously on a circle and on a line. -/
theorem exists_no_opposite_cuts (r : ℝ) {X : Fin 3 → ℂ} (hX : Function.Injective X) :
    ∃ ε > (0 : ℝ), ∀ δ : ℂ, ‖δ‖ < ε → ¬ (Cut r X δ ∧ Cut r X (-δ)) := by
  by_contra! hn
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose δ hδ hcut hcut' using fun i ↦ hn (u i) (hu i)
  have ht : Tendsto δ atTop (𝓝 0) := squeeze_zero_norm (fun i ↦ (hδ i).le) hu'
  choose c w hw hc hb using fun i ↦ cuts_strip (hcut i) (hcut' i)
  let K := closedBall (X 0) r ×ˢ sphere (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall ..).prod (isCompact_sphere ..)
  have hm (n : ℕ) : (c n, w n) ∈ K := by
    exact ⟨by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact (hc n 0).1,
      by rw [mem_sphere, dist_zero_right]; exact hw n⟩
  obtain ⟨⟨a, b⟩, ⟨-, hb'⟩, f, hf, hlim⟩ := hK.tendsto_subseq hm
  have hc' : Tendsto (fun n ↦ c (f n)) atTop (𝓝 a) := hlim.fst_nhds
  have hw' : Tendsto (fun n ↦ w (f n)) atTop (𝓝 b) := hlim.snd_nhds
  have hδ' : Tendsto (fun n ↦ δ (f n)) atTop (𝓝 0) := ht.comp hf.tendsto_atTop
  have hconj := (Complex.continuous_conj.tendsto b).comp hw'
  have hle (i j) : (X i * conj b).re ≤ (X j * conj b).re := by
    have ht' := (Complex.continuous_re.tendsto _).comp
      ((hδ'.const_add (X j)).mul hconj)
    rw [add_zero] at ht'
    exact le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp
      (hconj.const_mul (X i))) ht' (Eventually.of_forall fun n ↦ (hb (f n) i j).le)
  refine no_circle_line (r := r) (c := a) (w := b) hX ?_ ?_
    (fun i j ↦ le_antisymm (hle i j) (hle j i))
  · simpa [mem_sphere] using hb'
  · intro i
    refine le_antisymm (le_of_tendsto (hc'.const_sub (X i)).norm
      (Eventually.of_forall fun n ↦ (hc (f n) i).1)) ?_
    have hs := ((hδ'.const_add (X i)).sub hc').norm
    rw [add_zero] at hs
    exact ge_of_tendsto hs (Eventually.of_forall fun n ↦ (hc (f n) i).2.le)

end TDCSG.Triple

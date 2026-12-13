/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SpinHeight
import TDCSG.CriticalRadius.RestrictedOrbit
import TDCSG.CriticalRadius.ShiftLines
import TDCSG.Family.SegmentLine

/-!
# Overlap of limiting frame endpoints

At a seed with collinear short shifts, two frame factors reaching the same limiting
endpoint agree up to sign if the endpoint has infinite strict orbit. Opposite factors
give two height relations whose sum determines the seed height.
-/

@[expose] public section

open Complex Metric Set TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R δ : ℝ} {p y V α β : ℂ}

/-- A frame factor admitting a limiting endpoint is an `n`th root of unity. -/
theorem pow_eq_one_of_mem_closure_frameEndpoints (hn : n ≠ 0)
    (hy : y ∈ closure (frameEndpoints n R p α)) : α ^ n = 1 := by
  obtain ⟨_, ha⟩ := Set.Nonempty.of_closure ⟨_, hy⟩
  exact pow_eq_one_of_mem_frameEndpoints hn ha

/-- In an algebraic direction containing all short shifts, the height of a limiting
endpoint in the rotated direction differs from the seed height by an algebraic number. -/
theorem isAlgebraic_im_sub_of_mem_closure_frameEndpoints
    (hn : n ≠ 0) (hVa : IsAlgebraic ℚ V) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n R p v → ‖v‖ < δ → (v / V).im = 0)
    (hy : y ∈ closure (frameEndpoints n R p α)) :
    IsAlgebraic ℚ ((y / (α * V)).im - (p / V).im) := by
  obtain ⟨a, ha, hya⟩ := Metric.mem_closure_iff.mp hy (δ / 2) (half_pos hδ)
  have hpow := pow_eq_one_of_mem_frameEndpoints hn ha
  have hα := norm_eq_one_of_pow_eq_one hpow hn
  have hsub : ball y (δ / 2) ∩ frameEndpoints n R p α ⊆
      {z : ℂ | (z / (α * V)).im = (a / (α * V)).im} := by
    rintro z ⟨hz, hz'⟩
    have hnorm : ‖(z - a) / α‖ < δ := by
      rw [norm_div, hα, div_one, ← dist_eq_norm]
      linarith only [dist_triangle z y a, mem_ball.mp hz, hya]
    have he := hdir _ (frameShift_of_mem_frameEndpoints hn ha hz') hnorm
    rwa [← div_mul_eq_div_div, sub_div, sub_im, sub_eq_zero] at he
  have hclosed : IsClosed {z : ℂ | (z / (α * V)).im = (a / (α * V)).im} :=
    isClosed_eq (by fun_prop) continuous_const
  have he : (y / (α * V)).im = (a / (α * V)).im := closure_minimal hsub hclosed
    (isOpen_ball.inter_closure ⟨mem_ball_self (half_pos hδ), hy⟩)
  have hb : IsAlgebraic ℚ (a - α * p) :=
    ((mem_frameEndpoints_iff_reachableFrame hn).mp ha).isAlgebraic_snd hn
  have hα₀ := norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
  rw [he, ← sub_im, ← mul_div_mul_left p V hα₀, ← sub_div, div_eq_mul_inv]
  exact isAlgebraic_im (hb.mul ((isAlgebraic_of_pow_eq_one hn hpow).mul hVa).inv)

/-- At a common limiting endpoint with infinite strict orbit, a short nonzero shift
pulls back through both frames. Collinearity forces the factors to agree up to sign. -/
theorem eq_or_eq_neg_of_frame_overlap_of_infinite_strictOrbit
    (hn : n ≠ 0) (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n R p v → ‖v‖ < δ → (v / V).im = 0)
    (ha : y ∈ closure (frameEndpoints n R p α))
    (hb : y ∈ closure (frameEndpoints n R p β)) (hstrict : (strictOrbit n R y).Infinite) :
    β = α ∨ β = -α := by
  obtain ⟨r, hr, u, hu, hu₀, huδ⟩ :=
    exists_nonzero_frameShift_norm_lt_of_infinite_strictOrbit hn hstrict hδ
  have hsq {γ : ℂ} (hγ : y ∈ closure (frameEndpoints n R p γ)) :
      (u / γ / V) ^ 2 = (‖u‖ ^ 2 : ℝ) := by
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hγ (R - r) (sub_pos.mpr hr)
    have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hz
    have hshift := hu.prepend hn hf (by rw [add_sub_cancel, dist_comm]; exact hd.le)
    have hnorm := norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_frameEndpoints hn hz) hn
    have him := hdir _ hshift (by rwa [norm_div, hnorm, div_one])
    have he := mul_conj (u / γ / V)
    rwa [conj_eq_iff_im.mpr him, ← pow_two, normSq_eq_norm_sq, norm_div, norm_div,
      hnorm, hV, div_one, div_one] at he
  have hinj : Function.Injective (fun γ : ℂ ↦ u / γ / V) := by
    intro γ η he
    have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
    apply inv_injective
    apply mul_left_cancel₀ hu₀
    simpa only [div_eq_mul_inv] using (div_left_inj₀ hV₀).mp he
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((hsq hb).trans (hsq ha).symm) with he | he
  · exact .inl (hinj he)
  · exact .inr (hinj (by simpa only [div_neg, neg_div] using he))

/-- Distinct factors at a common limiting endpoint with infinite strict orbit force
algebraicity of the critical radius when the infinite seed lacks independent short shifts. -/
theorem isAlgebraic_criticalRadius_of_frame_overlap_of_infinite_strictOrbit
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (hbase : ¬ HasSmallFrameBasis n (criticalRadius n) p)
    (ha : y ∈ closure (frameEndpoints n (criticalRadius n) p α))
    (hb : y ∈ closure (frameEndpoints n (criticalRadius n) p β)) (hab : α ≠ β)
    (hstrict : (strictOrbit n (criticalRadius n) y).Infinite) :
    IsAlgebraic ℚ (criticalRadius n) := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hp hbase
  have hneg := (eq_or_eq_neg_of_frame_overlap_of_infinite_strictOrbit
    hn hV hδ hdir ha hb hstrict).resolve_left hab.symm
  obtain ⟨hVa, hcrit⟩ := isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hp hV hδ hdir
  have h₁ := isAlgebraic_im_sub_of_mem_closure_frameEndpoints hn hVa hδ hdir ha
  have h₂ := isAlgebraic_im_sub_of_mem_closure_frameEndpoints hn hVa hδ hdir hb
  rw [hneg, neg_mul, div_neg, neg_im] at h₂
  apply hcrit.mpr
  convert (h₁.add h₂).neg.mul (isAlgebraic_natCast 2).inv using 1
  norm_num
  ring

end TDCSG.Family

end

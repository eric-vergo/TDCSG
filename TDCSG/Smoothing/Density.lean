/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.Propagation

import Mathlib.Topology.DerivedSet

/-!
# Density from bounded accumulation

At a noncentral accumulation point, one center sees nearby distinct radii.
An irrational limiting turn gives a full circle immediately. For a rational
limiting turn, multiples of small nonzero differences of turns approximate
all rotations of the limit point.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

namespace TDCSG.Smoothing

theorem continuous_twist {f : ℝ → ℝ} (hf : Continuous f) (c : ℂ) : Continuous (twist c f) :=
  continuous_const.add ((continuous_phase.comp (hf.comp
    (continuous_id.sub continuous_const).norm)).mul (continuous_id.sub continuous_const))

private theorem twist_ne_self_of_smallTurns {c z : ℂ} {f : ℝ → ℝ} (hf : SmallTurns f)
    (hz : z ≠ c) : twist c f z ≠ z := by
  intro he
  have hmul : phase (f ‖z - c‖) * (z - c) = 1 * (z - c) := by
    rw [twist] at he
    linear_combination he
  have hphase := (mul_left_inj' (sub_ne_zero.mpr hz)).mp hmul
  obtain ⟨hpos, hlt⟩ := hf _ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  have hle := one_le_abs_of_phase_eq_one (abs_pos.mp hpos) hphase
  linarith

private theorem twist_ne_center {c z : ℂ} {f : ℝ → ℝ} (hz : z ≠ c) : twist c f z ≠ c := by
  intro h
  have he := norm_twist_sub c f z
  rw [h, sub_self, norm_zero] at he
  exact hz (sub_eq_zero.mp (norm_eq_zero.mp he.symm))

private theorem accPt_off_centers {f g : ℝ → ℝ} {K : Set ℂ}
    (hcf : Continuous f) (hcg : Continuous g) (hf : SmallTurns f) (hg : SmallTurns g)
    (hF : Forward f g K) (h : ¬ FiniteOnBalls K) :
    ∃ p : ℂ, p ≠ 0 ∧ p ≠ 1 ∧ AccPt p (𝓟 K) := by
  simp only [FiniteOnBalls, not_forall] at h
  obtain ⟨c, R, hnot⟩ := h
  have hInf : {z ∈ K | ‖z - c‖ ≤ R}.Infinite := hnot
  obtain ⟨p, -, hp⟩ := hInf.exists_accPt_of_subset_isCompact (isCompact_closedBall c R) (by
    intro z hz
    simpa [dist_eq_norm] using hz.2)
  have hacc : AccPt p (𝓟 K) := hp.mono (principal_mono.mpr fun _ hz ↦ hz.1)
  have hmap {c : ℂ} {f : ℝ → ℝ} (hc : Continuous f) (hm : MapsTo (twist c f) K K) :
      AccPt (twist c f p) (𝓟 K) :=
    (hacc.map (continuous_twist hc c).continuousAt (twist_injective c f)).mono (by
      rw [map_principal]
      exact principal_mono.mpr hm.image_subset)
  rcases eq_or_ne p 0 with rfl | hp₀
  · exact ⟨twist 1 g 0, twist_ne_self_of_smallTurns hg zero_ne_one, twist_ne_center zero_ne_one,
      hmap hcg hF.2⟩
  rcases eq_or_ne p 1 with rfl | hp₁
  · exact ⟨twist 0 f 1, twist_ne_center one_ne_zero, twist_ne_self_of_smallTurns hf one_ne_zero,
      hmap hcf hF.1⟩
  exact ⟨p, hp₀, hp₁, hacc⟩

private theorem distinct_radii_of_accPt {K : Set ℂ} {p : ℂ} (hp : AccPt p (𝓟 K)) :
    p ∈ closure {z ∈ K | ‖z - 0‖ ≠ ‖p - 0‖} ∨
      p ∈ closure {z ∈ K | ‖z - 1‖ ≠ ‖p - 1‖} := by
  let A := (sphere 0 ‖p - 0‖ ∩ sphere 1 ‖p - 1‖) \ {p}
  have hfin : A.Finite := (sphere_inter_sphere_finite zero_ne_one _ _).sdiff
  have hA : ∀ᶠ z in 𝓝 p, z ∉ A := hfin.isClosed.isOpen_compl.mem_nhds (by simp [A])
  have hnear := (accPt_iff_frequently.mp hp).and_eventually hA
  have hsplit : ∃ᶠ z in 𝓝 p, (z ∈ K ∧ ‖z - 0‖ ≠ ‖p - 0‖) ∨
      (z ∈ K ∧ ‖z - 1‖ ≠ ‖p - 1‖) := by
    refine hnear.mono fun z ⟨⟨hzp, hzK⟩, hzA⟩ ↦ ?_
    by_cases h₀ : ‖z - 0‖ = ‖p - 0‖
    · refine Or.inr ⟨hzK, fun h₁ ↦ hzA ?_⟩
      exact ⟨⟨by simpa only [mem_sphere, dist_eq_norm] using h₀,
        by simpa only [mem_sphere, dist_eq_norm] using h₁⟩, by simpa using hzp⟩
    · exact Or.inl ⟨hzK, h₀⟩
  simpa only [mem_closure_iff_frequently, mem_ofPred_eq, frequently_or_distrib] using hsplit

private theorem abs_floor_mul_sub_le {d t : ℝ} (hd : d ≠ 0) :
    |(⌊t / d⌋ : ℤ) * d - t| ≤ |d| := by
  have he : (⌊t / d⌋ : ℤ) * d - t = ((⌊t / d⌋ : ℤ) - t / d) * d := by
    rw [sub_mul, div_mul_cancel₀ t hd]
  have h₀ := Int.floor_le (t / d)
  have h₁ := Int.lt_floor_add_one (t / d)
  rw [he, abs_mul]
  calc
    _ ≤ 1 * |d| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg d)
    _ = |d| := one_mul _

private theorem sphere_subset_of_accumulating_radii {p c : ℂ} {f : ℝ → ℝ} {K : Set ℂ}
    (hK : IsClosed K) (hF : MapsTo (twist c f) K K) (hcf : Continuous f) (hf : InjOn f (Ioi 0))
    (hp : p ≠ c) (hnear : p ∈ closure {z ∈ K | ‖z - c‖ ≠ ‖p - c‖}) :
    sphere c ‖p - c‖ ⊆ K := by
  have hsub : {z ∈ K | ‖z - c‖ ≠ ‖p - c‖} ⊆ K := fun _ hz ↦ hz.1
  have hpK : p ∈ K := closure_minimal hsub hK hnear
  by_cases hi : Irrational (f ‖p - c‖)
  · exact sphere_subset_of_irrational_turn hK hF hpK hi
  obtain ⟨q, hq⟩ := not_not.mp hi
  let A := {z ∈ K | ‖z - c‖ ≠ ‖p - c‖}
  let l := 𝓝[A] p
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hnear
  have hstay : ∀ᶠ z in l, z ∈ A := self_mem_nhdsWithin
  have hrad : Tendsto (fun z : ℂ ↦ ‖z - c‖) l (𝓝 ‖p - c‖) :=
    (continuous_id.sub continuous_const).norm.continuousAt.continuousWithinAt
  have hpos : 0 < ‖p - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hqden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hperiod : (q.den : ℝ) * f ‖p - c‖ = (q.num : ℝ) := by
    rw [← hq, Rat.cast_def, mul_comm (q.den : ℝ), div_mul_cancel₀ _ hqden]
  let δ (z : ℂ) := (q.den : ℝ) * (f ‖z - c‖ - f ‖p - c‖)
  have hδ : Tendsto δ l (𝓝 0) := by
    simpa only [δ, Function.comp_apply, sub_self, mul_zero] using
      ((hcf.continuousAt.tendsto.comp hrad).sub_const (f ‖p - c‖)).const_mul (q.den : ℝ)
  have hδnz : ∀ᶠ z in l, δ z ≠ 0 := by
    filter_upwards [hstay, hrad.eventually (Ioi_mem_nhds hpos)] with z hz hzpos
    exact mul_ne_zero hqden (sub_ne_zero.mpr (fun he ↦ hz.2 (hf hzpos hpos he)))
  intro w hw
  obtain ⟨u, rfl⟩ := exists_rotation_eq_of_norm_sub_eq (by simpa [dist_eq_norm] using hw)
  obtain ⟨t, ht⟩ := exists_phase_eq u
  let m (z : ℂ) : ℤ := ⌊t / δ z⌋
  have hm : Tendsto (fun z ↦ (m z : ℝ) * δ z) l (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (g := fun z ↦ |δ z|) (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
    · exact hδnz.mono (fun z hz ↦ by simpa [m, Real.dist_eq] using abs_floor_mul_sub_le (t := t) hz)
    · simpa only [abs_zero] using hδ.abs
  have hlim : Tendsto (fun z ↦ c + phase ((m z : ℝ) * δ z) * (z - c)) l
      (𝓝 (rotation c u p)) := by
    simpa only [rotation, ht, Function.comp_apply, id_eq] using tendsto_const_nhds.add
      ((continuous_phase.continuousAt.tendsto.comp hm).mul
        ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const c))
  refine hK.mem_of_tendsto hlim (hstay.mono fun z hz ↦ ?_)
  have he : ((m z * q.den : ℤ) : ℝ) * f ‖z - c‖ = (m z : ℝ) * δ z + (m z * q.num : ℤ) := by
    push_cast
    calc
      _ = (m z : ℝ) * δ z + (m z : ℝ) * ((q.den : ℝ) * f ‖p - c‖) := by dsimp [δ]; ring
      _ = _ := by rw [hperiod]
  have he' : phase ((m z * q.num : ℤ) : ℝ) = 1 := phase_eq_one_iff.mpr ⟨_, rfl⟩
  simpa only [he, phase_add, he', mul_one] using int_turn_mem hK hF hz.1 (m z * q.den)

/-- A forward-invariant set with a bounded infinite portion is dense. -/
theorem dense_of_not_finiteOnBalls {f g : ℝ → ℝ} {S : Set ℂ} (hcf : Continuous f)
    (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g) (hF : Forward f g S) (hS : ¬ FiniteOnBalls S) :
    Dense S := by
  have hK : Forward f g (closure S) :=
    ⟨hF.1.closure (continuous_twist hcf 0), hF.2.closure (continuous_twist hcg 1)⟩
  have hK' : ¬ FiniteOnBalls (closure S) := fun h ↦ hS fun c R ↦
    (h c R).subset fun _ hz ↦ ⟨subset_closure hz.1, hz.2⟩
  obtain ⟨p, hp₀, hp₁, hp⟩ := accPt_off_centers hcf hcg hf hg hK hK'
  apply dense_iff_closure_eq.mpr
  rcases distinct_radii_of_accPt hp with h | h
  · exact eq_univ_of_sphere_subset hif hig isClosed_closure hK
      (norm_pos_iff.mpr (sub_ne_zero.mpr hp₀))
      (sphere_subset_of_accumulating_radii isClosed_closure hK.1 hcf hif hp₀ h)
  · exact eq_univ_of_sphere_subset hif hig isClosed_closure hK
      (norm_pos_iff.mpr (sub_ne_zero.mpr hp₁))
      (sphere_subset_of_accumulating_radii isClosed_closure hK.2 hcg hig hp₁ h)

end TDCSG.Smoothing

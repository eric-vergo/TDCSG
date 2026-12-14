/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Circle

/-!
# Common powers on arcs

Each sufficiently large power of one twist realizes a prescribed phase somewhere
on an arbitrarily small arc of a circle with a different center. The threshold
may depend on the arc. Finitely many such constraints share a common exponent.
-/

@[expose] public section

open Set Metric Filter

namespace TDCSG.Smoothing

variable {x z c : ℂ} {f : ℝ → ℝ} {r ε : ℝ}

private theorem eventually_phase_interval {a b : ℝ} (hab : a < b) (u : Circle) :
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Icc a b, phase (n * t) = u := by
  obtain ⟨θ, hθ⟩ := exists_phase_eq u
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1 / (b - a)))] with n hn
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hgap := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  let k := ⌈n * a - θ⌉
  refine ⟨(θ + k) / n, ⟨(le_div_iff₀ hn').mpr ?_, (div_le_iff₀ hn').mpr ?_⟩, ?_⟩
  · dsimp [k]
    linarith [Int.le_ceil (n * a - θ)]
  · dsimp [k]
    linarith [Int.ceil_lt_add_one (n * a - θ)]
  · rw [mul_div_cancel₀ _ hn'.ne', phase_add, phase_eq_one_iff.mpr ⟨k, rfl⟩, mul_one, hθ]

private theorem exists_interval_turns_on_arc (hxc : x ≠ c) (hr : 0 < r)
    (hz : z ∈ sphere x r) (hε : 0 < ε) (hcf : Continuous f) (hif : InjOn f (Ioi 0)) :
    ∃ a b : ℝ, a < b ∧
      Icc a b ⊆ (fun w ↦ f ‖w - c‖) '' (sphere x r ∩ ball z ε) := by
  let p (t : ℝ) := x + phase t * (z - x)
  have hp : Continuous p := continuous_const.add (continuous_phase.mul continuous_const)
  have h₀ : p 0 = z := by simp [p]
  have hnorm : ‖z - x‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := 0)) ε hε
  obtain ⟨d, hd₀, hds⟩ := exists_between (lt_min hδ zero_lt_one)
  let A := p '' Icc 0 d
  have hA : A ⊆ sphere x r ∩ ball z ε := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨by simp [p, hnorm], ?_⟩
    rw [mem_ball, ← h₀]
    exact hd (by simpa [Real.dist_eq, abs_of_nonneg ht.1] using ht.2.trans_lt (lt_min_iff.mp hds).1)
  have hinj : InjOn p (Icc 0 d) := by
    intro s hs t ht he
    have hne : z - x ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hr)
    have he' : phase s = phase t := mul_right_cancel₀ hne (add_left_cancel he)
    have hone : phase (s - t) = 1 := by
      apply mul_right_cancel₀ (norm_ne_zero_iff.mp (by simp : ‖phase t‖ ≠ 0))
      rw [← phase_add, sub_add_cancel, one_mul, he']
    by_contra hst
    have hb : |s - t| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, (lt_min_iff.mp hds).2]
    exact hb.not_ge (one_le_abs_of_phase_eq_one (sub_ne_zero.mpr hst) hone)
  have hInf : A.Infinite := (Icc_infinite hd₀).image hinj
  obtain ⟨v, hv, hvc⟩ := hInf.exists_notMem_finite (finite_singleton c)
  obtain ⟨w, hw, hwc⟩ := hInf.exists_notMem_finite
    ((sphere_inter_sphere_finite hxc r ‖v - c‖).insert c)
  have hne : f ‖w - c‖ ≠ f ‖v - c‖ := by
    intro he
    apply hwc
    have hw' : w ≠ c := fun h ↦ hwc (Or.inl h)
    exact Or.inr ⟨(hA hw).1, by rw [mem_sphere, dist_eq_norm]
                                exact hif (norm_sub_pos_iff.mpr hw')
                                  (norm_sub_pos_iff.mpr hvc) he⟩
  have hconn : IsPreconnected A := isPreconnected_Icc.image _ hp.continuousOn
  have hc : Continuous (fun w : ℂ ↦ f ‖w - c‖) :=
    hcf.comp (continuous_id.sub continuous_const).norm
  rcases hne.lt_or_gt with h | h
  · exact ⟨_, _, h, (hconn.intermediate_value hw hv hc.continuousOn).trans (image_mono hA)⟩
  · exact ⟨_, _, h, (hconn.intermediate_value hv hw hc.continuousOn).trans (image_mono hA)⟩

/-- Every sufficiently large exponent realizes the requested phase on a given arc.
The point at the middle of the arc may be the twist center. -/
theorem eventually_phase_on_arc (hxc : x ≠ c) (hr : 0 < r) (hz : z ∈ sphere x r)
    (hε : 0 < ε) (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (u : Circle) :
    ∀ᶠ n : ℕ in atTop, ∃ w ∈ sphere x r, dist w z < ε ∧ phase (n * f ‖w - c‖) = u := by
  obtain ⟨a, b, hab, hs⟩ := exists_interval_turns_on_arc hxc hr hz hε hcf hif
  filter_upwards [eventually_phase_interval hab u] with n hn
  obtain ⟨t, ht, he⟩ := hn
  obtain ⟨w, hw, rfl⟩ := hs ht
  exact ⟨w, hw.1, hw.2, he⟩

/-- Powers of a twist approximate every point on a rotated circle, including
the concentric case where the circle is unchanged. -/
theorem eventually_iterate_twist_sphere (hr : 0 < r) (hε : 0 < ε)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) {u : Circle}
    (hz : z ∈ sphere (rotation c u x) r) :
    ∀ᶠ n : ℕ in atTop, ∃ w ∈ sphere x r, dist ((twist c f)^[n] w) z < ε := by
  by_cases hxc : x = c
  · subst x
    have hzc : z ∈ sphere c r := by simpa [rotation] using hz
    filter_upwards with n
    refine ⟨(twist c (-f))^[n] z, ?_, ?_⟩
    · exact (show MapsTo (twist c (-f)) (sphere c r) (sphere c r) from
        fun w hw ↦ by simpa [mem_sphere, dist_eq_norm] using hw).iterate n hzc
    · have hl : Function.LeftInverse (twist c f) (twist c (-f)) := by
        simpa [Function.LeftInverse] using twist_neg_twist c (-f)
      rw [hl.iterate n z, dist_self]
      exact hε
  have hiso (a b : ℂ) : dist (rotation c u a) (rotation c u b) = dist a b := by
    have he : rotation c u a - rotation c u b = (u : ℂ) * (a - b) := by
      unfold rotation
      ring
    simp [dist_eq_norm, he]
  let y := rotation c u⁻¹ z
  have hy : rotation c u y = z := by simp [y, ← rotation_mul]
  have hys : y ∈ sphere x r := by rw [mem_sphere, ← hiso, hy]; exact hz
  filter_upwards [eventually_phase_on_arc hxc hr hys hε hcf hif u] with n hn
  obtain ⟨w, hw, hwε, he⟩ := hn
  refine ⟨w, hw, ?_⟩
  rw [iterate_twist, he, ← rotation, ← hy, hiso]
  exact hwε

end TDCSG.Smoothing

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CensoredSweepOrbit
public import TDCSG.Walls.TriangleUniformDependent
import all TDCSG.Walls.GoldenPairOrbit

/-! # Two displacement tests in one censored fivefold orbit -/

@[expose] public noncomputable section

open Set Metric Filter TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.TriangleFilter TDCSG.Walls.TriangleUniform
open scoped goldenRatio Topology

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {r ρ : ℝ} {x a : ℂ} {D S : Set ℂ}

private theorem golden_address {d : ℂ} (hd : d ≠ 0) :
    Function.Injective (address d (d * φ)) := by
  intro i j h
  simp only [address, zsmul_eq_mul] at h
  have he : (i.1 : ℂ) + i.2 * (φ : ℂ) = j.1 + j.2 * (φ : ℂ) := by
    apply mul_left_cancel₀ hd
    linear_combination h
  have hr : (i.1 : ℝ) + i.2 * φ = j.1 + j.2 * φ := by exact_mod_cast he
  have h₂ : i.2 = j.2 := by
    by_contra hn
    apply Real.goldenRatio_irrational.ne_rat (((j.1 : ℚ) - i.1) / (i.2 - j.2))
    push_cast
    rw [eq_div_iff (sub_ne_zero.mpr (Int.cast_injective.ne hn))]
    linarith
  rw [h₂] at hr
  exact Prod.ext (Int.cast_injective (add_right_cancel hr)) h₂

/-- The golden pair admits a single constant even across scales and directions.
For the doubled pair, even restricting the weights to strict triangles fails. -/
theorem golden_estimates :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℂ, d ≠ 0 →
      Quadratic d (d * φ) K ∧ ¬ ∃ C : ℝ, 0 < C ∧ StrictQuadratic d (d * 2) C := by
  obtain ⟨K, hk, hi⟩ := independent
  refine ⟨K, hk, fun d hd ↦ ⟨hi (golden_address hd), ?_⟩⟩
  rw [strict_quadratic_iff]
  intro h
  exact (by decide : ((2, 0) : Index) ≠ (0, 1)) (h (by norm_num [address, zsmul_eq_mul]; ring))

theorem not_carries_on_line (l : ℂ × ℂ) (hs : S ⊆ realAffineLine l) {k : ℕ} (hk : 2 ≤ k) :
    ¬ Carries S k := by
  intro h
  have he := h.offLine hk l
  rw [sdiff_eq_empty.mpr hs, encard_empty, ← Nat.cast_zero (R := ℕ∞)] at he
  have := ENat.natCast_le_natCast.mp he
  omega

private theorem small_label {t : ℝ} (ht : t ∈ ({1, φ, 2} : Set ℝ)) :
    ∃ b : Label, ‖internal b‖ ≤ 15 ∧ Label.proj b = (t : ℂ) := by
  have hb : ‖internal (basis 0)‖ = 1 := by simp [internal_basis]
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨basis 0, by linarith, by simp⟩
  · refine ⟨basis 0 + goldenStep (basis 0), ?_, ?_⟩
    · rw [internal_add]
      exact (norm_add_le ..).trans (by rw [norm_internal_goldenStep, hb]; linarith
        [Real.goldenRatio_lt_two])
    · simp [proj_goldenStep]
  · refine ⟨basis 0 + basis 0, ?_, ?_⟩
    · rw [internal_add]
      exact (norm_add_le ..).trans (by linarith)
    · norm_num

private theorem along_chord (a : ℂ) (k : ℕ) (t : ℝ) :
    a + chordScale k * (t : ℂ) ∈ realAffineLine (a, chordScale 0) := by
  refine ⟨(φ - 1) ^ k * t, ?_⟩
  simp only [chordScale, pow_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem chord_limit (a : ℂ) (t : ℝ) :
    Tendsto (fun k ↦ a + chordScale k * (t : ℂ)) atTop (𝓝 a) := by
  simpa only [zero_mul, add_zero] using
    (tendsto_const_nhds (x := a)).add (tendsto_chordScale.mul_const (t : ℂ))

private theorem infinite_section (h : ∀ᶠ k in atTop, a + chordScale k * ((1 : ℝ) : ℂ) ∈ S) :
    S.Infinite := by
  intro hf
  have hc : IsClosed (S \ {a}) := hf.sdiff.isClosed
  have ha : a ∈ (S \ {a})ᶜ := by simp
  obtain ⟨k, hk, hm⟩ := (h.and ((chord_limit a 1).eventually
    (hc.isOpen_compl.eventually_mem ha))).exists
  exact hm ⟨hk, by simpa using chordScale_ne_zero k⟩

/-- Every retained central crop has an infinite line section with both tests at
all sufficiently deep scales. The depth bound from the chosen anchor is uniform
in the seed, crop and censor. Only the displayed endpoints must survive deletion. -/
theorem golden_section (hr : criticalRadius 5 < r) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {x : ℂ}, (orbit 5 5 r r x).Infinite →
      ∀ {ρ : ℝ}, 0 < ρ → ∀ {D : Set ℂ}, IsNowhereDense D →
      let S := (orbit 5 5 r r x ∩ ball 0 ρ) \ D
      ∃ a ∈ S, let L := realAffineLine (a, chordScale 0)
        (S ∩ L).Infinite ∧ (∀ k ≥ 2, ¬ Carries (S ∩ L) k) ∧
        ∀ᶠ k : ℕ in atTop, ∀ t ∈ ({1, φ, 2} : Set ℝ),
          a + chordScale k * (t : ℂ) ∈ S ∩ L ∧
          ∃ w : List Letter, w.length ≤ ⌈A * φ ^ k⌉₊ ∧
            applyWord 5 r w a = a + chordScale k * (t : ℂ) := by
  let b := (r - criticalRadius 5) / 4
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨σ, hs, hs'⟩ := exists_between
    (show 2 * b < r - b - criticalRadius 5 by unfold b; linarith)
  obtain ⟨A, hA, hit⟩ := GoldenPair.replay hb.le hs hs'
  refine ⟨A, hA, ?_⟩
  intro x hi ρ hρ D hd S
  obtain ⟨a, ⟨ha, hmem⟩, had⟩ :=
    ((five_crop_iff hr (lt_min hρ hb) hd.closure).mpr hi).infinite.nonempty
  rw [mem_ball, dist_zero_right, lt_min_iff] at hmem
  have hu : a ∈ ball (0 : ℂ) ρ ∩ (closure D)ᶜ :=
    ⟨by simpa [mem_ball] using hmem.1, had⟩
  refine ⟨a, ⟨⟨ha, hu.1⟩, fun h ↦ had (subset_closure h)⟩, ?_⟩
  intro L
  suffices he : ∀ᶠ k : ℕ in atTop, ∀ t ∈ ({1, φ, 2} : Set ℝ),
      a + chordScale k * (t : ℂ) ∈ S ∩ L ∧
      ∃ w : List Letter, w.length ≤ ⌈A * φ ^ k⌉₊ ∧
        applyWord 5 r w a = a + chordScale k * (t : ℂ) from
    ⟨infinite_section (a := a) (he.mono fun _ h ↦ (h 1 (by simp)).1),
      fun _ hk ↦ not_carries_on_line _ inter_subset_right hk, he⟩
  refine (eventually_all_finite (show ({1, φ, 2} : Set ℝ).Finite by simp)).mpr fun t ht ↦ ?_
  obtain ⟨v, hv, hp⟩ := small_label ht
  have hm := (chord_limit a t).eventually
    ((isOpen_ball.inter isClosed_closure.isOpen_compl).eventually_mem hu)
  have hn := (tendsto_chordScale.norm.mul_const ‖(t : ℂ)‖).eventually_lt_const
    (show ‖(0 : ℂ)‖ * ‖(t : ℂ)‖ < σ - 2 * b by simpa using sub_pos.mpr hs)
  filter_upwards [hm, hn] with k hk hn
  obtain ⟨w, hw, he⟩ := hit _ k (Nat.le_ceil _) a hmem.2.le 0 v hv (t : ℂ)
    (by linarith) (by simp [hp])
  have hw' := applyWord_mem_orbit w ha
  rw [he] at hw'
  exact ⟨⟨⟨⟨hw', hk.1⟩, fun h ↦ hk.2 (subset_closure h)⟩, along_chord a k t⟩, w, hw, he⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

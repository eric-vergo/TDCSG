/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalOrbit
public import TDCSG.CriticalRadius.PlaneReturnMotion
import TDCSG.CriticalRadius.PositiveReturns

/-!
# Positive word returns on a disk

Translating words whose moves increase a common additive function produce infinite orbits
when the words return every point of a disk to that disk. A critical return cover into a
smaller concentric disk forces the algebraicity of the critical radius.
-/

@[expose] public section

open Metric

namespace TDCSG.CriticalRadius

/-- Every seed in a disk with positive word returns to that disk has an infinite orbit. -/
theorem infinite_orbit_of_positive_word_disk_returns {ι : Type*} {n : ℕ}
    {word : ι → List Letter} {d : ι → ℂ} (h : ℂ →+ ℝ) (hpos : ∀ i, 0 < h (d i))
    {p : ℂ} {b r : ℝ} (hglob : ∀ i z, globalWord n (word i) z = z + d i)
    (hcover : ∀ z ∈ closedBall p b, ∃ i, WordValid n r (word i) z z ∧
      z + d i ∈ closedBall p b) {x : ℂ} (hx : x ∈ closedBall p b) :
    (orbit n n r r x).Infinite := by
  refine infinite_orbit_of_increasing_orbit_returns hx Function.injective_id h fun z hz ↦ ?_
  obtain ⟨i, hvalid, hret⟩ := hcover z hz
  refine ⟨z + d i, hret, ?_, ?_⟩
  · exact (map_add h z (d i)).symm ▸ lt_add_of_pos_right (h z) (hpos i)
  · rw [← hglob i z, ← IntervalWalk.applyWord_eq_globalWord_of_valid hvalid]
    exact applyWord_mem_orbit (word i) (mem_orbit_self n n r r z)

/-- Positive translating words that cover a disk and return to a smaller concentric
disk at the critical radius force that radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_positive_word_disk_returns {ι : Type*} [Finite ι]
    {n : ℕ} (hn : n ≠ 0) {word : ι → List Letter} {d : ι → ℂ}
    (h : ℂ →+ ℝ) (hpos : ∀ i, 0 < h (d i)) {p : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hglob : ∀ i z, globalWord n (word i) z = z + d i)
    (hcover : ∀ z ∈ closedBall p b, ∃ i,
      WordValid n (criticalRadius n) (word i) z z ∧ z + d i ∈ closedBall p a) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  choose F hF htest using fun i ↦ IntervalWalk.exists_word_support hn (word i)
  have htests (z : ℂ) (hz : z ∈ closedBall p b) :
      ∃ i, (∀ c ∈ F i, dist z c ≤ criticalRadius n) ∧ z + d i ∈ closedBall p a := by
    obtain ⟨i, hvalid, hret⟩ := hcover z hz
    exact ⟨i, ((htest i _ z z).1 hvalid).1, hret⟩
  obtain ⟨s, hs, R, -, hR, hsmall⟩ := exists_lt_radius_of_disk_return_cover hr hF ha hab htests
  have hwords (z : ℂ) (hz : z ∈ closedBall p R) :
      ∃ i, WordValid n s (word i) z z ∧ z + d i ∈ closedBall p R := by
    obtain ⟨i, hi, hret⟩ := hsmall z hz
    exact ⟨i, (htest i s z z).2 ⟨hi, hi⟩, hret⟩
  have hinf := infinite_orbit_of_positive_word_disk_returns h hpos hglob hwords
    (mem_closedBall_self hR.le)
  exact hs.not_ge (criticalRadius_le (infinite_GG_of_infinite_orbit hinf))

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PlaneReturns
public import TDCSG.Family.InfiniteIsolation
import TDCSG.Family.WordIsolation

/-!
# Finite isolation from positive disk returns

At the critical radius, a finite family of positive returns from a disk into a smaller
concentric disk has a seed whose active words isolate it by finitely many disk tests.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Family

open CriticalRadius

/-- A seed can be moved an arbitrarily small distance outside every disk that contains a
given distinct point and has the seed on its boundary. -/
theorem exists_nearby_away_from_common_contacts {x z : ℂ} (hne : z ≠ x)
    {r ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ ball x ε, ∀ c : ℂ, dist x c = r → dist z c ≤ r → r < dist w c := by
  let t := ε / (‖x - z‖ + 1)
  have hden : 0 < ‖x - z‖ + 1 := by positivity
  have ht : 0 < t := div_pos hε hden
  have hεt : t * (‖x - z‖ + 1) = ε := div_mul_cancel₀ _ hden.ne'
  let w := x + t • (x - z)
  have hw : w ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm, show w - x = t • (x - z) by simp [w],
      norm_smul, Real.norm_of_nonneg ht.le]
    linarith only [ht, show t * ‖x - z‖ + t = ε by simpa only [mul_add, mul_one] using hεt]
  have htadd : 0 < 1 + t := by linarith only [ht]
  have hsum : t • z + w = (1 + t) • x := by
    dsimp only [w]
    rw [add_smul, one_smul, smul_sub]
    abel
  have hxseg : x ∈ openSegment ℝ z w := by
    refine ⟨t / (1 + t), 1 / (1 + t), div_pos ht htadd, div_pos one_pos htadd, ?_, ?_⟩
    · rw [← add_div, add_comm t 1, div_self htadd.ne']
    · rw [div_eq_inv_mul, one_div, ← smul_smul, ← smul_add, hsum, smul_smul,
        inv_mul_cancel₀ htadd.ne', one_smul]
  have hzw : z ≠ w := by
    intro heq
    have hdiff : w - z = (1 + t) • (x - z) := by
      dsimp only [w]
      rw [add_smul, one_smul]
      abel
    rw [← heq, sub_self] at hdiff
    exact smul_ne_zero htadd.ne' (sub_ne_zero.2 hne.symm) hdiff.symm
  refine ⟨w, hw, fun c hcx hcz ↦ ?_⟩
  by_contra! hcw
  have hxball := (strictConvex_closedBall ℝ c r).openSegment_subset
    (mem_closedBall.2 hcz) (mem_closedBall.2 hcw) hzw hxseg
  rw [interior_closedBall' c r] at hxball
  exact (mem_ball.1 hxball).ne hcx

/-- Positive translating words that cover a disk and return into a smaller concentric disk
at the critical radius give a finitely isolated seed in that disk with an infinite orbit. -/
theorem exists_finitelyIsolated_and_infinite_orbit_of_positive_word_disk_returns
    {ι : Type*} [Finite ι] {n : ℕ} (hn : n ≠ 0) {word : ι → List Letter} {d : ι → ℂ}
    (h : ℂ →+ ℝ) (hpos : ∀ i, 0 < h (d i)) {p : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hglob : ∀ i z, globalWord n (word i) z = z + d i)
    (hcover : ∀ z ∈ closedBall p b, ∃ i,
      WordValid n (criticalRadius n) (word i) z z ∧ z + d i ∈ closedBall p a) :
    ∃ x ∈ closedBall p b, FinitelyIsolated n (criticalRadius n) x ∧
      (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite := by
  classical
  let := Fintype.ofFinite ι
  let r := criticalRadius n
  choose F _ htest using fun i ↦ IntervalWalk.exists_word_support hn (word i)
  have htests (z : ℂ) (hz : z ∈ closedBall p b) :
      ∃ i, (∀ c ∈ F i, dist z c ≤ r) ∧ z + d i ∈ closedBall p a := by
    obtain ⟨i, hvalid, hret⟩ := hcover z hz
    exact ⟨i, ((htest i r z z).1 hvalid).1, hret⟩
  have hbad : ∃ x ∈ closedBall p b, ∃ ε > 0, ¬ ∃ w ∈ ball x ε, ∀ i,
      (∀ c ∈ F i, dist x c ≤ r) → ∀ c ∈ F i, dist x c = r → r < dist w c := by
    by_contra! havoid
    obtain ⟨s, hs, R, -, hR, hsmall⟩ :=
      exists_lt_radius_of_disk_return_cover_of_avoiding_contacts ha hab havoid htests
    have hwords (z : ℂ) (hz : z ∈ closedBall p R) :
        ∃ i, WordValid n s (word i) z z ∧ z + d i ∈ closedBall p R := by
      obtain ⟨i, hi, hret⟩ := hsmall z hz
      exact ⟨i, (htest i s z z).2 ⟨hi, hi⟩, hret⟩
    have hinf := infinite_orbit_of_positive_word_disk_returns h hpos hglob hwords
      (mem_closedBall_self hR.le)
    exact hs.not_ge (criticalRadius_le (infinite_GG_of_infinite_orbit hinf))
  obtain ⟨x, hx, ε, hε, hbad⟩ := hbad
  have hinf : (orbit n n r r x).Infinite :=
    infinite_orbit_of_positive_word_disk_returns h hpos hglob (fun z hz ↦ by
      obtain ⟨i, hvalid, hret⟩ := hcover z hz
      exact ⟨i, hvalid, closedBall_subset_closedBall hab.le hret⟩) hx
  refine ⟨x, hx, ?_, hinf⟩
  choose T hT using fun i ↦ exists_wordTests n r (word i) 1
  have hword (i : ι) (z : ℂ) :
      WordValid n r (word i) z z ↔ ∀ t ∈ T i, t ∈ diskTestSignature n r z := hT i z
  refine ⟨Finset.univ.biUnion T, fun z hz ↦ ?_⟩
  have hpreserve (i : ι) (hi : ∀ c ∈ F i, dist x c ≤ r) : ∀ c ∈ F i, dist z c ≤ r := by
    have hxvalid := (htest i r x x).2 ⟨hi, hi⟩
    have hzvalid := (hword i z).2 fun t ht ↦
      (hz t (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ht⟩)).1 ((hword i x).1 hxvalid t ht)
    exact ((htest i r z z).1 hzvalid).1
  by_contra hne
  obtain ⟨w, hw, haway⟩ := exists_nearby_away_from_common_contacts hne hε
  exact hbad ⟨w, hw, fun i hi c hc hcontact ↦ haway c hcontact (hpreserve i hi c hc)⟩

/-- Under a finite positive word return cover of a disk into a smaller concentric disk,
the critical radius belongs to the infinite isolation radii. -/
theorem criticalRadius_mem_infiniteIsolationRadii_of_positive_word_disk_returns
    {ι : Type*} [Finite ι] {n : ℕ} (hn : n ≠ 0) {word : ι → List Letter} {d : ι → ℂ}
    (h : ℂ →+ ℝ) (hpos : ∀ i, 0 < h (d i)) {p : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hglob : ∀ i z, globalWord n (word i) z = z + d i)
    (hcover : ∀ z ∈ closedBall p b, ∃ i,
      WordValid n (criticalRadius n) (word i) z z ∧ z + d i ∈ closedBall p a) :
    criticalRadius n ∈ infiniteIsolationRadii n := by
  obtain ⟨x, -, hx, hinf⟩ :=
    exists_finitelyIsolated_and_infinite_orbit_of_positive_word_disk_returns
      hn h hpos ha hab hglob hcover
  exact ⟨x, hx, hinf⟩

end TDCSG.Family

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SegmentAtlas
import TDCSG.CriticalRadius.OrbitQuotient
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.FrameChain
import TDCSG.Family.FrameSet

/-!
# Finite line covers independent of the seed

Below the atlas radius, finitely many seeds suffice to realize at the atlas
radius all the affine frames of all seeds. This gives one finite collection
of algebraic lines containing their translation parts. Another such collection
contains the centres of all normalized switch walks and every displacement
between two centres on a single walk, even without normalization.
-/

public section

open Complex Metric Set TDCSG.Family
open scoped Real

namespace TDCSG.CriticalRadius

variable {n : ℕ} {t s : ℝ} {A : Set ℂ}

/-- If all the points being covered are algebraic, the lines of a finite
cover can be chosen with algebraic anchors and directions. -/
theorem CoveredByLines.coveredByAlgebraicLines (h : CoveredByLines A)
    (ha : ∀ z ∈ A, IsAlgebraic ℚ z) : CoveredByAlgebraicLines A := by
  classical
  obtain ⟨T, hT⟩ := h
  have hline (l : ℂ × ℂ) : ∃ m : ℂ × ℂ, (IsAlgebraic ℚ m.1 ∧ IsAlgebraic ℚ m.2) ∧
      A ∩ realAffineLine l ⊆ realAffineLine m := by
    let e (u : ℝ) := l.1 + (u : ℂ) * l.2
    rcases (e ⁻¹' A).eq_empty_or_nonempty with he | ⟨u, hu⟩
    · refine ⟨(0, 0), ⟨isAlgebraic_zero, isAlgebraic_zero⟩, ?_⟩
      rintro _ ⟨hz, v, rfl⟩
      exact (eq_empty_iff_forall_notMem.mp he v hz).elim
    by_cases hsub : (e ⁻¹' A).Subsingleton
    · refine ⟨(e u, 0), ⟨ha _ hu, isAlgebraic_zero⟩, ?_⟩
      rintro _ ⟨hz, v, rfl⟩
      obtain rfl : v = u := hsub hz hu
      exact ⟨0, by simp [e]⟩
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ e ⁻¹' A, v ≠ u := by
      by_contra! hall
      exact hsub fun v hv w hw ↦ (hall v hv).trans (hall w hw).symm
    refine ⟨(e u, e v - e u), ⟨ha _ hu, (ha _ hv).sub (ha _ hu)⟩, ?_⟩
    rintro _ ⟨-, w, rfl⟩
    refine ⟨(w - u) / (v - u), ?_⟩
    dsimp only [e]
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← ofReal_sub, ← mul_assoc, ← ofReal_mul,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hne), ofReal_sub, sub_mul]
    abel
  choose m hm hsub using hline
  refine ⟨T.image m, ?_, fun z hz ↦ ?_⟩
  · intro l hl
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hl
    exact hm k
  obtain ⟨l, hl, u, hu⟩ := hT z hz
  obtain ⟨v, hv⟩ := hsub l ⟨hz, u, hu.symm⟩
  exact ⟨m l, Finset.mem_image_of_mem m hl, v, hv.symm⟩

/-- A finite set of seeds realizes, at a larger radius, every frame reachable
at the original radius from any seed. -/
theorem exists_finite_reachableFrame_cover (n : ℕ) (ht : t < s) :
    ∃ Q : Set ℂ, Q.Finite ∧ ∀ p f, ReachableFrame n t p f →
      ∃ q ∈ Q, ReachableFrame n s q f := by
  have hcompact : IsCompact (diskUnion t t) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  obtain ⟨Q, -, hQ, hcover⟩ := hcompact.finite_cover_balls (sub_pos.mpr ht)
  refine ⟨insert 0 Q, hQ.insert _, fun p f hf ↦ ?_⟩
  obtain ⟨w, hw, -, hreach⟩ := exists_word_of_reachableFrame hf
  cases w with
  | nil => exact ⟨0, mem_insert _ _, hreach s 0 trivial⟩
  | cons l w =>
    have hp : p ∈ diskUnion t t := by
      have hl : p ∈ closedBall l.center t := hw.1
      cases l
      exacts [.inl hl, .inl hl, .inr hl, .inr hl]
    obtain ⟨q, hq, hd⟩ := mem_iUnion₂.mp (hcover hp)
    exact ⟨q, mem_insert_of_mem _ hq, hf.of_dist_le (by rw [dist_comm]; exact (mem_ball.mp hd).le)⟩

private theorem reachableFrame_zero_order {p : ℂ} {f : ℂ × ℂ} (hf : ReachableFrame 0 t p f) :
    f = (1, 0) := by
  induction hf with
  | one => rfl
  | @step u b c _ _ _ ih =>
    have hu : u = 1 := congrArg Prod.fst ih
    have hb : b = 0 := congrArg Prod.snd ih
    simp [Letter.factor, hu, hb]

/-- Each ordered pair of vertices of a switch walk gives a translation from
one physical evaluation to the other, in either order. -/
theorem reachableFrame_of_switch_walk_pair (hn : n ≠ 0) {p : ℂ} {a c : ℕ → ℂ}
    (hc : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) (ha : ∀ i, dist p (a i) ≤ t)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) (i j : ℕ) :
    ReachableFrame n t (p + (c j - a j)) (1, c i - c j - (a i - a j)) := by
  let y (k : ℕ) := p + (c k - a k)
  have hforward (u v : ℕ) (huv : u ≤ v) : y v ∈ frameEndpoints n t (y u) 1 := by
    let d := c u - a u
    let b (k : ℕ) := a (u + k) + d
    have hzero : b 0 = c (u + 0) := by simp [b, d]
    have hactive (k : ℕ) : dist (y u) (b k) ≤ t := by
      simpa only [y, b, d, dist_add_right] using ha (u + k)
    have hnext (k : ℕ) : ∃ m : ℕ,
        exp (-(2 * π * I / n)) ^ m * (b (k + 1) - b k) = c (u + (k + 1)) - c (u + k) := by
      simpa only [b, add_sub_add_right_eq_sub, Nat.add_assoc] using hstep (u + k)
    have he := reachableFrame_of_normalized_switch_walk hn hzero
      (fun k ↦ hc (u + k)) hactive hnext (v - u)
    apply (mem_frameEndpoints_iff_reachableFrame hn).mpr
    convert he using 1
    refine Prod.ext rfl ?_
    dsimp only [y, b, d]
    rw [Nat.add_sub_of_le huv, one_mul]
    abel
  have hij : y i ∈ frameEndpoints n t (y j) 1 := by
    rcases le_total j i with h | h
    · exact hforward j i h
    · simpa only [inv_one] using mem_frameEndpoints_symm hn (hforward i j h)
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hij
  rw [one_mul, show y i - y j = c i - c j - (a i - a j) by unfold y; abel] at hf
  exact hf

variable (h : HasSegmentAtlas n s)
include h

/-- One finite line cover for the translation parts of all frames, independent
of the seed and the length of the word. -/
theorem HasSegmentAtlas.coveredByLines_frameTranslations (ht : t < s) :
    CoveredByLines {b : ℂ | ∃ p α, ReachableFrame n t p (α, b)} := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨{(0, 0)}, ?_⟩
    rintro b ⟨p, α, hf⟩
    have hb : b = 0 := congrArg Prod.snd (reachableFrame_zero_order hf)
    exact ⟨(0, 0), Finset.mem_singleton_self _, 0, by simp [hb]⟩
  have hlines (q : ℂ) : CoveredByLines (orbit n n s s q) := by
    rcases (orbit n n s s q).finite_or_infinite with hf | hi
    · let line (x : ℂ) := (x, (0 : ℂ))
      exact ⟨hf.toFinset.image line, fun x hx ↦ ⟨line x,
        Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hx), 0, by simp [line]⟩⟩
    · obtain ⟨T, hT⟩ := h.coveredByLines_closure_orbit le_rfl hi
      exact ⟨T, fun _ hx ↦ hT _ (subset_closure hx)⟩
  choose T hT using hlines
  obtain ⟨Q, hQ, hreach⟩ := exists_finite_reachableFrame_cover n ht
  let L (q : ℂ) (v : ℂ × ℂ × ℂ) := (v.2.1 - v.1 * q, v.2.2)
  let S := ⋃ q ∈ Q, L q '' ({α : ℂ | α ^ n = 1} ×ˢ (T q : Set (ℂ × ℂ)))
  have hS : S.Finite := hQ.biUnion fun q _ ↦
    ((finite_setOf_pow_eq_one hn).prod (T q).finite_toSet).image _
  refine ⟨hS.toFinset, ?_⟩
  rintro b ⟨p, α, hf⟩
  obtain ⟨q, hq, hg⟩ := hreach p _ hf
  obtain ⟨l, hl, u, hu⟩ := hT q _ hg.eval_mem_orbit
  refine ⟨L q (α, l), hS.mem_toFinset.mpr (mem_iUnion₂.mpr
    ⟨q, hq, ⟨(α, l), ⟨hf.pow_fst_eq_one hn, hl⟩, rfl⟩⟩), u, ?_⟩
  change α * q + b = l.1 + (u : ℂ) * l.2 at hu
  dsimp only [L]
  linear_combination hu

/-- The common cover of all translation parts can be chosen algebraic. -/
theorem HasSegmentAtlas.coveredByAlgebraicLines_frameTranslations (ht : t < s) :
    CoveredByAlgebraicLines {b : ℂ | ∃ p α, ReachableFrame n t p (α, b)} := by
  apply (h.coveredByLines_frameTranslations ht).coveredByAlgebraicLines
  rintro b ⟨p, α, hf⟩
  by_cases hn : n = 0
  · subst n
    have hb : b = 0 := congrArg Prod.snd (reachableFrame_zero_order hf)
    rw [hb]
    exact isAlgebraic_zero
  exact hf.isAlgebraic_snd hn

/-- One finite collection of algebraic lines covers the pulled-back centres
of every normalized switch walk. It also covers all displacements between
centres of the same walk, without normalization or injectivity. -/
theorem HasSegmentAtlas.exists_cover_switch_walk (hn : n ≠ 0) (ht : t < s) :
    ∃ A : Set ℂ, CoveredByAlgebraicLines A ∧
      ∀ {p : ℂ} {a c : ℕ → ℂ}, (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) →
        (∀ i, dist p (a i) ≤ t) →
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) →
          (a 0 = c 0 → range a ⊆ A) ∧ ∀ i j, a i - a j ∈ A := by
  classical
  let C := ({leftCenter, rightCenter} : Set ℂ)
  let B := {b : ℂ | ∃ p α, ReachableFrame n t p (α, b)}
  let A := {z : ℂ | ∃ d ∈ C, ∃ c ∈ insert 0 C, d - c - z ∈ B}
  obtain ⟨T, hTa, hT⟩ := h.coveredByAlgebraicLines_frameTranslations ht
  let line (v : ℂ × ℂ × ℂ × ℂ) := (v.1 - v.2.1 - v.2.2.1, -v.2.2.2)
  have hC : C.Finite := (finite_singleton _).insert _
  have hL := (hC.prod ((hC.insert 0).prod T.finite_toSet)).image line
  refine ⟨A, ⟨hL.toFinset, ?_, ?_⟩, ?_⟩
  · intro l hl
    obtain ⟨⟨d, c, m⟩, ⟨hd, hc, hm⟩, rfl⟩ := hL.mem_toFinset.mp hl
    have hca : IsAlgebraic ℚ c := by
      rcases hc with rfl | hc
      · exact isAlgebraic_zero
      exact isAlgebraic_of_mem_centers hc
    exact ⟨((isAlgebraic_of_mem_centers hd).sub hca).sub (hTa _ hm).1, (hTa _ hm).2.neg⟩
  · rintro z ⟨d, hd, c, hc, hb⟩
    obtain ⟨l, hl, u, hu⟩ := hT _ hb
    refine ⟨line (d, c, l), hL.mem_toFinset.mpr ⟨(d, c, l), ⟨hd, hc, hl⟩, rfl⟩, u, ?_⟩
    dsimp only [line]
    linear_combination -hu
  · intro p a c hc ha hstep
    refine ⟨?_, fun i j ↦ ⟨c i, hc i, c j, mem_insert_of_mem _ (hc j), _, _,
      reachableFrame_of_switch_walk_pair hn hc ha hstep i j⟩⟩
    rintro hzero _ ⟨i, rfl⟩
    refine ⟨c i, hc i, 0, mem_insert _ _, ?_⟩
    rw [sub_zero]
    exact ⟨_, _, reachableFrame_of_normalized_switch_walk hn hzero hc ha hstep i⟩

end TDCSG.CriticalRadius

end

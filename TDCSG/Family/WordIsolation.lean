/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FiniteTests
import TDCSG.Family.FrameSet

/-!
# Finite isolation at the least radius of a word

A word feasible at an upper radius and infeasible at a nonnegative lower radius has a least
feasible radius between them. The unique seed there is isolated by the word's prefix tests.
-/

@[expose] public section

open Equiv Metric Set
open scoped Real

namespace TDCSG.Family

open CriticalRadius

private noncomputable def wordRadius (n : ℕ) : List Letter → ℂ → ℝ
  | [], _ => 0
  | l :: w, p => max (dist p l.center) (wordRadius n w (l.glob n p))

private theorem continuous_wordRadius (n : ℕ) (w : List Letter) :
    Continuous (wordRadius n w) := by
  induction w with
  | nil => exact continuous_const
  | cons l w ih =>
    have hl : Continuous (l.glob n) := by
      unfold Letter.glob
      fun_prop
    exact (continuous_id.dist continuous_const).max (ih.comp hl)

private theorem wordValid_iff_wordRadius_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (w : List Letter) (p : ℂ) : WordValid n r w p p ↔ wordRadius n w p ≤ r := by
  induction w generalizing p with
  | nil => simp [WordValid, wordRadius, hr]
  | cons l w ih => simp [WordValid, wordRadius, mem_closedBall, max_le_iff, ← ih]

/-- A word valid at two seeds is valid at their midpoint with the squared radius reduced
by one quarter of the squared distance between the seeds. -/
theorem wordValid_midpoint {n : ℕ} {r : ℝ} {w : List Letter} {x y : ℂ}
    (hx : WordValid n r w x x) (hy : WordValid n r w y y) :
    WordValid n √(r ^ 2 - dist x y ^ 2 / 4) w ((x + y) / 2) ((x + y) / 2) := by
  induction w generalizing x y with
  | nil => trivial
  | cons l w ih =>
    have hm := midpoint_mem_smaller_closedBall hx.1 hy.1
    have hdist : dist (l.glob n x) (l.glob n y) = dist x y := by
      rw [dist_eq_norm, dist_eq_norm,
        show l.glob n x - l.glob n y = l.factor n * (x - y) by simp only [Letter.glob]; ring,
        norm_mul, l.norm_factor, one_mul]
    have hmid : l.glob n ((x + y) / 2) = (l.glob n x + l.glob n y) / 2 := by
      simp only [Letter.glob]
      ring
    exact ⟨hm, hm, by simpa only [hdist, ← hmid] using ih hx.2.2 hy.2.2⟩

/-- A word is valid at the image of a point under a group element exactly when finitely
many disk tests at the point are positive. -/
theorem exists_wordTests (n : ℕ) (r : ℝ) (w : List Letter) (g : GG n n r r) :
    ∃ T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)), ∀ q : ℂ,
      WordValid n r w ((g : Perm ℂ) q) ((g : Perm ℂ) q) ↔
        ∀ t ∈ T, t ∈ diskTestSignature n r q := by
  classical
  induction w generalizing g with
  | nil => exact ⟨∅, fun q ↦ by simp [WordValid]⟩
  | cons l w ih =>
    let c : ({leftCenter, rightCenter} : Set ℂ) := ⟨l.center, by cases l <;> simp [Letter.center]⟩
    let f : GG n n r r := ⟨l.perm n r, l.perm_mem_GG n r⟩ * g
    obtain ⟨T, hT⟩ := ih f
    refine ⟨insert (g, c) T, fun q ↦ ?_⟩
    rw [Finset.forall_mem_insert, ← hT q]
    have he (h : (g : Perm ℂ) q ∈ closedBall l.center r) :
        (f : Perm ℂ) q = l.glob n ((g : Perm ℂ) q) := l.perm_apply_of_mem h
    constructor
    · rintro ⟨h, -, hv⟩
      exact ⟨h, by rwa [he h]⟩
    · rintro ⟨h, hv⟩
      rw [he h] at hv
      exact ⟨h, h, hv⟩

/-- Finitely many tests positive at the seed ensure that a reachable frame sends any seed
passing the same tests into the specified disk. -/
theorem exists_positive_diskTests_of_frame_mem_closedBall {n : ℕ} {r : ℝ} {p : ℂ}
    {f : ℂ × ℂ} {c : ℂ}
    (hf : ReachableFrame n r p f) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hp : f.1 * p + f.2 ∈ closedBall c r) :
    ∃ T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)),
      (T : Set _) ⊆ diskTestSignature n r p ∧
      ∀ q : ℂ, (T : Set _) ⊆ diskTestSignature n r q →
        f.1 * q + f.2 ∈ closedBall c r := by
  obtain ⟨w, hw, hglob, _⟩ := exists_word_of_reachableFrame hf
  obtain ⟨l, hl⟩ : ∃ l : Letter, l.center = c := by
    rcases hc with rfl | rfl
    · exact ⟨.a, rfl⟩
    · exact ⟨.b, rfl⟩
  obtain ⟨T, hT⟩ := exists_wordTests n r (w ++ [l]) 1
  have hpw : WordValid n r (w ++ [l]) p p :=
    wordValid_snoc_self_iff.2 ⟨hw, by simpa only [hglob, hl] using hp⟩
  refine ⟨T, (hT p).1 hpw, fun q hq ↦ ?_⟩
  have hqtests : WordValid n r (w ++ [l]) q q :=
    (hT q).2 fun _ ht ↦ hq ht
  simpa only [hglob, hl] using (wordValid_snoc_self_iff.1 hqtests).2

/-- The least feasible radius of a word in a gap has an isolated seed valid for that word. -/
theorem exists_finitelyIsolated_and_wordValid_of_word_gap {n : ℕ} (_hn : n ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a)
    {w : List Letter} {p : ℂ} (hvalid : WordValid n b w p p)
    (hnot : ∀ q : ℂ, ¬ WordValid n a w q q) :
    ∃ s : ℝ, a < s ∧ s ≤ b ∧ ∃ q : ℂ, FinitelyIsolated n s q ∧ WordValid n s w q q := by
  cases w with
  | nil => exact (hnot p trivial).elim
  | cons l w =>
    let W := l :: w
    let f := wordRadius n W
    have hp : p ∈ closedBall l.center b := hvalid.1
    have hb : 0 ≤ b := dist_nonneg.trans hp
    obtain ⟨q, hq, hmin⟩ := (isCompact_closedBall l.center b).exists_isMinOn ⟨p, hp⟩
      (continuous_wordRadius n W).continuousOn
    let s := f q
    have hsa : a < s := lt_of_not_ge fun h ↦ hnot q ((wordValid_iff_wordRadius_le ha W q).2 h)
    have hsb : s ≤ b := (hmin hp).trans ((wordValid_iff_wordRadius_le hb W p).1 hvalid)
    have hqv : WordValid n s W q q :=
      (wordValid_iff_wordRadius_le (ha.trans hsa.le) W q).2 le_rfl
    obtain ⟨T, hT⟩ := exists_wordTests n s W 1
    refine ⟨s, hsa, hsb, q, ⟨T, fun z hz ↦ ?_⟩, hqv⟩
    have htranslate (x : ℂ) :
        WordValid n s W x x ↔ ∀ t ∈ T, t ∈ diskTestSignature n s x := hT x
    have hzv := (htranslate z).2 fun t ht ↦ (hz t ht).1 ((htranslate q).1 hqv t ht)
    by_contra hne
    let m := (q + z) / 2
    let s' := √(s ^ 2 - dist q z ^ 2 / 4)
    have hlt : s' < s := (Real.sqrt_lt' (ha.trans_lt hsa)).2
      (by linarith [sq_pos_of_pos (dist_pos.2 (show q ≠ z from fun he ↦ hne he.symm))])
    have hm : WordValid n s' W m m := wordValid_midpoint hqv hzv
    have hmb : m ∈ closedBall l.center b := (hm.mono (hlt.le.trans hsb)).1
    have hmf : f m ≤ s' := (wordValid_iff_wordRadius_le (Real.sqrt_nonneg _) W m).1 hm
    exact hlt.not_ge ((hmin hmb).trans hmf)

/-- If a word is valid at the upper radius but at no point at the nonnegative lower radius,
some radius in the gap admits a point isolated by finitely many disk tests. -/
theorem exists_finitelyIsolated_of_word_gap {n : ℕ} (hn : n ≠ 0) {a b : ℝ} (ha : 0 ≤ a)
    {w : List Letter} {p : ℂ} (hvalid : WordValid n b w p p)
    (hnot : ∀ q : ℂ, ¬ WordValid n a w q q) :
    ∃ s : ℝ, a < s ∧ s ≤ b ∧ ∃ q : ℂ, FinitelyIsolated n s q := by
  obtain ⟨s, hsa, hsb, q, hq, _⟩ :=
    exists_finitelyIsolated_and_wordValid_of_word_gap hn ha hvalid hnot
  exact ⟨s, hsa, hsb, q, hq⟩

end TDCSG.Family

end

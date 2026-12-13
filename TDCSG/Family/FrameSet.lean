/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameThreshold
import TDCSG.CriticalRadius.BoundaryFreeOrbit

/-!
# Finite sets of reachable frames

For a finite two-disk group, only finitely many affine frames are reachable across all seeds.
An infinite group therefore supplies a word feasible strictly below its radius that is
infeasible at every seed of an earlier finite radius.
-/

@[expose] public section

open Complex Metric Set
open TDCSG.CriticalRadius

namespace TDCSG.Family

private theorem exists_ball_reachableFrames_subset {n : ℕ} (hn : n ≠ 0) {s : ℝ} {p : ℂ}
    (hp : (orbit n n s s p).Finite) :
    ∃ δ > 0, ∀ q ∈ ball p δ, reachableFrames n s q ⊆ reachableFrames n s p := by
  obtain ⟨δ, hδ, hgap⟩ := exists_radius_add_le_dist_of_finite hp
  refine ⟨δ, hδ, fun q hq f hf ↦ ?_⟩
  change ReachableFrame n s q f at hf
  change ReachableFrame n s p f
  induction hf with
  | one => exact .one
  | @step u b c _ hc hmem ih =>
    refine .step ih hc (mem_closedBall.2 ?_)
    by_contra h
    have hle := hgap _ ih.eval_mem_orbit c hc (lt_of_not_ge h)
    have hdist : dist (u * p + b) (u * q + b) = dist q p := by
      rw [dist_eq_norm, show u * p + b - (u * q + b) = u * (p - q) by ring, norm_mul,
        norm_eq_one_of_pow_eq_one (ih.pow_fst_eq_one hn) hn, one_mul, ← dist_eq_norm, dist_comm p q]
    have htriangle := dist_triangle (u * p + b) (u * q + b) c
    rw [hdist] at htriangle
    linarith [mem_ball.1 hq, mem_closedBall.1 hmem]

private theorem eq_one_of_reachableFrame_of_notMem_diskUnion {n : ℕ} {s : ℝ} {p : ℂ}
    (hp : p ∉ diskUnion s s) {f : ℂ × ℂ} (hf : ReachableFrame n s p f) :
    f = (1, 0) := by
  induction hf with
  | one => rfl
  | @step u b c _ hc hmem ih =>
    have hu : u = 1 := congrArg Prod.fst ih
    have hb : b = 0 := congrArg Prod.snd ih
    have hy : p ∈ closedBall c s := by simpa only [hu, hb, one_mul, add_zero] using hmem
    rcases hc with rfl | rfl
    · exact (hp (.inl hy)).elim
    · exact (hp (.inr hy)).elim

/-- A finite group has only finitely many reachable frames as the seed varies over the plane. -/
theorem finite_all_reachableFrames {n : ℕ} (hn : n ≠ 0) {s : ℝ} (h : Finite (GG n n s s)) :
    (⋃ p : ℂ, reachableFrames n s p).Finite := by
  classical
  let _ : Finite (GG n n s s) := h
  have hfin (p : ℂ) : (reachableFrames n s p).Finite := by
    apply finite_of_encard_le_coe (k := (Polynomial.nthRootsFinset n (1 : ℂ)).card * Nat.card _)
    simpa only [Nat.cast_mul] using encard_reachableFrames_le_card hn p
  choose δ hδ hsub using fun p ↦ exists_ball_reachableFrames_subset hn
    (finite_of_encard_le_coe (encard_orbit_le_card n n s s p))
  have hcompact : IsCompact (diskUnion s s) := (isCompact_closedBall _ _).union
    (isCompact_closedBall _ _)
  obtain ⟨S, hS⟩ := hcompact.elim_finite_subcover (fun p ↦ ball p (δ p))
    (fun _ ↦ isOpen_ball) (fun p _ ↦ mem_iUnion.2 ⟨p, mem_ball_self (hδ p)⟩)
  refine (((S.finite_toSet).biUnion fun p _ ↦ hfin p).insert (1, 0)).subset ?_
  intro f hf
  obtain ⟨p, hp⟩ := mem_iUnion.1 hf
  by_cases hps : p ∈ diskUnion s s
  · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hS hps)
    exact .inr (mem_iUnion₂.2 ⟨q, hq, hsub q p hpq hp⟩)
  · exact .inl (eq_one_of_reachableFrame_of_notMem_diskUnion hps hp)

private theorem globalWord_snoc (n : ℕ) (w : List Letter) (l : Letter) (z : ℂ) :
    globalWord n (w ++ [l]) z = l.glob n (globalWord n w z) := by
  induction w generalizing z with
  | nil => rfl
  | cons k w ih => exact ih (k.glob n z)

/-- A word with a final letter is valid at a seed when its prefix is valid and the prefix
sends the seed into the final letter's disk. -/
theorem wordValid_snoc_self_iff {n : ℕ} {s : ℝ} {w : List Letter} {l : Letter} {z : ℂ} :
    WordValid n s (w ++ [l]) z z ↔
      WordValid n s w z z ∧ globalWord n w z ∈ closedBall l.center s := by
  induction w generalizing z with
  | nil => simp [WordValid, globalWord]
  | cons k w ih =>
    simp only [List.cons_append, WordValid, globalWord, ih]
    tauto

/-- A reachable frame comes from an active word. The global affine action of the word
agrees with the frame everywhere. Wherever the same word is valid, it reaches the frame. -/
theorem exists_word_of_reachableFrame {n : ℕ} {s : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n s p f) :
    ∃ w : List Letter, WordValid n s w p p ∧
      (∀ z : ℂ, globalWord n w z = f.1 * z + f.2) ∧
      ∀ (t : ℝ) (q : ℂ), WordValid n t w q q → ReachableFrame n t q f := by
  induction hf with
  | one => exact ⟨[], trivial, by simp [globalWord], fun _ _ _ ↦ .one⟩
  | @step u b c _ hc hmem ih =>
    obtain ⟨w, hw, hglob, hreach⟩ := ih
    obtain ⟨l, hl, hfactor⟩ : ∃ l : Letter, l.center = c ∧ l.factor n = Letter.factor n .a := by
      rcases hc with rfl | rfl
      · exact ⟨.a, rfl, rfl⟩
      · exact ⟨.b, rfl, rfl⟩
    refine ⟨w ++ [l], wordValid_snoc_self_iff.2 ⟨hw, ?_⟩, fun z ↦ ?_, fun t q hq ↦ ?_⟩
    · simpa only [hglob, hl] using hmem
    · rw [globalWord_snoc, hglob, Letter.glob, hl, hfactor]
      ring
    · obtain ⟨hwq, hlast⟩ := wordValid_snoc_self_iff.1 hq
      exact .step (hreach t q hwq) hc (by rwa [hglob, hl] at hlast)

/-- An active word with no valid seed at a finite radius becomes feasible at some intermediate
radius strictly below a given infinite radius. -/
theorem exists_word_valid_between_finite_infinite {n : ℕ} {a r : ℝ}
    (ha : Finite (GG n n a a)) (hr : Infinite (GG n n r r)) :
    ∃ (w : List Letter) (b : ℝ) (p : ℂ),
      a < b ∧ b < r ∧ WordValid n b w p p ∧ ∀ q : ℂ, ¬ WordValid n a w q q := by
  have hn := order_ne_zero_of_nonempty (n := n) ⟨r, hr⟩
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_strictOrbit.1 hr
  let F := ⋃ b < r, reachableFrames n b p
  have hsub : strictOrbit n r p ⊆ (fun f : ℂ × ℂ ↦ f.1 * p + f.2) '' F := by
    rintro z ⟨b, hb, hz⟩
    rw [← image_reachableFrames_eq_orbit hn] at hz
    obtain ⟨f, hf, rfl⟩ := hz
    exact ⟨f, mem_iUnion₂.2 ⟨b, hb, hf⟩, rfl⟩
  have hF : F.Infinite := fun hfin ↦ hp ((hfin.image _).subset hsub)
  have hmissing : ¬ F ⊆ ⋃ q : ℂ, reachableFrames n a q :=
    fun hsubset ↦ hF ((finite_all_reachableFrames hn ha).subset hsubset)
  obtain ⟨f, hf, hfa⟩ := not_subset.1 hmissing
  obtain ⟨b, hb, hfb⟩ := mem_iUnion₂.1 hf
  obtain ⟨w, hw, _, hreach⟩ := exists_word_of_reachableFrame hfb
  have hbad (q : ℂ) : ¬ WordValid n a w q q :=
    fun hq ↦ hfa (mem_iUnion.2 ⟨q, hreach a q hq⟩)
  exact ⟨w, b, p, lt_of_not_ge fun h ↦ hbad p (hw.mono h), hb, hw, hbad⟩

end TDCSG.Family

end

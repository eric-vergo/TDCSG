/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Five.Chord
public import TDCSG.CriticalRadius.Ten
public import TDCSG.Family.FiniteTests
import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.Statements

/-!
# Finite disk-test isolation at orders five and ten

At each exact critical radius, two words carry a common seed to opposite points on the
boundary circles. Testing all prefixes and the two terminal disks isolates the seed.
-/

@[expose] public section

open Complex Equiv Metric Set
open scoped goldenRatio Real

namespace TDCSG.Family

private noncomputable def wordTests (n : ℕ) (r : ℝ)
    (c : ({leftCenter, rightCenter} : Set ℂ)) :
    List Letter → GG n n r r → List (GG n n r r × ({leftCenter, rightCenter} : Set ℂ))
  | [], g => [(g, c)]
  | l :: w, g =>
    (g, ⟨l.center, by cases l <;> simp [Letter.center]⟩) ::
      wordTests n r c w (⟨l.perm n r, l.perm_mem_GG n r⟩ * g)

private theorem wordTests_iff {n : ℕ} {r : ℝ} {p : ℂ}
    {c : ({leftCenter, rightCenter} : Set ℂ)} (w : List Letter) (g : GG n n r r) :
    (∀ t ∈ wordTests n r c w g, t ∈ diskTestSignature n r p) ↔
      WordValid n r w ((g : Perm ℂ) p) ((g : Perm ℂ) p) ∧
        globalWord n w ((g : Perm ℂ) p) ∈ closedBall (c : ℂ) r := by
  induction w generalizing g with
  | nil => simp [wordTests, WordValid, globalWord, diskTestSignature]
  | cons l w ih =>
    simp only [wordTests, List.forall_mem_cons, ih, WordValid, globalWord]
    have he (h : (g : Perm ℂ) p ∈ closedBall l.center r) :
        ((((⟨l.perm n r, l.perm_mem_GG n r⟩ : GG n n r r) * g : GG n n r r) : Perm ℂ) p) =
          l.glob n ((g : Perm ℂ) p) :=
      l.perm_apply_of_mem h
    constructor
    · rintro ⟨h, htail⟩
      rw [he h] at htail
      exact ⟨⟨h, h, htail.1⟩, htail.2⟩
    · rintro ⟨⟨h, -, htail⟩, hfinal⟩
      exact ⟨h, by rw [he h]; exact ⟨htail, hfinal⟩⟩

private theorem finitelyIsolated_of_word_translations {n : ℕ} {r : ℝ} {p E : ℂ}
    {u v : List Letter} (hu : WordValid n r u p p) (hv : WordValid n r v p p)
    (hgu : ∀ z, globalWord n u z = z - p + E)
    (hgv : ∀ z, globalWord n v z = z - p - E)
    (hE : ‖E + 1‖ = r) : FinitelyIsolated n r p := by
  classical
  let cL : ({leftCenter, rightCenter} : Set ℂ) := ⟨leftCenter, by simp⟩
  let cR : ({leftCenter, rightCenter} : Set ℂ) := ⟨rightCenter, by simp⟩
  let U := wordTests n r cL u 1
  let V := wordTests n r cR v 1
  have hU : ∀ t ∈ U, t ∈ diskTestSignature n r p := by
    apply (wordTests_iff u 1).2
    change WordValid n r u p p ∧ globalWord n u p ∈ closedBall leftCenter r
    refine ⟨hu, ?_⟩
    rw [hgu, sub_self, zero_add, mem_closedBall, dist_eq_norm, leftCenter, sub_neg_eq_add, hE]
  have hV : ∀ t ∈ V, t ∈ diskTestSignature n r p := by
    apply (wordTests_iff v 1).2
    change WordValid n r v p p ∧ globalWord n v p ∈ closedBall rightCenter r
    refine ⟨hv, ?_⟩
    rw [hgv, sub_self, zero_sub, mem_closedBall, dist_eq_norm, rightCenter,
      ← neg_add', norm_neg, hE]
  refine ⟨(U ++ V).toFinset, fun q hq ↦ ?_⟩
  have hqU := ((wordTests_iff u 1).1 (show ∀ t ∈ U, t ∈ diskTestSignature n r q from
    fun t ht ↦ (hq t (List.mem_toFinset.2 (List.mem_append.2 (.inl ht)))).1 (hU t ht))).2
  have hqV := ((wordTests_iff v 1).1 (show ∀ t ∈ V, t ∈ diskTestSignature n r q from
    fun t ht ↦ (hq t (List.mem_toFinset.2 (List.mem_append.2 (.inr ht)))).1 (hV t ht))).2
  change globalWord n u q ∈ closedBall leftCenter r at hqU
  change globalWord n v q ∈ closedBall rightCenter r at hqV
  rw [hgu, mem_closedBall, dist_eq_norm, leftCenter,
    show q - p + E - -1 = q - p + (E + 1) by ring] at hqU
  rw [hgv, mem_closedBall, dist_eq_norm, rightCenter, sub_sub] at hqV
  have hpara := parallelogram_law_with_norm ℝ (q - p) (E + 1)
  rw [hE] at hpara
  have hsU := pow_le_pow_left₀ (norm_nonneg _) hqU 2
  have hsV := pow_le_pow_left₀ (norm_nonneg _) hqV 2
  have hzero : ‖q - p‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (q - p)]))

private theorem globalWord_sub (n : ℕ) (w : List Letter) (x y : ℂ) :
    globalWord n w x - globalWord n w y = (w.map (Letter.factor n)).prod * (x - y) := by
  induction w generalizing x y with
  | nil => simp [globalWord]
  | cons l w ih =>
    rw [globalWord, globalWord, ih, List.map_cons, List.prod_cons, Letter.glob, Letter.glob]
    ring

open Five Five.Cyc in
private theorem word_translation_of_model {M : Model} {n : ℕ} (hM : M.IsSound n) {r : ℝ}
    (hr : √(M.α + M.β * φ) ≤ r) {w : List Letter} {P E : Cyc}
    (hv : M.valid w P P = true) (hP : M.run w P = E)
    (hP₁ : M.run w (P + right) = E + right) :
    WordValid n r w (embed P) (embed P) ∧
      ∀ z, globalWord n w z = z - embed P + embed E := by
  have hrun : globalWord n w (embed P) = embed E := by rw [← hM.embed_run, hP]
  have hrun₁ : globalWord n w (embed P + 1) = embed E + 1 := by
    have hright : embed right = 1 := by simp [right, embed]
    rw [← hright, ← embed_add, ← embed_add, ← hM.embed_run, hP₁]
  have hprod : (w.map (Letter.factor n)).prod = 1 := by
    simpa only [hrun, hrun₁, add_sub_cancel_left, mul_one] using
      (globalWord_sub n w (embed P + 1) (embed P)).symm
  refine ⟨hM.wordValid_of_valid hv hr, fun z ↦ ?_⟩
  have he := globalWord_sub n w z (embed P)
  rw [hrun, hprod, one_mul] at he
  linear_combination he

/-- At order five a point of the critical chord is isolated by finitely many disk tests. -/
theorem finitelyIsolated_criticalRadius_five :
    FinitelyIsolated 5 (criticalRadius 5)
      (((3 - 2 * φ : ℝ) : ℂ) * Five.Cyc.embed Five.pointE) := by
  let P := Five.chordPt 3 (-2)
  let E := Five.pointE
  have hp : Five.Cyc.embed P = (((3 - 2 * φ : ℝ) : ℂ) * Five.Cyc.embed E) := by
    simp only [P, E, Five.embed_chordPt]
    push_cast
    ring
  have hr : √(Five.Cyc.pentagon.α + Five.Cyc.pentagon.β * φ) ≤ criticalRadius 5 := by
    rw [CriticalRadius.criticalRadius_five]
    simp [Five.Cyc.pentagon]
  obtain ⟨hu, hgu⟩ := word_translation_of_model Five.Cyc.pentagon_isSound hr
    (w := Five.word₂) (P := P) (E := E) (by decide) (by decide) (by decide)
  obtain ⟨hv, hgv⟩ := word_translation_of_model Five.Cyc.pentagon_isSound hr
    (w := Five.word₃) (P := P) (E := (-1 : ℤ) • E) (by decide) (by decide) (by decide)
  rw [← hp]
  refine finitelyIsolated_of_word_translations hu hv hgu (fun z ↦ ?_) ?_
  · rw [hgv, Five.Cyc.embed_smul]
    push_cast
    ring
  · rw [CriticalRadius.criticalRadius_five, ← Five.norm_embed_pointE_add_one_sq,
      Real.sqrt_sq (norm_nonneg _)]

/-- At order ten a point of the critical chord is isolated by finitely many disk tests. -/
theorem finitelyIsolated_criticalRadius_ten :
    FinitelyIsolated 10 (criticalRadius 10) (Five.Cyc.embed Ten.dirU) := by
  have hr : √(Ten.model.α + Ten.model.β * φ) ≤ criticalRadius 10 :=
    Ten.sqrt_model_le (le_of_eq CriticalRadius.criticalRadius_ten.symm)
  obtain ⟨hu, hgu⟩ := word_translation_of_model Ten.model_isSound hr
    (w := Ten.word₂) (P := Ten.dirU) (E := Ten.pointW) (by decide) (by decide) (by decide)
  obtain ⟨hv, hgv⟩ := word_translation_of_model Ten.model_isSound hr
    (w := Ten.word₃) (P := Ten.dirU) (E := (-1 : ℤ) • Ten.pointW)
    (by decide) (by decide) (by decide)
  refine finitelyIsolated_of_word_translations hu hv hgu (fun z ↦ ?_) ?_
  · rw [hgv, Five.Cyc.embed_smul]
    push_cast
    ring
  · rw [CriticalRadius.criticalRadius_ten, ← Ten.norm_embed_pointW_add_one_sq,
      Real.sqrt_sq (norm_nonneg _)]

end TDCSG.Family

end

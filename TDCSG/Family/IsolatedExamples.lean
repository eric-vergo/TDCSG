/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Eight
public import TDCSG.CriticalRadius.Five.Chord
public import TDCSG.CriticalRadius.Ten
public import TDCSG.CriticalRadius.Twelve
public import TDCSG.Family.FiniteTests
import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.Statements

/-!
# Finite disk-test isolation at known critical radii

At orders five, eight, ten, and twelve, words carry a critical seed to points with opposite
displacements from their terminal disk centres. Testing the prefixes and the terminal disks
isolates the seed.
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

private theorem finitelyIsolated_of_antipodal_translations {n : ℕ} {r : ℝ} {p b : ℂ}
    {c₁ c₂ : ({leftCenter, rightCenter} : Set ℂ)}
    {u v : List Letter} (hu : WordValid n r u p p) (hv : WordValid n r v p p)
    (hgu : ∀ z, globalWord n u z = z - p + (c₁ : ℂ) + b)
    (hgv : ∀ z, globalWord n v z = z - p + (c₂ : ℂ) - b)
    (hb : ‖b‖ = r) : FinitelyIsolated n r p := by
  classical
  let U := wordTests n r c₁ u 1
  let V := wordTests n r c₂ v 1
  have hU : ∀ t ∈ U, t ∈ diskTestSignature n r p := by
    apply (wordTests_iff u 1).2
    change WordValid n r u p p ∧ globalWord n u p ∈ closedBall (c₁ : ℂ) r
    refine ⟨hu, ?_⟩
    rw [hgu, sub_self, zero_add, mem_closedBall, dist_eq_norm, add_sub_cancel_left, hb]
  have hV : ∀ t ∈ V, t ∈ diskTestSignature n r p := by
    apply (wordTests_iff v 1).2
    change WordValid n r v p p ∧ globalWord n v p ∈ closedBall (c₂ : ℂ) r
    refine ⟨hv, ?_⟩
    rw [hgv, sub_self, zero_add, mem_closedBall, dist_eq_norm,
      show (c₂ : ℂ) - b - (c₂ : ℂ) = -b by ring, norm_neg, hb]
  refine ⟨(U ++ V).toFinset, fun q hq ↦ ?_⟩
  have htest {t} (ht : t ∈ U ++ V) (hp : t ∈ diskTestSignature n r p) :
      t ∈ diskTestSignature n r q :=
    (hq t (List.mem_toFinset.2 ht)).1 hp
  have hqU := ((wordTests_iff u 1).1 (fun t ht ↦
    htest (List.mem_append.2 (.inl ht)) (hU t ht))).2
  have hqV := ((wordTests_iff v 1).1 (fun t ht ↦
    htest (List.mem_append.2 (.inr ht)) (hV t ht))).2
  change globalWord n u q ∈ closedBall (c₁ : ℂ) r at hqU
  change globalWord n v q ∈ closedBall (c₂ : ℂ) r at hqV
  rw [hgu, mem_closedBall, dist_eq_norm,
    show q - p + (c₁ : ℂ) + b - (c₁ : ℂ) = q - p + b by ring] at hqU
  rw [hgv, mem_closedBall, dist_eq_norm,
    show q - p + (c₂ : ℂ) - b - (c₂ : ℂ) = q - p - b by ring] at hqV
  have hpara := parallelogram_law_with_norm ℝ (q - p) b
  rw [hb] at hpara
  have hsU := pow_le_pow_left₀ (norm_nonneg _) hqU 2
  have hsV := pow_le_pow_left₀ (norm_nonneg _) hqV 2
  have hzero : ‖q - p‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (q - p)]))

private theorem finitelyIsolated_of_word_translations {n : ℕ} {r : ℝ} {p E : ℂ}
    {u v : List Letter} (hu : WordValid n r u p p) (hv : WordValid n r v p p)
    (hgu : ∀ z, globalWord n u z = z - p + E)
    (hgv : ∀ z, globalWord n v z = z - p - E)
    (hE : ‖E + 1‖ = r) : FinitelyIsolated n r p := by
  apply finitelyIsolated_of_antipodal_translations (c₁ := ⟨leftCenter, by simp⟩)
    (c₂ := ⟨rightCenter, by simp⟩) hu hv _ _ hE
  · intro z
    rw [hgu]
    change z - p + E = z - p + -1 + (E + 1)
    ring
  · intro z
    rw [hgv]
    change z - p - E = z - p + 1 - (E + 1)
    ring

private theorem globalWord_sub (n : ℕ) (w : List Letter) (x y : ℂ) :
    globalWord n w x - globalWord n w y = (w.map (Letter.factor n)).prod * (x - y) := by
  induction w generalizing x y with
  | nil => simp [globalWord]
  | cons l w ih =>
    rw [globalWord, globalWord, ih, List.map_cons, List.prod_cons, Letter.glob, Letter.glob]
    ring

private theorem globalWord_translate_of_apply_add_one {n : ℕ} {w : List Letter} {x y : ℂ}
    (h₀ : globalWord n w x = y) (h₁ : globalWord n w (x + 1) = y + 1) (z : ℂ) :
    globalWord n w z = z - x + y := by
  have hprod : (w.map (Letter.factor n)).prod = 1 := by
    simpa only [h₀, h₁, add_sub_cancel_left, mul_one] using
      (globalWord_sub n w (x + 1) x).symm
  have he := globalWord_sub n w z x
  rw [h₀, hprod, one_mul] at he
  linear_combination he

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
  exact ⟨hM.wordValid_of_valid hv hr, globalWord_translate_of_apply_add_one hrun hrun₁⟩

open CycQ in
private theorem word_translation_of_cycQ {n m : ℕ} {ζ : ℂ} (hζ : IsRoot n m ζ)
    {R : Quad m} {r : ℝ} (hr : √R.toReal ≤ r) {w : List Letter} {P E : CycQ m}
    (hv : validOK R ⟨0, 0⟩ w (smul 2 P) (ofInt 0) = true)
    (hP : runP w (smul 2 P) = smul 2 E)
    (hP₁ : runP w (smul 2 (P + ofInt 1)) = smul 2 (E + ofInt 1)) :
    WordValid n r w (embed ζ P) (embed ζ P) ∧
      ∀ z, globalWord n w z = z - embed ζ P + embed ζ E := by
  have hpt (s : ℝ) (Z : CycQ m) : pt ζ s (smul 2 Z) (ofInt 0) = embed ζ Z := by
    simp [pt]
  have hzero : 0 ≤ (⟨0, 0⟩ : Quad m).toReal := by simp [Quad.toReal]
  have hvalid : PtValid n r w (embed ζ P) := by
    simpa only [hpt] using ptValid_of_validOK hζ hzero hr hv
  have hrun {X Y : CycQ m} (h : runP w (smul 2 X) = smul 2 Y) :
      globalWord n w (embed ζ X) = embed ζ Y := by
    rw [← hpt 0 X, globalWord_pt hζ, h]
    simp [pt]
  refine ⟨wordValid_of_ptValid hvalid hvalid,
    globalWord_translate_of_apply_add_one (hrun hP) ?_⟩
  simpa only [embed_add, embed_ofInt, Int.cast_one] using hrun hP₁

private theorem finitelyIsolated_of_antipodal_return {n : ℕ} {r : ℝ} {p : ℂ} {w : List Letter}
    (hv : WordValid n r w p p) (hgv : ∀ z, globalWord n w z = z - p + (-p - 2))
    (hp : p ∈ sphere leftCenter r) : FinitelyIsolated n r p := by
  rw [mem_sphere, dist_eq_norm, leftCenter, sub_neg_eq_add] at hp
  apply finitelyIsolated_of_antipodal_translations (c₁ := ⟨leftCenter, by simp⟩)
    (c₂ := ⟨leftCenter, by simp⟩) (u := []) trivial hv _ _ hp
  · intro z
    change z = z - p + -1 + (p + 1)
    ring
  · intro z
    rw [hgv]
    change z - p + (-p - 2) = z - p + -1 - (p + 1)
    ring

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

-- In the coordinates before accumulated rotations, the switches add `2 * ζ ^ k` for
-- `k = 3, 6, 1, 4, 1, 4`. The final left half-turn cancels the accumulated angle.
private def eightAntipodalWord : List Letter :=
  [.aInv, .bInv, .aInv, .bInv, .a, .bInv] ++ List.replicate 4 .a

-- The switch directions are `k = 5, 10, 3, 8, 3, 10, 3, 8, 1, 6, 11, 6, 1, 6`.
private def twelveAntipodalWord : List Letter :=
  [.aInv, .bInv, .aInv, .bInv, .a, .b, .aInv, .bInv, .aInv, .bInv, .aInv, .b, .a, .bInv] ++
    List.replicate 6 .a

/-- At order eight the critical chord's boundary seed is isolated by finitely many disk tests. -/
theorem finitelyIsolated_criticalRadius_eight :
    FinitelyIsolated 8 (criticalRadius 8) Eight.pStar := by
  have hr : √Eight.radiusSq.toReal ≤ criticalRadius 8 := by
    rw [Eight.toReal_radiusSq, CriticalRadius.criticalRadius_eight]
  obtain ⟨hv, hgv⟩ := word_translation_of_cycQ Eight.isRoot_zeta hr
    (w := eightAntipodalWord) (P := Eight.pModel)
    (E := CycQ.smul (-1) Eight.pModel - CycQ.ofInt 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Eight.embed_pModel] at hv
  refine finitelyIsolated_of_antipodal_return hv (fun z ↦ ?_) ?_
  · rw [hgv, CycQ.embed_sub, CycQ.embed_smul, CycQ.embed_ofInt, Eight.embed_pModel]
    push_cast
    ring
  · rw [CriticalRadius.criticalRadius_eight]
    exact Eight.pStar_mem_sphere

/-- At order twelve the critical chord's boundary seed is isolated by finitely many disk tests. -/
theorem finitelyIsolated_criticalRadius_twelve :
    FinitelyIsolated 12 (criticalRadius 12) Twelve.pStar := by
  have hr : √Twelve.radiusSq.toReal ≤ criticalRadius 12 := by
    rw [Twelve.toReal_radiusSq, CriticalRadius.criticalRadius_twelve]
  obtain ⟨hv, hgv⟩ := word_translation_of_cycQ Twelve.isRoot_zeta hr
    (w := twelveAntipodalWord) (P := Twelve.pModel)
    (E := CycQ.smul (-1) Twelve.pModel - CycQ.ofInt 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Twelve.embed_pModel] at hv
  refine finitelyIsolated_of_antipodal_return hv (fun z ↦ ?_) ?_
  · rw [hgv, CycQ.embed_sub, CycQ.embed_smul, CycQ.embed_ofInt, Twelve.embed_pModel]
    push_cast
    ring
  · rw [CriticalRadius.criticalRadius_twelve]
    exact Twelve.pStar_mem_sphere

end TDCSG.Family

end

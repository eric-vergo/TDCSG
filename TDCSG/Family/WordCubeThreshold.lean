/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.IsolationContacts
public import TDCSG.Family.WordCubeLimit
public import TDCSG.Family.WordCubeOrbit
import TDCSG.CriticalRadius.FrameTileConverse
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord

/-!
# Word cubes at the critical radius

Small frame tiles give word cubes of positive width at every supercritical radius. At the
critical radius, any word cube isolates its seed by finitely many disk tests. If cubes of
uniformly positive width persist down to the critical radius, its square lies in the
cyclotomic field.
-/

@[expose] public section

open Set
open TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Family

/-- A frame shift gives a translation word on a face whenever the radius margin covers
the shift and the two sides. -/
theorem exists_wordFace_of_frameShift {n : ℕ} {s r : ℝ} {p u v w : ℂ}
    (hu : FrameShift n s p u) (hmargin : ‖u‖ + ‖v‖ + ‖w‖ ≤ r - s) :
    ∃ A : List Letter, WordFace n r p u v w A := by
  obtain ⟨a, b, hf, hg⟩ := hu
  obtain ⟨f, hfv, hfg, _⟩ := exists_word_of_reachableFrame hf
  obtain ⟨g, hgv, hgg, _⟩ := exists_word_of_reachableFrame hg
  let A := g ++ f.reverse.map inverseLetter
  have he (z : ℂ) : globalWord n g z = globalWord n f (z + u) := by
    rw [hgg, hfg]
    change a * z + (b + a * u) = a * (z + u) + b
    ring
  have htranslate (z : ℂ) : globalWord n A z = z + u := by
    change globalWord n (g ++ f.reverse.map inverseLetter) z = z + u
    rw [globalWord_append, he, globalWord_reverse_inverse]
  have hvalid (y : ℂ) (hy : ‖y‖ ≤ ‖v‖ + ‖w‖) : WordValid n r A (p + y) (p + y) := by
    have hyu := norm_add_le y u
    refine (wordValid_append_iff _ _ _).2 ⟨(wordValid_add hgv).mono ?_, ?_⟩
    · linarith [norm_nonneg u]
    · rw [he, add_assoc]
      exact wordValid_reverse_inverse ((wordValid_add hfv).mono (by linarith))
  refine ⟨A, ⟨htranslate, ?_, hvalid v (le_add_of_nonneg_right (norm_nonneg _)),
    hvalid w (le_add_of_nonneg_left (norm_nonneg _)), ?_⟩⟩
  · simpa only [add_zero] using hvalid 0 (by rw [norm_zero]; positivity)
  · simpa only [← add_assoc] using hvalid (v + w) (norm_add_le v w)

/-- Every supercritical radius admits a word cube of positive width. -/
theorem hasWordCube_of_criticalRadius_lt {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    {r : ℝ} (hr : criticalRadius n < r) : ∃ ε > 0, HasWordCube n r ε := by
  obtain ⟨p, hp⟩ := exists_infinite_orbit_criticalRadius hn
  obtain ⟨v, w, d, ht, hv, hw⟩ := exists_frameTile_of_infinite_orbit
    (order_ne_zero_of_nonempty hn) hp (ε := (r - criticalRadius n) / 5) (by linarith)
  obtain ⟨a, b, ha, hb, hd⟩ := ht.exists_smul_add_smul
  have hdle : ‖d‖ ≤ ‖v‖ + ‖w‖ := by
    rw [hd]
    calc
      ‖a • v + b • w‖ ≤ ‖a • v‖ + ‖b • w‖ := norm_add_le _ _
      _ = a * ‖v‖ + b * ‖w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb.1]
      _ ≤ ‖v‖ + ‖w‖ := add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha.2)
        (mul_le_of_le_one_left (norm_nonneg _) hb.2)
  have hdne : d ≠ 0 := by
    intro hzero
    exact ht.nat_smul_ne 1 one_pos 0 0 (by simp [hzero])
  obtain ⟨A, hA⟩ := exists_wordFace_of_frameShift (v := w) (w := d) ht.shift_v
    (show ‖v‖ + ‖w‖ + ‖d‖ ≤ r - criticalRadius n by linarith)
  obtain ⟨B, hB⟩ := exists_wordFace_of_frameShift (v := v) (w := d) ht.shift_w
    (show ‖w‖ + ‖v‖ + ‖d‖ ≤ r - criticalRadius n by linarith)
  obtain ⟨D, hD⟩ := exists_wordFace_of_frameShift (v := v) (w := w) ht.shift_d
    (show ‖d‖ + ‖v‖ + ‖w‖ ≤ r - criticalRadius n by linarith)
  exact ⟨‖d‖, norm_pos_iff.2 hdne, p, v, w, d, A, B, D, hdle,
    ⟨hA, hB, hD, ht.exists_smul_add_smul, ht.nat_smul_ne⟩⟩

private def cubePaths (A B D : List Letter) : List (List Letter) :=
  [A ++ (B ++ D), A ++ (D ++ B), B ++ (A ++ D), B ++ (D ++ A), D ++ (A ++ B), D ++ (B ++ A)]

private theorem wordCube_iff_valid_cubePaths {n : ℕ} {r : ℝ} {p v w d : ℂ} {A B D : List Letter}
    (hA : ∀ z, globalWord n A z = z + v) (hB : ∀ z, globalWord n B z = z + w)
    (hD : ∀ z, globalWord n D z = z + d)
    (hspan : ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • v + b • w)
    (hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w) :
    WordCube n r p v w d A B D ↔ ∀ W ∈ cubePaths A B D, WordValid n r W p p := by
  delta cubePaths
  simp only [List.forall_mem_cons, wordValid_append_iff, hA, hB, hD]
  constructor
  · rintro ⟨⟨_, ha₀, ha₁, ha₂, ha₃⟩, ⟨_, hb₀, hb₁, hb₂, hb₃⟩, ⟨_, hd₀, hd₁, hd₂, hd₃⟩, _, _⟩
    simp only [add_right_comm] at *
    tauto
  · intro h
    refine ⟨⟨hA, ?_, ?_, ?_, ?_⟩, ⟨hB, ?_, ?_, ?_, ?_⟩, ⟨hD, ?_, ?_, ?_, ?_⟩, hspan, hne⟩ <;>
      simp only [add_right_comm] at * <;> tauto

private theorem hasWordCube_mono {n : ℕ} {r s ε : ℝ} (hrs : r ≤ s) (h : HasWordCube n r ε) :
    HasWordCube n s ε := by
  obtain ⟨p, v, w, d, A, B, D, hε, hcube⟩ := h
  have he {t : ℝ} := wordCube_iff_valid_cubePaths (r := t) (p := p) hcube.face_v.translate
    hcube.face_w.translate hcube.face_d.translate hcube.exists_smul_add_smul hcube.nat_smul_ne
  exact ⟨p, v, w, d, A, B, D, hε, he.2 fun W hW ↦ ((he.1 hcube) W hW).mono hrs⟩

/-- A word cube at the critical radius has a finitely isolated seed. -/
theorem WordCube.finitelyIsolated_criticalRadius {n : ℕ} {p v w d : ℂ} {A B D : List Letter}
    (h : WordCube n (criticalRadius n) p v w d A B D) :
    FinitelyIsolated n (criticalRadius n) p := by
  classical
  let R := criticalRadius n
  let W := cubePaths A B D
  choose T hT using fun w ↦ exists_wordTests n R w 1
  have hpaths {s : ℝ} {q : ℂ} :
      WordCube n s q v w d A B D ↔ ∀ l ∈ W, WordValid n s l q q :=
    wordCube_iff_valid_cubePaths h.face_v.translate h.face_w.translate h.face_d.translate
      h.exists_smul_add_smul h.nat_smul_ne
  refine ⟨W.toFinset.biUnion T, fun q hq ↦ ?_⟩
  by_contra hne
  have hmid (l : List Letter) (hl : l ∈ W) :
      WordValid n √(R ^ 2 - dist p q ^ 2 / 4) l ((p + q) / 2) ((p + q) / 2) := by
    have hpv := hpaths.1 h l hl
    have hqv : WordValid n R l q q := (hT l q).2 fun t ht ↦
      (hq t (Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 hl, ht⟩)).1 ((hT l p).1 hpv t ht)
    exact wordValid_midpoint hpv hqv
  have hR : 0 < R := zero_lt_one.trans (one_lt_of_infinite h.infinite_orbit)
  have hlt : √(R ^ 2 - dist p q ^ 2 / 4) < R := (Real.sqrt_lt' hR).2 (by
    have hdist : 0 < dist p q := dist_pos.2 (Ne.symm hne)
    nlinarith)
  have hinf := infinite_GG_of_infinite_orbit (hpaths.2 hmid).infinite_orbit
  exact hlt.not_ge (criticalRadius_le hinf)

/-- The seed of a critical word cube and the squared critical radius lie in the cyclotomic
field. -/
theorem WordCube.mem_cyclotomicField_and_sq_criticalRadius {n : ℕ} {p v w d : ℂ}
    {A B D : List Letter} (h : WordCube n (criticalRadius n) p v w d A B D) :
    p ∈ cyclotomicField n ∧ (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit h.infinite_orbit⟩
  exact mem_cyclotomicField_and_sq_of_finitelyIsolated hn h.finitelyIsolated_criticalRadius

/-- A word cube at the critical radius certifies an infinite orbit with an isolated seed. -/
theorem HasWordCube.criticalRadius_mem_infiniteIsolationRadii {n : ℕ} {ε : ℝ}
    (h : HasWordCube n (criticalRadius n) ε) : criticalRadius n ∈ infiniteIsolationRadii n := by
  obtain ⟨p, _, _, _, _, _, _, _, hc⟩ := h
  exact ⟨p, hc.finitelyIsolated_criticalRadius, hc.infinite_orbit⟩

/-- If cubes of some fixed positive width exist at every supercritical radius, the critical
radius admits a finitely isolated point in an infinite orbit. -/
theorem criticalRadius_mem_infiniteIsolationRadii_of_hasWordCube_forall_gt {n : ℕ}
    (h : ∃ ε > 0, ∀ r : ℝ, criticalRadius n < r → HasWordCube n r ε) :
    criticalRadius n ∈ infiniteIsolationRadii n := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := h (criticalRadius n + 1) (lt_add_one _)
  have hn : (infiniteRadii n).Nonempty := ⟨_, infinite_GG_of_infinite_orbit hc.infinite_orbit⟩
  exact (hasWordCube_criticalRadius_of_forall_gt hn hε h).criticalRadius_mem_infiniteIsolationRadii

/-- If cubes of some fixed positive width exist at every supercritical radius, the critical
radius is algebraic. -/
theorem isAlgebraic_criticalRadius_of_hasWordCube_forall_gt {n : ℕ}
    (h : ∃ ε > 0, ∀ r : ℝ, criticalRadius n < r → HasWordCube n r ε) :
    IsAlgebraic ℚ (criticalRadius n) := by
  exact isAlgebraic_of_mem_infiniteIsolationRadii
    (criticalRadius_mem_infiniteIsolationRadii_of_hasWordCube_forall_gt h)

/-- When infinite orbits exist, the critical radius either admits a finitely isolated point
in an infinite orbit or admits arbitrarily close supercritical word cubes whose possible widths
tend to zero at the critical radius. -/
theorem criticalRadius_mem_infiniteIsolationRadii_or_hasWordCube_width_tends_to_zero {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) :
    criticalRadius n ∈ infiniteIsolationRadii n ∨
      (∀ r : ℝ, criticalRadius n < r → ∃ ε > 0, HasWordCube n r ε) ∧
        ∀ ε > 0, ∃ s > criticalRadius n, ∀ r ≤ s, ¬ HasWordCube n r ε := by
  by_cases h : criticalRadius n ∈ infiniteIsolationRadii n
  · exact Or.inl h
  refine Or.inr ⟨fun _ ↦ hasWordCube_of_criticalRadius_lt hn, fun ε hε ↦ ?_⟩
  have hfail : ¬ ∀ r : ℝ, criticalRadius n < r → HasWordCube n r ε := fun hlarge ↦
    h (criticalRadius_mem_infiniteIsolationRadii_of_hasWordCube_forall_gt ⟨ε, hε, hlarge⟩)
  push Not at hfail
  obtain ⟨s, hs, hnot⟩ := hfail
  exact ⟨s, hs, fun r hrs hc ↦ hnot (hasWordCube_mono hrs hc)⟩

end TDCSG.Family

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Minimality

/-!
# Separation by common forward words

One word can drive the images of any distinct pair arbitrarily far apart.
On a compact set, finitely many words suffice at any fixed positive resolution.
-/

@[expose] public section

open Set

namespace TDCSG.Smoothing

variable {f g : ℝ → ℝ} {p q : ℂ}

/-- Apply twists in chronological order, using `false` for zero and `true` for one. -/
noncomputable def forwardWord (f g : ℝ → ℝ) : List Bool → ℂ → ℂ
  | [], z => z
  | false :: l, z => forwardWord f g l (twist 0 f z)
  | true :: l, z => forwardWord f g l (twist 1 g z)

theorem forwardWord_append (f g : ℝ → ℝ) (l m : List Bool) (p : ℂ) :
    forwardWord f g (l ++ m) p = forwardWord f g m (forwardWord f g l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih => cases b <;> simp only [List.cons_append, forwardWord, ih]

theorem forwardWord_injective (f g : ℝ → ℝ) (l : List Bool) :
    Function.Injective (forwardWord f g l) := by
  induction l with
  | nil => exact Function.injective_id
  | cons b l ih =>
    cases b
    · exact ih.comp (twist_injective 0 f)
    · exact ih.comp (twist_injective 1 g)

theorem continuous_forwardWord (hcf : Continuous f) (hcg : Continuous g) (l : List Bool) :
    Continuous (forwardWord f g l) := by
  induction l with
  | nil => exact continuous_id
  | cons b l ih =>
    cases b
    · exact ih.comp (continuous_twist hcf 0)
    · exact ih.comp (continuous_twist hcg 1)

theorem forwardOrbit_eq_range (f g : ℝ → ℝ) (p : ℂ) :
    forwardOrbit f g p = range (fun l ↦ forwardWord f g l p) := by
  have hF : Forward f g (range (fun l ↦ forwardWord f g l p)) := by
    constructor
    · rintro _ ⟨l, rfl⟩
      exact ⟨l ++ [false], forwardWord_append _ _ _ _ _⟩
    · rintro _ ⟨l, rfl⟩
      exact ⟨l ++ [true], forwardWord_append _ _ _ _ _⟩
  refine Subset.antisymm (hF.forwardOrbit_subset ⟨[], rfl⟩) ?_
  rintro _ ⟨l, rfl⟩
  suffices ∀ z ∈ forwardOrbit f g p, forwardWord f g l z ∈ forwardOrbit f g p from
    this p Reachable.seed
  induction l with
  | nil => exact fun _ hz ↦ hz
  | cons b l ih =>
    intro z hz
    cases b
    · exact ih _ (Reachable.left hz)
    · exact ih _ (Reachable.right hz)

private theorem phase_eq_one_of_bounded {t B : ℝ} {z w : ℂ} (hw : B < ‖w‖)
    (hb : ∀ k : ℕ, ‖phase t ^ k * z - w‖ ≤ B) : phase t = 1 := by
  by_contra hn
  let C := 2 / ‖phase t - 1‖ * ‖z‖
  obtain ⟨n, hn'⟩ := exists_nat_gt (C / (‖w‖ - B))
  have hlt := (div_lt_iff₀ (sub_pos.mpr hw)).mp hn'
  have hgeom : ‖(∑ k ∈ Finset.range n, phase t ^ k) * z‖ ≤ C := by
    rw [norm_mul, geom_sum_eq hn, norm_div]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  have hsum : ‖(∑ k ∈ Finset.range n, phase t ^ k) * z - n • w‖ ≤ n * B := by
    calc
      _ = ‖∑ k ∈ Finset.range n, (phase t ^ k * z - w)‖ := by
        rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range]
      _ ≤ ∑ _k ∈ Finset.range n, B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hb k)
      _ = _ := by simp
  have h := norm_le_norm_sub_add (n • w) ((∑ k ∈ Finset.range n, phase t ^ k) * z)
  rw [nsmul_eq_mul] at hsum
  rw [norm_sub_rev, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at h
  linarith

/-- If the second radius exceeds the separation bound, a single twist can keep
the pair within that bound forever only when their two radii agree. -/
theorem eq_radius_of_bounded_iterates {c : ℂ} {B : ℝ} (hi : InjOn f (Ioi 0))
    (hf : SmallTurns f) (hq : B < ‖q - c‖)
    (hb : ∀ k : ℕ, dist ((twist c f)^[k] p) ((twist c f)^[k] q) ≤ B) :
    ‖p - c‖ = ‖q - c‖ := by
  have h₀ : dist p q ≤ B := hb 0
  have hp : 0 < ‖p - c‖ := by
    apply norm_sub_pos_iff.mpr
    rintro rfl
    rw [dist_comm, dist_eq_norm] at h₀
    exact hq.not_ge h₀
  have hq' := (dist_nonneg.trans h₀).trans_lt hq
  let x := f ‖p - c‖
  let y := f ‖q - c‖
  have hphase : phase (x - y) = 1 := by
    apply phase_eq_one_of_bounded (z := p - c) hq
    intro k
    have hk := hb k
    rw [iterate_twist, iterate_twist, dist_eq_norm, add_sub_add_left_eq_sub,
      phase_nat_mul, phase_nat_mul] at hk
    have he : phase (x - y) * phase y = phase x := by rw [← phase_add, sub_add_cancel]
    calc
      _ = ‖(phase (x - y) ^ k * (p - c) - (q - c)) * phase y ^ k‖ := by simp
      _ = ‖phase x ^ k * (p - c) - phase y ^ k * (q - c)‖ := by
        rw [← he, mul_pow]
        congr 1
        ring
      _ ≤ _ := hk
  apply hi hp hq'
  change x = y
  by_contra hne
  have hx : |x| < 1 / 2 := (hf _ hp).2
  have hy : |y| < 1 / 2 := (hf _ hq').2
  linarith [one_le_abs_of_phase_eq_one (sub_ne_zero.mpr hne) hphase, abs_sub x y]

private theorem eq_of_bounded_words {B : ℝ} (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g) (hq : B + 1 < ‖q‖)
    (hb : ∀ l, dist (forwardWord f g l p) (forwardWord f g l q) ≤ B) :
    p = q := by
  have h₀ : ‖p‖ = ‖q‖ := by
    have hrep (k : ℕ) (z : ℂ) :
        forwardWord f g (List.replicate k false) z = (twist 0 f)^[k] z := by
      induction k generalizing z with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, forwardWord, ih, Function.iterate_succ_apply]
    have h := eq_radius_of_bounded_iterates (p := p) (q := q) (c := 0) (B := B) hif hf
      (by rw [sub_zero]; linarith) (fun k ↦ by rw [← hrep, ← hrep]; exact hb _)
    simpa using h
  have h₁ (z w : ℂ) (hw : ‖w‖ = ‖q‖)
      (h : ∀ l, dist (forwardWord f g l z) (forwardWord f g l w) ≤ B) :
      ‖z - 1‖ = ‖w - 1‖ := by
    have hrep (k : ℕ) (x : ℂ) :
        forwardWord f g (List.replicate k true) x = (twist 1 g)^[k] x := by
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, forwardWord, ih, Function.iterate_succ_apply]
    have ht := norm_le_norm_sub_add w 1
    rw [norm_one, hw] at ht
    exact eq_radius_of_bounded_iterates (B := B) hig hg (by linarith)
      (fun k ↦ by rw [← hrep, ← hrep]; exact h _)
  rcases eq_or_eq_conj_of_norm_eq_of_norm_sub_one_eq h₀ (h₁ p q rfl hb) with he | he
  · exact he
  have hnorm (z : ℂ) : ‖twist 0 f z‖ = ‖z‖ := by simpa using norm_twist_sub 0 f z
  have h₁' := h₁ (twist 0 f p) (twist 0 f q) (hnorm _) (fun l ↦ hb (false :: l))
  rcases eq_or_eq_conj_of_norm_eq_of_norm_sub_one_eq
      (by rw [hnorm, hnorm, h₀]) h₁' with he' | he'
  · exact twist_injective 0 f he'
  have hB : 0 ≤ B := dist_nonneg.trans (hb [])
  have hpos : 0 < ‖q‖ := by linarith
  have hp := norm_pos_iff.mp (h₀.symm ▸ hpos : 0 < ‖p‖)
  simp only [twist, sub_zero, zero_add, h₀, map_mul, ← he] at he'
  have hu := mul_right_cancel₀ hp he'
  exfalso
  apply hf.phase_pow_ne_one hpos (Or.inr rfl)
  have heq := Complex.mul_conj (phase (f ‖q‖))
  rw [← hu, Complex.normSq_eq_norm_sq, norm_phase] at heq
  rw [sq, heq]
  norm_num

/-- Distinct seeds have unbounded separation under the same forward words. -/
theorem exists_separating_forwardWord (hcf : Continuous f) (hcg : Continuous g)
    (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0)) (hf : SmallTurns f) (hg : SmallTurns g)
    (hpq : p ≠ q) (B : ℝ) :
    ∃ l, B < dist (forwardWord f g l p) (forwardWord f g l q) := by
  by_contra! hb
  have hB : 0 ≤ B := dist_nonneg.trans (hb [])
  have hd := dense_forwardOrbit q hcf hcg hif hig hf hg
  rw [forwardOrbit_eq_range] at hd
  obtain ⟨_, ⟨l, rfl⟩, hdist⟩ := hd.exists_dist_lt ((B + 2 : ℝ) : ℂ) zero_lt_one
  rw [dist_eq_norm] at hdist
  have ht := norm_le_norm_sub_add ((B + 2 : ℝ) : ℂ) (forwardWord f g l q)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ B + 2)] at ht
  apply hpq
  apply forwardWord_injective f g l
  apply eq_of_bounded_words (B := B) hif hig hf hg (by linarith)
  intro m
  simpa only [forwardWord_append] using hb (l ++ m)

/-- On a compact set, a finite menu of common words separates all pairs at a
chosen resolution by more than a prescribed observation threshold. -/
theorem exists_finite_separating_forwardWords {K : Set ℂ} {δ : ℝ}
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g) (hK : IsCompact K) (hδ : 0 < δ) (B : ℝ) :
    ∃ L : Finset (List Bool), ∀ p ∈ K, ∀ q ∈ K, δ ≤ dist p q →
      ∃ l ∈ L, B < dist (forwardWord f g l p) (forwardWord f g l q) := by
  let U (l : List Bool) := {x : ℂ × ℂ | B < dist (forwardWord f g l x.1) (forwardWord f g l x.2)}
  have ho (l) : IsOpen (U l) := by
    have hc := continuous_forwardWord hcf hcg l
    exact isOpen_lt continuous_const ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
  have hc : IsCompact (K ×ˢ K ∩ {x : ℂ × ℂ | δ ≤ dist x.1 x.2}) :=
    (hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hcover : K ×ˢ K ∩ {x : ℂ × ℂ | δ ≤ dist x.1 x.2} ⊆ ⋃ l, U l := by
    rintro ⟨p, q⟩ ⟨_, h⟩
    exact mem_iUnion.mpr (exists_separating_forwardWord hcf hcg hif hig hf hg
      (dist_pos.mp (hδ.trans_le h)) B)
  obtain ⟨L, hL⟩ := hc.elim_finite_subcover U ho hcover
  refine ⟨L, fun p hp q hq hd ↦ ?_⟩
  obtain ⟨l, hl, h⟩ := mem_iUnion₂.mp (hL (a := (p, q)) ⟨⟨hp, hq⟩, hd⟩)
  exact ⟨l, hl, h⟩

/-- A finite list of experiments localizes a seed in a compact set up to `δ`.
Each experiment starts from the same seed and measures its endpoint with error at most `E`. -/
theorem exists_finite_forwardWord_readout {K : Set ℂ} {δ : ℝ}
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g) (hK : IsCompact K) (hδ : 0 < δ) (E : ℝ) :
    ∃ L : Finset (List Bool), ∀ y : List Bool → ℂ, ∀ p ∈ K, ∀ q ∈ K,
      (∀ l ∈ L, dist (forwardWord f g l p) (y l) ≤ E) →
      (∀ l ∈ L, dist (forwardWord f g l q) (y l) ≤ E) → dist p q < δ := by
  obtain ⟨L, hL⟩ := exists_finite_separating_forwardWords hcf hcg hif hig hf hg hK hδ (E + E)
  refine ⟨L, fun y p hp q hq hpy hqy ↦ ?_⟩
  by_contra! h
  obtain ⟨l, hl, hlt⟩ := hL p hp q hq h
  exact hlt.not_ge ((dist_triangle_right _ _ (y l)).trans (add_le_add (hpy l hl) (hqy l hl)))

end TDCSG.Smoothing

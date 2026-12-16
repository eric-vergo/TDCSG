/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MovableCutSweep
public import TDCSG.Tensor.OrbitSweepRamsey

/-! # Sweeps on two copies of an infinite planar set -/

@[expose] public noncomputable section

open Set SignType

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.OrbitSweep

variable {m n : ℕ} {u c : ℂ} {S : Set ℂ}

private def cross (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

private def turn (x y z : ℂ) : ℝ := cross (y - x) (z - x)

private lemma cycle (x y z : ℂ) : turn x y z = turn y z x := by
  simp only [turn, cross, Complex.sub_re, Complex.sub_im]
  ring

private lemma swap (x y z : ℂ) : turn x y z = -turn y x z := by
  simp only [turn, cross, Complex.sub_re, Complex.sub_im]
  ring

private lemma parallel {x y z : ℂ} (hy : y ≠ 0) (ha : cross x y = 0) (hb : cross y z = 0) :
    cross x z = 0 := by
  by_contra! h
  apply hy
  apply Complex.ext
  · rw [Complex.zero_re, ← mul_eq_zero_iff_left h]
    unfold cross at *
    linear_combination z.re * ha + x.re * hb
  · rw [Complex.zero_im, ← mul_eq_zero_iff_left h]
    unfold cross at *
    linear_combination z.im * ha + x.im * hb

/-- If every earlier secant is parallel to every later transformed secant,
the middle secant must be parallel to its own transform. -/
private lemma transverse (hu : u.im ≠ 0) (x y : Fin 6 → ℂ) (hx : Function.Injective x)
    (hy : ∀ i j, y j - y i = u * (x j - x i)) :
    ∃ a b d e, a < b ∧ b < d ∧ d < e ∧ cross (x b - x a) (y e - y d) ≠ 0 := by
  by_contra! h
  have h₁ := h 0 1 2 3 (by decide) (by decide) (by decide)
  have h₂ := h 0 1 4 5 (by decide) (by decide) (by decide)
  have h₃ := h 2 3 4 5 (by decide) (by decide) (by decide)
  have h₄ : cross (y 5 - y 4) (x 1 - x 0) = 0 := by
    unfold cross at *
    linear_combination -h₂
  have hn : u ≠ 0 := fun e ↦ hu (by rw [e, Complex.zero_im])
  have hx' {i j : Fin 6} (hne : i ≠ j) : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hne)
  have hd : y 5 - y 4 ≠ 0 := by
    rw [hy]
    exact mul_ne_zero hn (hx' (by decide))
  have hz := parallel (hx' (by decide)) (parallel hd h₃ h₄) h₁
  rw [hy] at hz
  apply mul_ne_zero hu (Complex.normSq_pos.mpr (hx' (i := 3) (j := 2) (by decide))).ne'
  simp only [cross, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at hz ⊢
  linear_combination hz

private abbrev Color := SignType × SignType × SignType

private def color {ι : Type} (x y : ι → ℂ) (i j k : ι) : Color :=
  (sign (turn (x i) (x j) (y k)), sign (turn (x i) (y j) (y k)), sign ((y k).re - (x i).re))

private lemma nonzero (hm : 6 ≤ m) (hu : u.im ≠ 0) (x y : Fin m → ℂ)
    (hx : Function.Injective x) (hy : ∀ i j, y j - y i = u * (x j - x i))
    {s t r : SignType} (hc : ∀ i j k, i < j → j < k → color x y i j k = (s, t, r)) :
    s ≠ 0 ∧ t ≠ 0 ∧ r ≠ 0 := by
  let f : Fin 6 → Fin m := Fin.castLE hm
  obtain ⟨a, b, d, e, hab, hbd, hde, h⟩ := transverse hu (x ∘ f) (y ∘ f)
    (hx.comp (Fin.castLE_injective hm)) (fun _ _ ↦ hy _ _)
  have h₁ := hc (f a) (f b) (f d) hab hbd
  have h₂ := hc (f a) (f b) (f e) hab (hbd.trans hde)
  have h₃ := hc (f a) (f d) (f e) (hab.trans hbd) hde
  have h₄ := hc (f b) (f d) (f e) hbd hde
  simp only [color, Prod.mk.injEq] at h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h
  refine ⟨fun hs ↦ h ?_, fun ht ↦ h ?_, fun hr ↦ h ?_⟩
  · have h₅ := sign_eq_zero_iff.mp (h₁.1.trans hs)
    have h₆ := sign_eq_zero_iff.mp (h₂.1.trans hs)
    simp only [turn, cross, Complex.sub_re, Complex.sub_im] at h₅ h₆ ⊢
    linear_combination h₆ - h₅
  · have h₅ := sign_eq_zero_iff.mp (h₃.2.1.trans ht)
    have h₆ := sign_eq_zero_iff.mp (h₄.2.1.trans ht)
    simp only [turn, cross, Complex.sub_re, Complex.sub_im] at h₅ h₆ ⊢
    linear_combination h₅ - h₆
  · have h₅ := sub_eq_zero.mp (sign_eq_zero_iff.mp (h₁.2.2.trans hr))
    have h₆ := sub_eq_zero.mp (sign_eq_zero_iff.mp (h₂.2.2.trans hr))
    have h₇ := sub_eq_zero.mp (sign_eq_zero_iff.mp (h₄.2.2.trans hr))
    simp [cross, h₅, h₆, h₇.symm.trans h₆]

/-- Read a block forwards or backwards to make its turns positive. -/
private lemma orient {P Q : Fin m → ℂ} {s : SignType} (hs : s ≠ 0)
    (hc : ∀ i j k, i < j → sign (turn (P i) (P j) (Q k)) = s) :
    ∃ f : Fin m → Fin m, ∀ i j k, i < j → 0 < turn (P (f i)) (P (f j)) (Q k) := by
  rcases s.trichotomy with h | h | h
  · refine ⟨Fin.rev, fun i j k hij ↦ ?_⟩
    rw [swap, neg_pos]
    exact sign_eq_neg_one_iff.mp ((hc _ _ k (Fin.rev_lt_rev.mpr hij)).trans h)
  · exact (hs h).elim
  · exact ⟨id, fun i j k hij ↦ sign_eq_one_iff.mp ((hc i j k hij).trans h)⟩

private def slope (x y : ℂ) := (x.im - y.im) / (y.re - x.re)

private def level (x y : ℂ) := x.im + slope x y * x.re

private lemma above {x y z : ℂ} (h : x.re < y.re) (ht : 0 < turn x y z) :
    level x y < z.im + slope x y * z.re := by
  simp only [turn, cross, Complex.sub_re, Complex.sub_im] at ht
  have he : slope x y * (y.re - x.re) = x.im - y.im :=
    div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr h).le
  unfold level
  linear_combination ht - (z.re - x.re) * he

private lemma below {x y z : ℂ} (h : x.re < y.re) (ht : 0 < turn x z y) :
    z.im + slope x y * z.re < level x y := by
  simp only [turn, cross, Complex.sub_re, Complex.sub_im] at ht
  have he : slope x y * (y.re - x.re) = x.im - y.im :=
    div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr h).le
  unfold level
  linear_combination ht - (x.re - z.re) * he

/-- Chords joining even positions certify the cuts on odd positions. -/
private lemma ordered (P Q : Fin (2 * n) → ℂ) (hp : ∀ i, P i ∈ S) (hq : ∀ i, Q i ∈ S)
    (hl : ∀ i j, (P i).re < (Q j).re)
    (hP : ∀ i j k, i < j → 0 < turn (P i) (P j) (Q k))
    (hQ : ∀ i j k, i < j → 0 < turn (Q i) (Q j) (P k)) :
    ∃ (p : Fin n × Bool → ℂ) (a h : Fin n → ℝ), Sweep p a h ∧ ∀ i, p i ∈ S := by
  let ev (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let od (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
  refine ⟨fun (i, b) ↦ if b then P (od i) else Q (od i), fun i ↦ slope (P (ev i)) (Q (ev i)),
    fun i ↦ level (P (ev i)) (Q (ev i)), ⟨fun _ ↦ hl _ _, ?_⟩, ?_⟩
  · intro k i
    by_cases hik : i < k
    · have hj : od i < ev k := by simp only [od, ev, Fin.lt_def]; omega
      simp only [hik, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      constructor
      · apply below (hl _ _)
        rw [cycle]
        exact hQ _ _ _ hj
      · apply above (hl _ _)
        rw [← cycle (P (od i))]
        exact hP _ _ _ hj
    · have hj : ev k < od i := by simp only [od, ev, Fin.lt_def]; omega
      simp only [hik, decide_false, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      exact ⟨below (hl _ _) (hP _ _ _ hj), above (hl _ _) (by rw [cycle]; exact hQ _ _ _ hj)⟩
  · rintro ⟨i, _ | _⟩
    · exact hq _
    · exact hp _

private lemma blocks (hm : 4 * n + 1 ≤ m) (x y : Fin m → ℂ) (hx : ∀ i, x i ∈ S)
    (hy : ∀ i, y i ∈ S) {s t r : SignType} (hs : s ≠ 0) (ht : t ≠ 0) (hr : r ≠ 0)
    (hc : ∀ i j k, i < j → j < k → color x y i j k = (s, t, r)) :
    ∃ (p : Fin n × Bool → ℂ) (a h : Fin n → ℝ), Sweep p a h ∧ ∀ i, p i ∈ S := by
  let A (i : Fin (2 * n)) : Fin m := ⟨i.val, by omega⟩
  let B (i : Fin (2 * n)) : Fin m := ⟨2 * n + 1 + i.val, by omega⟩
  let d : Fin m := ⟨2 * n, by omega⟩
  have ha (i) : A i < d := i.isLt
  have hb (i) : d < B i := by simp only [B, d, Fin.lt_def]; omega
  have hab (i j) : A i < B j := (ha i).trans (hb j)
  have hh (i j k) (hij : i < j) (hjk : j < k) := hc i j k hij hjk
  simp only [color, Prod.mk.injEq] at hh
  obtain ⟨f, hf⟩ := orient (P := x ∘ A) (Q := y ∘ B) hs
    (fun i j k hij ↦ (hh _ _ _ hij (hab j k)).1)
  obtain ⟨g, hg⟩ := orient (P := y ∘ B) (Q := x ∘ A) ht (by
    intro i j k hij
    rw [← cycle ((x ∘ A) k)]
    exact (hh _ _ _ (hab k i) (show B i < B j by simp only [B, Fin.lt_def]; omega)).2.1)
  have hl (i j) : sign ((y (B j)).re - (x (A i)).re) = r :=
    (hh _ _ _ (ha i) (hb j)).2.2
  rcases r.trichotomy with h | h | h
  · exact ordered (y ∘ B ∘ g) (x ∘ A ∘ f) (fun _ ↦ hy _) (fun _ ↦ hx _)
      (fun i j ↦ sub_neg.mp (sign_eq_neg_one_iff.mp ((hl (f j) (g i)).trans h)))
      (fun i j k ↦ hg i j (f k)) (fun i j k ↦ hf i j (g k))
  · exact (hr h).elim
  · exact ordered (x ∘ A ∘ f) (y ∘ B ∘ g) (fun _ ↦ hx _) (fun _ ↦ hy _)
      (fun i j ↦ sub_pos.mp (sign_eq_one_iff.mp ((hl (f i) (g j)).trans h)))
      (fun i j k ↦ hf i j (g k)) (fun i j k ↦ hg i j (f k))

/-- Any infinite set and its image by a similarity with nonreal multiplier
support sweeps of every finite length. No general position assumption is needed. -/
theorem exists_sweep (hS : S.Infinite) (hu : u.im ≠ 0) (n : ℕ) :
    ∃ (p : Fin n × Bool → ℂ) (a h : Fin n → ℝ), Sweep p a h ∧
      ∀ i, p i ∈ S ∪ (fun x ↦ c + u * (x - c)) '' S := by
  let z (i : ℕ) : ℂ := hS.natEmbedding S i
  let R (x : ℂ) := c + u * (x - c)
  obtain ⟨g, ⟨s, t, r⟩, hg, hc⟩ := SweepRamsey.triples (color z (R ∘ z)) (max 6 (4 * n + 1))
  let x := z ∘ g
  let y := R ∘ x
  have hx : Function.Injective x :=
    Subtype.val_injective.comp ((hS.natEmbedding S).injective.comp hg.injective)
  have hy (i j) : y j - y i = u * (x j - x i) := by
    simp only [y, Function.comp_apply, R]
    ring
  obtain ⟨hs, ht, hr⟩ := nonzero (le_max_left _ _) hu x y hx hy hc
  exact blocks (le_max_right _ _) x y (fun i ↦ Or.inl ((hS.natEmbedding S) (g i)).property)
    (fun i ↦ Or.inr ⟨x i, ((hS.natEmbedding S) (g i)).property, rfl⟩) hs ht hr hc

end TDCSG.Tensor.CrossingPower.CutSynthesis.OrbitSweep

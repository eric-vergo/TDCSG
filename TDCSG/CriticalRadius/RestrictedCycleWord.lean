/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.LocalCopy

/-!
# A common boundary for substituted switches

An even path from a shifted half-root to a generating rotation of it
gives a palindromic replacement for every switch. All replacements
start and finish with the same switch, regardless of their interiors.
-/

@[expose] public section

open Complex Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.RestrictedCycle

open FoldedWalk

/-- A folded walk with both endpoints specified. -/
def Walk (n : ℕ) (R : ℝ) (w : List ℕ) (z t : ℂ) : Prop :=
  FoldedWalk.WordValid n R w z ∧ word n w z = t

/-- The folded coordinate for the reversed cyclic order. -/
noncomputable def chart (c y : ℂ) : ℂ := 1 / 2 + c - 2 * c * conj y

/-- Each legal switch is replaced by a valid word between its two chart images. -/
def Replaces (n : ℕ) (R : ℝ) (c : ℂ) (σ : ℕ → List ℕ) : Prop :=
  ∀ i z, ‖z‖ ≤ R → ‖step n i z‖ ≤ R →
    Walk n R (σ i) (chart c z) (chart c (step n i z))

variable {n n' i j k : ℕ} {r R : ℝ} {w v : List ℕ} {z x t c : ℂ}

/-- Concatenating two valid walks checks the common endpoint only once. -/
theorem Walk.append (h : Walk n r w z x) (h' : Walk n r v x t) :
    Walk n r (w ++ v) z t := by
  induction w generalizing z with
  | nil => exact (show x = z from h.2.symm) ▸ h'
  | cons i w ih =>
    obtain ⟨hv, he⟩ := ih (z := step n i z) ⟨h.1.2, h.2⟩
    exact ⟨⟨h.1.1, hv⟩, he⟩

/-- A walk can be traversed backwards since each switch is an involution. -/
theorem Walk.reverse (h : Walk n r w z t) : Walk n r w.reverse t z := by
  induction w generalizing z with
  | nil =>
    have he : z = t := h.2
    subst t
    exact h
  | cons i w ih =>
    rw [List.reverse_cons]
    have hw : Walk n r w (step n i z) t := ⟨h.1.2, h.2⟩
    apply (ih hw).append
    have he : step n i (step n i z) = z := by simp [step_apply]
    exact ⟨⟨hw.1.norm_le, by rw [wordValid_nil, he]; exact h.1.norm_le⟩, he⟩

/-- Rotating every position adds the same index to all switch directions. -/
theorem Walk.rotate (h : Walk n r w z t) (k : ℕ) :
    Walk n r (w.map (k + ·)) (zeta n ^ k * z) (zeta n ^ k * t) := by
  have hz : ‖zeta n ^ k * z‖ ≤ r := by
    rw [norm_mul, LocalCopy.norm_zeta_pow, one_mul]
    exact h.1.norm_le
  induction w generalizing z with
  | nil =>
    have he : z = t := h.2
    subst t
    exact ⟨hz, rfl⟩
  | cons i w ih =>
    have hw : Walk n r w (step n i z) t := ⟨h.1.2, h.2⟩
    have ha := ih hw (by rw [norm_mul, LocalCopy.norm_zeta_pow, one_mul]; exact hw.1.norm_le)
    rw [show zeta n ^ k * step n i z = step n (k + i) (zeta n ^ k * z) by
      simp [pow_add, mul_sub]] at ha
    exact ⟨⟨hz, ha.1⟩, ha.2⟩

/-- The same offset appears at both endpoints of an even walk. -/
theorem Walk.shift (h : Walk n r w z t) (hw : Even w.length) (hx : ‖x‖ ≤ R - r) :
    Walk n R w (z + x) (t + x) := by
  refine ⟨?_, by rw [LocalCopy.word_add, hw.neg_one_pow, one_mul, h.2]⟩
  simpa only [add_sub_cancel] using LocalCopy.wordValid_add h.1 hx

private theorem chain (h : Walk n r (j :: w) z (zeta n ^ n' * z))
    (he : Even (j :: w).length) (m : ℕ) :
    ∃ u : List ℕ, Even (j :: u).length ∧
      Walk n r (j :: u) z ((zeta n ^ n') ^ (m + 1) * z) := by
  induction m with
  | zero => exact ⟨w, he, by simpa using h⟩
  | succ m ih =>
    obtain ⟨u, hu, hv⟩ := ih
    have hr := h.rotate (n' * (m + 1))
    rw [pow_mul, ← mul_assoc, ← pow_succ] at hr
    refine ⟨u ++ (j :: w).map (n' * (m + 1) + ·), ?_, hv.append hr⟩
    change Even ((j :: u) ++ _).length
    rw [List.length_append, List.length_map]
    exact hu.add he

private theorem mirror (h : Walk n r w (1 / 2 + c) (zeta n ^ j * (1 / 2 + c)))
    (he : Even w.length) (hij : zeta n ^ j = conj (zeta n ^ i))
    (hfit : ‖2 * c‖ * R ≤ R - r)
    (hz : ‖z‖ ≤ R) (ht : ‖step n i z‖ ≤ R) :
    Walk n R (w ++ [j] ++ w.reverse) (chart c z) (chart c (step n i z)) := by
  let f (y : ℂ) := -(2 * c) * conj y
  have hf (y : ℂ) (hy : ‖y‖ ≤ R) : ‖f y‖ ≤ R - r := by
    rw [show f y = _ from rfl, norm_mul, norm_neg, norm_conj]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans hfit
  have hw := h.shift he (hf z hz)
  have hv := h.shift he (hf _ ht)
  have hd : step n j (zeta n ^ j * (1 / 2 + c) + f z) =
      zeta n ^ j * (1 / 2 + c) + f (step n i z) := by
    simp only [step_apply, f, hij, map_sub]
    ring
  have hs : Walk n R [j] (zeta n ^ j * (1 / 2 + c) + f z)
      (zeta n ^ j * (1 / 2 + c) + f (step n i z)) :=
    ⟨⟨hw.reverse.1.norm_le, by rw [wordValid_nil, hd]; exact hv.reverse.1.norm_le⟩, hd⟩
  simpa only [chart, f, neg_mul, sub_eq_add_neg] using (hw.append hs).append hv.reverse

/-- Concatenate rotated copies of one bridge, switch at the desired
orientation and traverse the same bridge chain backwards. -/
theorem exists_replacements (h : Walk n r (j :: w) (1 / 2 + c) (zeta n ^ k * (1 / 2 + c)))
    (he : Even (j :: w).length)
    (hgen : ∀ i : ℕ, ∃ m : ℕ, (zeta n ^ k) ^ (m + 1) = conj (zeta n ^ i))
    (hfit : ‖2 * c‖ * R ≤ R - r) :
    ∃ σ : ℕ → List ℕ, (∀ i, ∃ u : List ℕ, σ i = j :: (u ++ [j]) ∧
      (σ i).reverse = σ i ∧ Odd (σ i).length) ∧ Replaces n R c σ := by
  choose m hm using hgen
  choose u hu hv using fun i ↦ chain h he (m i)
  let l (i : ℕ) := j :: u i
  let b (i : ℕ) := k * (m i + 1)
  refine ⟨fun i ↦ l i ++ [b i] ++ (l i).reverse, fun i ↦ ?_, fun i z hz ht ↦ ?_⟩
  · refine ⟨u i ++ [b i] ++ (u i).reverse, by simp [l], by simp, ?_⟩
    simp only [List.length_append, List.length_reverse, List.length_singleton]
    exact ⟨(l i).length, by omega⟩
  · have hh := hv i
    rw [← pow_mul] at hh
    exact mirror hh (hu i) (by rw [pow_mul]; exact hm i) hfit hz ht

/-- The same substitution transports all intermediate tests of any finite word. -/
theorem Replaces.walk {σ : ℕ → List ℕ} (h : Replaces n R c σ)
    (hmap : ∀ y, ‖y‖ ≤ R → ‖chart c y‖ ≤ R)
    (hw : Walk n R w z t) :
    Walk n R (w.flatMap σ) (chart c z) (chart c t) := by
  induction w generalizing z with
  | nil =>
    have he : z = t := hw.2
    subst t
    exact ⟨hmap z hw.1.norm_le, rfl⟩
  | cons i w ih =>
    have hv : Walk n R w (step n i z) t := ⟨hw.1.2, hw.2⟩
    exact (h i z hw.1.norm_le hv.1.norm_le).append (ih hv)

end TDCSG.CriticalRadius.RestrictedCycle

end

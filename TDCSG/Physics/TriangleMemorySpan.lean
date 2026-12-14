/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TriangleMemoryOrbit

/-!
# Finite interpolation of the occupation sectors

An ordered list of linear factors can be split arbitrarily across the two
words in a Knill–Laflamme test. Adjoining the first word conjugates its
factors, without changing which occupations they remove.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TriangleMemory

open scoped ComplexConjugate

variable {k : ℕ}

/-- Coefficients available for a prescribed output shift and length cap. -/
def samples (k : ℕ) (s : Site) (L : ℕ) : Submodule ℂ (Config k → ℂ) :=
  Submodule.span ℂ {f | ∃ w : Word, shift w = s ∧ w.length ≤ L ∧ f = coeff w}

/-- Two turns visit all sites. Finish with up to two more turns. -/
def cost (s : Site) := 2 + (s - 2).val

private theorem route (s : Site) :
    ∃ t : Word, 1 + (1 + shift t) = s ∧ 2 + t.length = cost s ∧
      ∀ x : Config k, coeff t x = (u ^ k) ^ t.length := by
  fin_cases s
  · exact ⟨[false], rfl, rfl, by simp [coeff_left]⟩
  · exact ⟨[false, false], rfl, rfl, by simp [coeff_left, sq]⟩
  · exact ⟨[], rfl, rfl, by simp⟩

private theorem repeat_shift (n : ℕ) (w : Word) :
    shift (List.replicate n true ++ w) = shift w := by
  induction n <;> simp_all [List.replicate_succ, shift]

private theorem repeat_coeff (n : ℕ) (w : Word) (x : Config k) :
    coeff (List.replicate n true ++ w) x = (z ^ occ x 0) ^ n * coeff w x := by
  induction n <;> simp_all [List.replicate_succ, coeff_right, pow_succ', mul_assoc]

private def mon (a b c : ℕ) (x : Config k) :=
  (z ^ occ x 0) ^ a * (z ^ occ x 1) ^ b * (z ^ occ x 2) ^ c

private theorem mon_mem {s : Site} {L a b c : ℕ} (h : cost s + (a + b + c) ≤ L) :
    mon a b c ∈ samples k s L := by
  obtain ⟨t, ht, hl, he⟩ := route (k := k) s
  let w := List.replicate a true ++ false ::
    (List.replicate b true ++ false :: (List.replicate c true ++ t))
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply ((samples k s L).smul_mem_iff (pow_ne_zero (cost s) (pow_ne_zero k hu))).mp
  apply Submodule.subset_span
  refine ⟨w, by simp only [w, repeat_shift, shift, ht], ?_, ?_⟩
  · simp [w]; omega
  · funext x
    simp only [w, repeat_coeff, coeff_left, he, occ_rot, add_zero, Pi.smul_apply, smul_eq_mul,
      mon, ← hl, pow_add, show (1 + 1 : Site) = 2 by rfl]
    ring

/-- The factor indexed by `(s,n)` kills precisely the strings with count `n` at `s`. -/
def test (l : List (Site × ℕ)) (x : Config k) : ℂ :=
  (l.map fun p ↦ z ^ occ x p.1 - z ^ p.2).prod

private theorem test_mul {s : Site} {L : ℕ} (l : List (Site × ℕ)) (a b c : ℕ)
    (h : cost s + (a + b + c) + l.length ≤ L) :
    (fun x ↦ mon a b c x * test l x) ∈ samples k s L := by
  induction l generalizing a b c with
  | nil =>
    simpa [test] using mon_mem (k := k) (s := s) (L := L)
      (a := a) (b := b) (c := c) (by simpa using h)
  | cons p l ih =>
    simp only [List.length_cons] at h
    obtain ⟨i, n⟩ := p
    have hz := (samples k s L).smul_mem (z ^ n) (ih a b c (by omega))
    have hadd : (fun x ↦ mon a b c x * z ^ occ x i * test l x) ∈ samples k s L := by
      rcases (show ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
      · convert ih (a + 1) b c (by omega) using 1
        funext x; simp only [mon, pow_succ]; ring
      · convert ih a (b + 1) c (by omega) using 1
        funext x; simp only [mon, pow_succ]; ring
      · convert ih a b (c + 1) (by omega) using 1
        funext x; simp [mon, pow_succ, mul_assoc]
    convert (samples k s L).sub_mem hadd hz using 1
    funext x; simp [test]; ring

theorem test_mem {s : Site} {L : ℕ} (l : List (Site × ℕ)) (r : Site)
    (h : cost s + l.length ≤ L) :
    (fun x ↦ test l (rot r x)) ∈ samples k s L := by
  let l' := l.map fun p ↦ (r + p.1, p.2)
  have he := test_mul (k := k) (s := s) (L := L) l' 0 0 0 (by simpa [l'] using h)
  simpa [mon, test, occ_rot, l', Function.comp_def] using he

/-- Triangular Vandermonde interpolation uses exactly one factor per slot. -/
def factors (p : Counts) : List (Site × ℕ) :=
  (List.range (p 0)).map (0, ·) ++ (List.range (p 1)).map (1, ·) ++
    (List.range (p 2)).map (2, ·)

@[simp] theorem length_factors (x : Config k) : (factors (occ x)).length = k := by
  simpa [factors, Fin.sum_univ_three, add_assoc] using occ_sum x

private theorem mem_factors (p : Counts) (s : Site) (i : ℕ) :
    (s, i) ∈ factors p ↔ i < p s := by
  fin_cases s <;> simp [factors]

theorem test_ne_iff (x y : Config k) :
    test (factors (occ x)) y ≠ 0 ↔ occ y = occ x := by
  have hz : test (factors (occ x)) y = 0 ↔ ∃ s, occ y s < occ x s := by
    rw [test, List.prod_eq_zero_iff, List.mem_map]
    constructor
    · rintro ⟨⟨s, n⟩, h, he⟩
      have hn : occ y s = n := z_pow_injective (sub_eq_zero.mp he)
      exact ⟨s, hn.symm ▸ (mem_factors _ _ _).mp h⟩
    · rintro ⟨s, hs⟩
      exact ⟨(s, occ y s), (mem_factors _ _ _).mpr hs, sub_self _⟩
  rw [ne_eq, hz]
  constructor
  · intro h
    have hle (s : Site) (_ : s ∈ Finset.univ) : occ x s ≤ occ y s :=
      le_of_not_gt fun hs ↦ h ⟨s, hs⟩
    exact funext fun s ↦ ((Finset.sum_eq_sum_iff_of_le hle).mp
      ((occ_sum x).trans (occ_sum y).symm) s (Finset.mem_univ _)).symm
  · intro he
    simp [he]

theorem test_eq (l : List (Site × ℕ)) {x y : Config k} (h : occ x = occ y) :
    test l x = test l y := by simp [test, h]

/-- Indicator of one occupancy. -/
def mask (p : Counts) (x : Config k) : ℂ := if occ x = p then 1 else 0

theorem mask_mem {s : Site} {L : ℕ} (h : cost s + k ≤ L) (x : Config k) :
    mask (occ x) ∈ samples k s L := by
  apply ((samples k s L).smul_mem_iff ((test_ne_iff x x).mpr rfl)).mp
  convert test_mem (k := k) (s := s) (L := L) (factors (occ x)) 0 (by simpa using h) using 1
  funext y
  by_cases he : occ y = occ x
  · simp [mask, he, test_eq _ he]
  · simp [mask, he, not_ne_iff.mp (mt (test_ne_iff x y).mp he)]

/-- The indicators generate every function constant on each occupation sector. -/
theorem of_masks {M : Submodule ℂ (Config k → ℂ)} (hm : ∀ x : Config k, mask (occ x) ∈ M)
    {f : Config k → ℂ} (hf : ∀ x y, occ x = occ y → f x = f y) : f ∈ M := by
  let S := Finset.univ.image (occ (k := k))
  have hs (p : Counts) (hp : p ∈ S) : (fun x ↦ if occ x = p then f x else 0) ∈ M := by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hp
    convert M.smul_mem (f y) (hm y) using 1
    funext x; by_cases he : occ x = occ y <;> simp [mask, he, fun ha ↦ hf x y ha]
  convert M.sum_mem hs using 1
  funext x
  simp [Finset.sum_apply, S]

/-- Exact span in a single shift, including the diagonal shift zero. -/
theorem mem_samples_iff {s : Site} {L : ℕ} (h : cost s + k ≤ L) (f : Config k → ℂ) :
    f ∈ samples k s L ↔ ∀ x y, occ x = occ y → f x = f y := by
  constructor
  · intro hf
    unfold samples at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨w, -, -, rfl⟩ := hg
      exact fun _ _ ↦ coeff_eq w
    | zero => simp
    | add g i _ _ hg hi => exact fun x y e ↦ by simp [hg x y e, hi x y e]
    | smul a g _ hg => exact fun x y e ↦ by simp [hg x y e]
  · exact of_masks (mask_mem h)

end TDCSG.Physics.TriangleMemory

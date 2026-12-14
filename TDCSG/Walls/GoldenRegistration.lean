/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenCorrelation
public import TDCSG.Walls.PenroseGeneric
public import Mathlib.Data.ZMod.Basic

/-!
# Arithmetic of registered fivefold cuts

A translated marker edge can coincide with a target line only at a prescribed
trace of a label in a permitted residue. The five required residues form an
affine progression. A missing residue forces that progression to be constant,
in which case the internal shift itself is an internal label.
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.GoldenRegistration

open Label

/-- Doubled projection on the normal of the indicated family of edges. -/
noncomputable def component (u : ℂ) (j : Fin 5) : ℝ := 2 * (u * conj (dir j)).re

/-- Golden integer of residue twice the specified label weight, reducing φ to 3. -/
def TraceAt (t : ℝ) (r : ZMod 5) : Prop :=
  ∃ m n : ℤ, t = m + n * φ ∧ (m : ZMod 5) + 3 * n = 2 * r

/-- In every direction a translated marker side line has the desired support.
The label includes the incident target vertex and subtracts the registration. -/
def Available (S : Set (ZMod 5)) (u : ℂ) : Prop :=
  ∀ j, ∃ a : Label, (weight a : ZMod 5) ∈ S ∧
    component (internal a) j = component u j + Real.sqrt 5

/-- A trace specifies its residue uniquely. -/
theorem TraceAt.unique {t : ℝ} {r s : ZMod 5} (hr : TraceAt t r) (hs : TraceAt t s) :
    r = s := by
  obtain ⟨m, n, hm, hr⟩ := hr
  obtain ⟨p, q, hp, hs⟩ := hs
  have h := hm.symm.trans hp
  have hn : n = q := by
    by_contra he
    apply Real.goldenRatio_irrational.ne_rat (((p : ℚ) - m) / (n - q))
    push_cast
    exact (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast he))).mpr (by linarith)
  subst q
  have : m = p := by exact_mod_cast add_right_cancel h
  subst p
  exact (by decide : ∀ a b : ZMod 5, 2 * a = 2 * b → a = b) _ _ (hr.symm.trans hs)

private theorem pair (a : Label) :
    component (internal a) 0 =
      (2 * a 0 - a 3 - a 2 : ℤ) + ((a 3 + a 2 - a 1 - a 4 : ℤ) : ℝ) * φ ∧
    component (internal a) 1 =
      (2 * a 3 - a 0 - a 1 : ℤ) + ((a 0 + a 1 - a 4 - a 2 : ℤ) : ℝ) * φ := by
  have f (j : Fin 5) : component (internal a) j =
      ∑ i, (a i : ℝ) * (2 * (dir (i + i - j)).re) := by
    change 2 * ((∑ i, (a i : ℂ) * dir i ^ 2) * _).re = _
    rw [Finset.sum_mul, re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sq, ← dir_add, mul_assoc, dir_mul_conj_dir, mul_re, intCast_re, intCast_im]
    ring
  have v (i : Fin 5) : 2 * (dir i).re = ![2, φ - 1, -φ, -φ, φ - 1] i := by
    fin_cases i <;> norm_num [dir, re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four] <;>
      ring
  simp only [f, Fin.sum_univ_five, v]
  norm_num
  constructor <;> ring

private theorem step (u : ℂ) (j : Fin 5) :
    component u (j + 2) = (φ - 1) * component u (j + 1) - component u j := by
  have h : dir (j + 2) + dir j = ((φ : ℂ) - 1) * dir (j + 1) := by
    have e : dir 1 + dir 4 = (φ : ℂ) - 1 := by simpa [dir] using zeta_add_zeta_pow_four
    rw [← e, add_mul, ← dir_add, ← dir_add, show 1 + (j + 1) = j + 2 by revert j; decide,
      show 4 + (j + 1) = j by revert j; decide]
  have he := congrArg (fun z ↦ (u * conj z).re) h
  simp only [map_add, map_mul, map_sub, map_one, conj_ofReal, mul_add, add_re] at he
  rw [mul_left_comm, mul_re ((φ : ℂ) - 1), sub_re, sub_im, ofReal_re, ofReal_im, one_re,
    one_im] at he
  unfold component
  linarith

private theorem trace_step {x y : ℝ} {r s : ZMod 5} (hx : TraceAt x r) (hy : TraceAt y s) :
    TraceAt ((φ - 1) * y - x) (2 * s - r) := by
  obtain ⟨a, b, rfl, hr⟩ := hx
  obtain ⟨c, d, rfl, hs⟩ := hy
  refine ⟨d - c - a, c - b, ?_, ?_⟩
  · push_cast
    linear_combination (d : ℝ) * Real.goldenRatio_sq
  · push_cast
    have e : (5 : ZMod 5) = 0 := by decide
    linear_combination 2 * hs - hr - (d : ZMod 5) * e

/-- The two adjacent traces determine all five residues. -/
theorem progression {u : ℂ} {r s : ZMod 5} (h₀ : TraceAt (component u 0) r)
    (h₁ : TraceAt (component u 1) s) (j : Fin 5) :
    TraceAt (component u j) (r + j.val * (s - r)) := by
  have go (i : Fin 5) {a b : ZMod 5}
      (ha : TraceAt (component u i) a) (hb : TraceAt (component u (i + 1)) b) :
      TraceAt (component u (i + 2)) (2 * b - a) := by
    rw [step]
    exact trace_step ha hb
  have h₂ := go 0 h₀ h₁
  have h₃ := go 1 h₁ h₂
  have h₄ := go 2 h₂ h₃
  fin_cases j
  · simpa using h₀
  · simpa using h₁
  · convert h₂ using 1
    · rfl
    change r + 2 * (s - r) = _
    ring
  · convert h₃ using 1
    · rfl
    change r + 3 * (s - r) = _
    ring
  · convert h₄ using 1
    · rfl
    change r + 4 * (s - r) = _
    ring

/-- Every internal label supplies five equal trace residues. -/
theorem label_trace (a : Label) (j : Fin 5) :
    TraceAt (component (internal a) j) (weight a) := by
  have e : (5 : ZMod 5) = 0 := by decide
  have h₀ : TraceAt (component (internal a) 0) (weight a) := by
    refine ⟨_, _, (pair a).1, ?_⟩
    rw [weight_apply, Fin.sum_univ_five]
    push_cast
    linear_combination -((a 1 : ZMod 5) + a 4) * e
  have h₁ : TraceAt (component (internal a) 1) (weight a) := by
    refine ⟨_, _, (pair a).2, ?_⟩
    rw [weight_apply, Fin.sum_univ_five]
    push_cast
    linear_combination -((a 2 : ZMod 5) + a 4) * e
  simpa using progression h₀ h₁ j

private theorem im_ne : zeta.im ≠ 0 := by
  intro h
  have e := Complex.sq_norm zeta
  rw [norm_zeta, Complex.normSq_apply, re_zeta, h] at e
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

private theorem eq_of_pair {u v : ℂ} (h₀ : component u 0 = component v 0)
    (h₁ : component u 1 = component v 1) : u = v := by
  have h₀ : u.re = v.re := by simpa [component] using h₀
  simp only [component, show dir 1 = zeta by simp [dir], mul_re, conj_re, conj_im, h₀] at h₁
  exact Complex.ext h₀ (mul_right_cancel₀ im_ne (by linarith : u.im * zeta.im = v.im * zeta.im))

/-- Adjacent traces of the same residue reconstruct the shift as an internal label
of that weight modulo five. -/
theorem reconstruction {u : ℂ} {r : ZMod 5} :
    TraceAt (component u 0) r ∧ TraceAt (component u 1) r ↔
      ∃ a : Label, u = internal a ∧ (weight a : ZMod 5) = r := by
  constructor
  · rintro ⟨h₀, h₁⟩
    obtain ⟨a, b, he, hb⟩ := h₀
    obtain ⟨c, d, hf, hd⟩ := h₁
    have hdiv : (5 : ℤ) ∣ d + 3 * a + 2 * c - b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      have e : (5 : ZMod 5) = 0 := by decide
      linear_combination 3 * hb - 3 * hd + ((c : ZMod 5) - 2 * b + 2 * d) * e
    obtain ⟨t, ht⟩ := hdiv
    let x : Label := ![t, 3 * t - 2 * a - c, 0, 2 * t - a, -t + a + c - b]
    have hx : u = internal x := by
      apply eq_of_pair
      · rw [he, (pair x).1]
        change _ = ((2 * t - (2 * t - a) - 0 : ℤ) : ℝ) +
          ((2 * t - a + 0 - (3 * t - 2 * a - c) - (-t + a + c - b) : ℤ) : ℝ) * φ
        push_cast
        ring
      · rw [hf, (pair x).2]
        have ht' : (d : ℝ) + 3 * a + 2 * c - b = 5 * t := by exact_mod_cast ht
        simp [x]
        linear_combination φ * ht'
    exact ⟨x, hx, (label_trace x 0).unique (hx ▸ ⟨a, b, he, hb⟩ : TraceAt _ r)⟩
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨label_trace x 0, label_trace x 1⟩

private theorem realize {t : ℝ} {r : ZMod 5} (ht : TraceAt t r) (j : Fin 5) :
    ∃ a : Label, (weight a : ZMod 5) = r ∧ component (internal a) j = t := by
  obtain ⟨m, n, he, h⟩ := ht
  let b : Label := ![0, -m - n, 0, -m, 0]
  have h₀ : component (internal b) 0 = t := by
    rw [(pair b).1, he]
    simp [b]
  have hk : ∃ k : Fin 5, k + k = j := ⟨3 * j, by revert j; decide⟩
  obtain ⟨k, rfl⟩ := hk
  let a : Label := fun i ↦ b (i - k)
  have ha : component (internal a) (k + k) = t := by
    rw [component, dir_add, map_mul, ← sq, internal_mul_conj_dir]
    simpa [a, component] using h₀
  refine ⟨a, (label_trace a (k + k)).unique ?_, ha⟩
  rw [ha]
  exact ⟨m, n, he, h⟩

private theorem shifted {t : ℝ} {r : ZMod 5} :
    TraceAt (t + Real.sqrt 5) r ↔ TraceAt t r := by
  have e : (5 : ZMod 5) = 0 := by decide
  constructor
  · rintro ⟨m, n, he, h⟩
    refine ⟨m + 1, n - 2, ?_, ?_⟩
    · push_cast
      unfold Real.goldenRatio at *
      linarith
    · push_cast
      linear_combination h - e
  · rintro ⟨m, n, he, h⟩
    refine ⟨m - 1, n + 2, ?_, ?_⟩
    · push_cast
      unfold Real.goldenRatio at *
      linarith
    · push_cast
      linear_combination h + e

/-- A single direction can use exactly the marker residue specified by the trace. -/
theorem available_iff (S : Set (ZMod 5)) (u : ℂ) :
    Available S u ↔ ∀ j, ∃ r ∈ S, TraceAt (component u j) r := by
  constructor
  · intro h j
    obtain ⟨a, ha, he⟩ := h j
    exact ⟨_, ha, shifted.mp (he ▸ label_trace a j)⟩
  · intro h j
    obtain ⟨r, hr, ht⟩ := h j
    obtain ⟨a, ha, he⟩ := realize (shifted.mpr ht) j
    exact ⟨a, ha.symm ▸ hr, he⟩

private theorem full_of_ne {S : Set (ZMod 5)} {u : ℂ} (ha : Available S u)
    {r s : ZMod 5} (h₀ : TraceAt (component u 0) r) (h₁ : TraceAt (component u 1) s)
    (hne : r ≠ s) : S = Set.univ := by
  have all : ∀ a b : ZMod 5, a ≠ b → ∀ x, ∃ j : Fin 5, a + j.val * (b - a) = x := by
    decide
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j, rfl⟩ := all r s hne x
  obtain ⟨t, ht, he⟩ := (available_iff S u).mp ha j
  rwa [he.unique (progression h₀ h₁ j)] at ht

/-- A proper list works only for internal labels in the list. With all residues,
integrality of two adjacent traces suffices, with no compatibility condition. -/
theorem classification (S : Set (ZMod 5)) (u : ℂ) :
    Available S u ↔ (∃ a : Label, u = internal a ∧ (weight a : ZMod 5) ∈ S) ∨
      (S = Set.univ ∧ ∃ r s, TraceAt (component u 0) r ∧ TraceAt (component u 1) s) := by
  constructor
  · intro ha
    obtain ⟨r, hr, h₀⟩ := (available_iff S u).mp ha 0
    obtain ⟨s, _, h₁⟩ := (available_iff S u).mp ha 1
    by_cases h : r = s
    · subst s
      obtain ⟨a, he, hw⟩ := reconstruction.mp ⟨h₀, h₁⟩
      exact .inl ⟨a, he, hw.symm ▸ hr⟩
    · exact .inr ⟨full_of_ne ha h₀ h₁ h, r, s, h₀, h₁⟩
  · rw [available_iff]
    rintro (⟨a, rfl, ha⟩ | ⟨rfl, r, s, h₀, h₁⟩) j
    · exact ⟨_, ha, label_trace a j⟩
    · exact ⟨_, Set.mem_univ _, progression h₀ h₁ j⟩

/-- A shift requiring every residue. Its first two doubled projections are 0 and 1. -/
theorem all_residues_needed :
    ∃ u : ℂ, Available Set.univ u ∧ ∀ S, Available S u → S = Set.univ := by
  let u : ℂ := ⟨0, (2 * zeta.im)⁻¹⟩
  have h₀ : TraceAt (component u 0) 0 := ⟨0, 0, by simp [component, u], by simp⟩
  have h₁ : TraceAt (component u 1) 3 := by
    refine ⟨1, 0, ?_, by decide⟩
    simp only [component, u, show dir 1 = zeta by simp [dir], mul_re, conj_im]
    push_cast
    field_simp [im_ne]
    ring
  exact ⟨u, (classification _ _).mpr (.inr ⟨rfl, _, _, h₀, h₁⟩),
    fun _ ha ↦ full_of_ne ha h₀ h₁ (by decide)⟩

private theorem zero_weight {t : ℝ} (j : Fin 5) :
    (∃ a : Label, weight a = 0 ∧ component (internal a) j = t) ↔ TraceAt t 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [ha] using label_trace a j
  · intro h
    obtain ⟨a, ha, he⟩ := realize h j
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ha
    let b : Label := fun _ ↦ k
    have hb : internal b = 0 := by
      apply eq_of_pair
      · rw [(pair b).1]
        simp [b, component]
        ring
      · rw [(pair b).2]
        simp [b, component]
        ring
    refine ⟨a - b, ?_, by rw [internal_sub, hb, sub_zero, he]⟩
    rw [map_sub, hk, weight_apply, Fin.sum_univ_five]
    change 5 * k - (k + k + k + k + k) = 0
    ring

/-- A target support through an incident vertex has a lattice hit on the prescribed
layer exactly when the corresponding trace has residue zero. -/
theorem boundary_test (j : Fin 5) (u : ℂ) (v : Label) :
    (∃ a, weight a = weight v ∧ component (internal a + u) j = component (internal v) j) ↔
      TraceAt (component u j) 0 := by
  rw [← zero_weight j]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨v - a, by simp [ha], ?_⟩
    simp only [component, internal_sub, sub_mul, add_mul, add_re, sub_re] at he ⊢
    linarith
  · rintro ⟨a, ha, he⟩
    refine ⟨v - a, by simp [ha], ?_⟩
    simp only [component, internal_sub, sub_mul, add_mul, add_re, sub_re] at he ⊢
    linarith

open GoldenCorrelation

/-- Exact spectrum of supports available from the five affine classes, before
restricting to a particular segment of a source edge. -/
theorem source_spectrum (j : Fin 5) (t : ℝ) :
    (∃ i a, weight a = 0 ∧ component (internal (endpointLabel i a)) j = t) ↔
      ∃ i, TraceAt ((t - component (internal (basis i - basis 0)) j) / 2) 0 := by
  simp only [← zero_weight j, endpointLabel, internal_add, component, add_mul, add_re]
  exact exists_congr fun i ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ by
    constructor <;> intro h <;> linarith

end TDCSG.Five.GoldenRegistration

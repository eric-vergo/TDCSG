/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarLowerAffine
public import TDCSG.Walls.StarCodeCloud
import TDCSG.Walls.WindowPattern
import TDCSG.Family.ShiftWord

/-!
# Lower bounds for distances in the star encoding

For any nonresonant seed `t`, a word carrying `t + chordScale n * internal a`
to `t + chordScale n * internal b` has length at least
`2 * φ ^ n * ‖proj a - proj b‖`. The bound holds at every radius, including
for words with inactive turns. In particular it holds for the critical cloud
and for the vertex code at depth sixteen.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Family
open scoped ComplexConjugate goldenRatio

namespace TDCSG.Five.Label

open Cyc

local notation "E" => embed pointE

private theorem swap_planes (a : Label) :
    ∃ b : Label, proj b = internal a ∧ internal b = conj (proj a) := by
  let e : Fin 5 ≃ Fin 5 := ⟨fun i ↦ i + i, fun i ↦ i + i + i,
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
  let b : Label := fun i ↦ a (e.symm i)
  have hb (i : Fin 5) : b (e i) = a i := by simp [b]
  have he (i : Fin 5) : dir (e i) = dir i ^ 2 := by rw [sq, ← dir_add]; rfl
  refine ⟨b, ?_, ?_⟩
  · change (∑ i, (b i : ℂ) * dir i) = ∑ i, (a i : ℂ) * dir i ^ 2
    exact (Fintype.sum_equiv e _ _ fun i ↦ by rw [hb, he]).symm
  · change (∑ i, (b i : ℂ) * dir i ^ 2) = conj (proj a)
    rw [proj_apply, map_sum]
    symm
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    have h : e (e i) = -i := by fin_cases i <;> rfl
    rw [map_mul, map_intCast, hb, ← he, h]
    congr 1
    simpa using dir_mul_conj_dir i 0

private theorem chord_label (a : Label) :
    ∃ b : Label, proj b = E * proj a ∧ ‖internal b‖ = longChord * ‖internal a‖ := by
  have hc (j : Fin 5) : conj (dir (-j)) = dir j := by
    simpa using dir_mul_conj_dir (-j) 0
  let v (j : Fin 5) : Label := fun i ↦ a (i + -j)
  have hp (j : Fin 5) : proj (v j) = proj a * dir j := by rw [← hc, proj_mul_conj_dir]
  have hi (j : Fin 5) : internal (v j) = internal a * dir j ^ 2 := by
    rw [← hc, internal_mul_conj_dir]
  refine ⟨v 1 - v 2, ?_, ?_⟩
  · rw [map_sub, hp, hp, show E = dir 1 - dir 2 by simp [dir, embed, pointE, sub_eq_add_neg]]
    ring
  · rw [internal_sub, hi, hi, ← mul_sub, norm_mul, mul_comm, ← internal_basis, ← internal_basis,
      ← internal_sub]
    have hh : ‖internal (basis 1 - basis 2)‖ = longChord := by
      simpa [goldenRoot] using norm_internal_goldenRoot 0 1
    rw [hh]

/-- The internal norm of any lift of a coded displacement is fixed. -/
theorem norm_internal_of_chordScale {a b : Label} {n : ℕ}
    (h : proj b = chordScale n * internal a) :
    ‖internal b‖ = longChord * (2 * φ ^ n * ‖proj a‖) := by
  obtain ⟨c, hc, hi⟩ := swap_planes a
  obtain ⟨v, hv, hn⟩ := chord_label c
  have he : proj b = proj (goldenStep^[n] (v + v)) := by
    rw [h, proj_goldenStep_iterate, map_add, hv, hc, chordScale, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  have hu : internal b = internal (goldenStep^[n] (v + v)) := by
    rw [← sub_eq_zero, ← internal_sub, internal_eq_zero_iff_proj_eq_zero, map_sub, he, sub_self]
  rw [hu, norm_internal_goldenStep_iterate, internal_add, ← two_mul, norm_mul, Complex.norm_two,
    hn, hi, Complex.norm_conj]
  ring

private theorem translation_word (n : ℕ) (a : Label) :
    ∃ w, ∀ z, globalWord 5 w z = z + chordScale n * internal a := by
  let O := Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  have ht : ((φ - 1 : ℝ) : ℂ) ∈ O := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← zeta_add_zeta_pow_four]
    exact add_mem hz (pow_mem hz _)
  have hi : internal a ∈ O := by
    change (∑ i, (a i : ℂ) * dir i ^ 2) ∈ O
    exact sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (pow_mem (pow_mem hz _) _)
  obtain ⟨w, hw⟩ := exists_globalWord_form 0 (mul_mem (pow_mem ht n) hi)
  refine ⟨w, fun z ↦ ?_⟩
  rw [hw, pow_zero, one_mul, add_sub_cancel_right, chordScale]
  ring

/-- At a nonresonant seed, any word between coded points must pay for the
physical separation of their labels at the inverse golden scale. -/
theorem star_lower {r : ℝ} {t : ℂ} (ht : StarNonresonant t) {n : ℕ} {a b : Label}
    {w : List Letter} (hw : applyWord 5 r w (t + chordScale n * internal a) =
      t + chordScale n * internal b) :
    2 * φ ^ n * ‖proj a - proj b‖ ≤ w.length := by
  obtain ⟨v, hv, -, he⟩ := exists_short_globalWord r w (t + chordScale n * internal a)
  obtain ⟨u, hu⟩ := translation_word n a
  obtain ⟨q, hq⟩ := translation_word n (-b)
  have hfix : globalWord 5 (u ++ v ++ q) t = t := by
    rw [globalWord_append, globalWord_append, hu, he, hw, hq, internal_neg, mul_neg]
    abel
  have hz := ht _ hfix (- (chordScale n * internal a))
  rw [globalWord_append, globalWord_append, hu, neg_add_cancel, hq, internal_neg] at hz
  obtain ⟨d, c, _, hg, -, hbound⟩ := globalWord_affine_bound v
  rw [hg, mul_zero, zero_add] at hz
  have hc : proj c = chordScale n * internal (b - a) := by
    rw [internal_sub]
    linear_combination hz
  rw [norm_internal_of_chordScale hc, map_sub, norm_sub_rev] at hbound
  exact (le_of_mul_le_mul_left hbound longChord_pos).trans (by exact_mod_cast hv)

/-- The lower bound for the deflated critical cloud, at every depth and radius. -/
theorem starCloud_lower {r : ℝ} {n k : ℕ} {x y : ℂ} (hx : x ∈ penroseSide k)
    (hy : y ∈ penroseSide k) {w : List Letter}
    (hw : applyWord 5 r w (starCloud n x) = starCloud n y) :
    2 * φ ^ n * ‖x - y‖ ≤ w.length := by
  obtain ⟨a, rfl, -⟩ := exists_label_of_penroseSide hx
  obtain ⟨b, rfl, -⟩ := exists_label_of_penroseSide hy
  rw [starCloud_proj, starCloud_proj] at hw
  exact star_lower starNonresonant_neg_pointE hw

/-- The lower bound for the depth-sixteen vertex code at a nonresonant offset. -/
theorem starVertex_add_lower {r : ℝ} {t : ℂ} (ht : StarNonresonant t)
    {k : ℕ} {x y : ℂ} (hx : x ∈ penroseSide k) (hy : y ∈ penroseSide k) {w : List Letter}
    (hw : applyWord 5 r w (starVertex x + t) = starVertex y + t) :
    2 * φ ^ 16 * ‖x - y‖ ≤ w.length := by
  obtain ⟨a, rfl, -⟩ := exists_label_of_penroseSide hx
  obtain ⟨b, rfl, -⟩ := exists_label_of_penroseSide hy
  rw [starVertex_proj, starVertex_proj, add_comm _ t, add_comm _ t] at hw
  exact star_lower ht (a := a) (b := b) (n := 16) hw

/-- The depth-sixteen vertex code with no offset. -/
theorem starVertex_lower {r : ℝ} {k : ℕ} {x y : ℂ} (hx : x ∈ penroseSide k)
    (hy : y ∈ penroseSide k) {w : List Letter}
    (hw : applyWord 5 r w (starVertex x) = starVertex y) :
    2 * φ ^ 16 * ‖x - y‖ ≤ w.length :=
  starVertex_add_lower starNonresonant_zero hx hy (by simpa using hw)

end TDCSG.Five.Label

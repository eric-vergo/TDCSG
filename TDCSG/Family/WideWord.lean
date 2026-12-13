/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.ShiftWord
import TDCSG.Family.RepeatWord
import TDCSG.Family.WordIsolation
import Mathlib.Data.Set.Finite.List

/-!
# Finite word libraries near the critical radius

Words valid at two uniformly separated seeds can be replaced by words from a finite library
throughout a neighborhood of the critical radius. Replacements preserve the global action
and are valid wherever the original word is valid.
-/

@[expose] public section

open Equiv Metric Set
open scoped Real

namespace TDCSG.Family

private noncomputable def wordPerm (n : ℕ) (r : ℝ) : List Letter → GG n n r r
  | [] => 1
  | l :: w => wordPerm n r w * ⟨l.perm n r, l.perm_mem_GG n r⟩

private theorem wordPerm_apply_of_valid {n : ℕ} {r : ℝ} {w : List Letter} {x : ℂ}
    (hw : WordValid n r w x x) :
    (wordPerm n r w : Perm ℂ) x = globalWord n w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    change (wordPerm n r w : Perm ℂ) (l.perm n r x) = globalWord n w (l.glob n x)
    rw [l.perm_apply_of_mem hw.1]
    exact ih hw.2.2

private theorem globalWord_affine (n : ℕ) (w : List Letter) (x y t : ℂ) :
    globalWord n w (x + t * (y - x)) = globalWord n w x +
      t * (globalWord n w y - globalWord n w x) := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih =>
    simp only [globalWord, l.glob_affine, ih]

private theorem globalWord_eq_of_eq_at_two_points {n : ℕ} {u v : List Letter} {x y : ℂ}
    (hxy : x ≠ y) (hx : globalWord n u x = globalWord n v x)
    (hy : globalWord n u y = globalWord n v y) (z : ℂ) :
    globalWord n u z = globalWord n v z := by
  have hz : x + ((z - x) / (y - x)) * (y - x) = z := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.symm), add_sub_cancel]
  rw [← hz, globalWord_affine, globalWord_affine, hx, hy]

private theorem exists_short_word_of_two_seeds {n : ℕ} {r : ℝ} [Finite (GG n n r r)]
    {w : List Letter} {x y : ℂ} (hxy : x ≠ y)
    (hx : WordValid n r w x x) (hy : WordValid n r w y y) :
    ∃ v : List Letter, v.length < Nat.card (GG n n r r) ∧
      (∀ z, globalWord n v z = globalWord n w z) ∧
      (∀ {a : ℝ} {z : ℂ}, WordValid n a w z z → WordValid n a v z z) := by
  classical
  let P (v : List Letter) : Prop :=
    (∀ z, globalWord n v z = globalWord n w z) ∧
      (∀ (a : ℝ) (z : ℂ), WordValid n a w z z → WordValid n a v z z)
  obtain ⟨v, hv⟩ := exists_minimalFor_of_wellFoundedLT P List.length
    ⟨w, fun _ ↦ rfl, fun _ _ h ↦ h⟩
  refine ⟨v, ?_, hv.prop.1, fun {a z} ↦ hv.prop.2 a z⟩
  let f (i : Fin (v.length + 1)) := wordPerm n r (v.take i)
  have hprefix {i : ℕ} {s : ℝ} {z : ℂ} (h : WordValid n s v z z) :
      WordValid n s (v.take i) z z := by
    rw [← List.take_append_drop i v] at h
    exact (wordValid_append_iff _ _ _).1 h |>.1
  have hinj : Function.Injective f := by
    suffices h : ∀ i j : Fin (v.length + 1), i < j → f i ≠ f j by
      intro i j hij
      rcases lt_trichotomy i j with hlt | he | hgt
      · exact (h i j hlt hij).elim
      · exact he
      · exact (h j i hgt hij.symm).elim
    intro i j hij he
    have hpoint {z : ℂ} (hz : WordValid n r v z z) :
        globalWord n (v.take i) z = globalWord n (v.take j) z := by
      rw [← wordPerm_apply_of_valid (hprefix hz), ← wordPerm_apply_of_valid (hprefix hz)]
      exact congrArg (fun g : GG n n r r ↦ (g : Perm ℂ) z) he
    have hglob := globalWord_eq_of_eq_at_two_points hxy
      (hpoint (hv.prop.2 r x hx)) (hpoint (hv.prop.2 r y hy))
    let u := v.take i ++ v.drop j
    have hu : P u := by
      constructor
      · intro z
        calc
          globalWord n u z = globalWord n (v.take j ++ v.drop j) z := by
            simp only [u, globalWord_append, hglob]
          _ = globalWord n w z := by rw [List.take_append_drop, hv.prop.1]
      · intro a z hw
        have hz := hv.prop.2 a z hw
        have htail := (wordValid_append_iff (v.take j) (v.drop j) z).1
          (by simpa only [List.take_append_drop] using hz)
        exact (wordValid_append_iff _ _ _).2 ⟨hprefix hz, by simpa only [hglob] using htail.2⟩
    have hi : (i : ℕ) ≤ v.length := Nat.lt_succ_iff.1 i.isLt
    have hj : (j : ℕ) ≤ v.length := Nat.lt_succ_iff.1 j.isLt
    have hij' : (i : ℕ) < j := hij
    have hlen : u.length < v.length := by
      simp only [u, List.length_append, List.length_take, List.length_drop, min_eq_left hi]
      omega
    exact hv.not_lt hu hlen
  have hc := Nat.card_le_card_of_injective f hinj
  simpa only [Nat.card_fin, Nat.add_one_le_iff] using hc

/-- Near the critical radius, validity at two seeds a fixed distance apart gives a
representative from a finite library with the same global action and at least the same
validity domain at every radius. -/
theorem exists_finite_words_of_dist_le_of_criticalRadius {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, criticalRadius n < s ∧ ∃ W : Finset (List Letter),
      ∀ {r : ℝ}, r ≤ s → ∀ {w : List Letter} {p q : ℂ}, ε ≤ dist p q →
        WordValid n r w p p → WordValid n r w q q →
        ∃ v ∈ W, (∀ z, globalWord n v z = globalWord n w z) ∧
          (∀ {a : ℝ} {x : ℂ}, WordValid n a w x x → WordValid n a v x x) := by
  classical
  let R := criticalRadius n
  let s := √(R ^ 2 + ε ^ 2 / 8)
  let t := √(R ^ 2 - ε ^ 2 / 8)
  have hR : 0 < R := zero_lt_one.trans_le (one_le_criticalRadius hn)
  have hs : R < s := Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hε])
  have ht : t < R := (Real.sqrt_lt' hR).2 (by linarith [sq_pos_of_pos hε])
  obtain ⟨a, hta, haR⟩ := exists_between ht
  let : Finite (GG n n a a) := finite_GG_of_lt_criticalRadius haR
  let : Finite Letter := Finite.of_surjective
    (fun i : Fin 4 ↦ ![Letter.a, .aInv, .b, .bInv] i) (by
      intro l
      cases l
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
  let W := (List.finite_length_lt Letter (Nat.card (GG n n a a))).toFinset
  refine ⟨s, hs, W, fun {r} hrs {w p q} hpq hp hq ↦ ?_⟩
  let m := (p + q) / 2
  let d := ((a - t : ℝ) : ℂ)
  have hsmall : WordValid n t w m m := by
    cases w with
    | nil => trivial
    | cons l w =>
      have hr₀ : 0 ≤ r := dist_nonneg.trans hp.1
      apply (wordValid_midpoint hp hq).mono (Real.sqrt_le_sqrt ?_)
      have hsq := pow_le_pow_left₀ hr₀ hrs 2
      have hdsq := pow_le_pow_left₀ hε.le hpq 2
      have hssq : s ^ 2 = R ^ 2 + ε ^ 2 / 8 := Real.sq_sqrt (by positivity)
      linarith
  have hm : m ≠ m + d := by
    simpa only [ne_eq, left_eq_add, d, Complex.ofReal_eq_zero] using
      (sub_ne_zero.mpr hta.ne' : a - t ≠ 0)
  have hnorm : ‖d‖ = a - t := Complex.norm_of_nonneg (sub_nonneg.mpr hta.le)
  have hmove : WordValid n a w (m + d) (m + d) := by
    simpa only [hnorm, add_sub_cancel] using wordValid_add (v := d) hsmall
  obtain ⟨v, hv, hglob, hvalid⟩ := exists_short_word_of_two_seeds hm (hsmall.mono hta.le) hmove
  exact ⟨v, (Set.Finite.mem_toFinset _).2 hv, hglob, hvalid⟩

/-- Near the critical radius, the nonzero displacement of a translation word valid at two
seeds a fixed distance apart is uniformly bounded below. -/
theorem exists_pos_le_norm_of_wide_translation_word {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, criticalRadius n < s ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {r : ℝ}, r ≤ s → ∀ {w : List Letter} {p q d : ℂ}, ε ≤ dist p q →
        WordValid n r w p p → WordValid n r w q q → d ≠ 0 →
        (∀ z, globalWord n w z = z + d) → δ ≤ ‖d‖ := by
  classical
  obtain ⟨s, hs, W, hW⟩ := exists_finite_words_of_dist_le_of_criticalRadius hn hε
  let D := insert 1 ((W.filter fun v ↦ globalWord n v 0 ≠ 0).image fun v ↦ ‖globalWord n v 0‖)
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := D.min' hD
  have hδ : 0 < δ := by
    dsimp only [δ]
    rcases Finset.mem_insert.1 (D.min'_mem hD) with he | hm
    · exact he.symm ▸ zero_lt_one
    · obtain ⟨v, hv, he⟩ := Finset.mem_image.1 hm
      exact he ▸ norm_pos_iff.2 (Finset.mem_filter.1 hv).2
  refine ⟨s, hs, δ, hδ, fun {r} hrs {w p q d} hpq hp hq hd ht ↦ ?_⟩
  obtain ⟨v, hv, hglob, _⟩ := hW hrs hpq hp hq
  have he : globalWord n v 0 = d := by rw [hglob, ht, zero_add]
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨v, Finset.mem_filter.2 ⟨hv, he.symm ▸ hd⟩, congrArg norm he⟩)

end TDCSG.Family

end

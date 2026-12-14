/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RestrictedCycleWord

/-!
# Direct routes between marked edges

A pair of successive switch directions specifies a bridge arc. Remove its
last switch and read the rest forwards or backwards. There are two possible
representatives of a mark. Only a change of direction needs a switch between them.
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.ReducedPair

open RestrictedCycle FoldedWalk

/-- The chart at the mark for switch `i`. -/
noncomputable def base (n i : ℕ) (c z : ℂ) :=
  conj (zeta n ^ i) * (1 / 2 + c) - 2 * c * conj z

/-- The two sides of a marked edge, indexed by the outgoing direction. -/
noncomputable def side (n i : ℕ) (c z : ℂ) (d : Bool) :=
  base n i c (if d then z else step n i z)

/-- A trimmed arc carries the test for `j` to the corresponding side at `j`. -/
def Arc (n : ℕ) (R : ℝ) (c : ℂ) (i j : ℕ) (d : Bool) (w : List ℕ) : Prop :=
  ∀ z, ‖z‖ ≤ R → Walk n R w (side n i c z d) (side n j c (step n j z) d)

/-- An interior vertex contributes a switch just when the route turns. -/
def turn (a : ℕ) (d e : Bool) := if d = e then ([] : List ℕ) else [a]

variable {n i j k a : ℕ} {c z t : ℂ} {w v : List ℕ} {r R : ℝ} {d e : Bool}

private theorem flip (ha : zeta n ^ a = conj (zeta n ^ j)) :
    step n a (base n j c z) = base n j c (step n j z) := by
  simp only [step_apply, base, ha, map_sub]
  ring

private theorem trim (h : Walk n R (w ++ [a]) z t) :
    Walk n R w z (step n a t) := by
  have hr := h.reverse
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
  have hh : Walk n R w.reverse (step n a t) z := ⟨hr.1.2, hr.2⟩
  simpa using hh.reverse

/-- A single even arc certifies both orientations after trimming. The only
size condition concerns its unshifted tests and one common offset budget. -/
theorem both_arcs (ha : zeta n ^ a = conj (zeta n ^ j))
    (h : Walk n r (w ++ [a]) (conj (zeta n ^ i) * (1 / 2 + c))
      (conj (zeta n ^ j) * (1 / 2 + c)))
    (he : Even (w ++ [a]).length) (hfit : ‖2 * c‖ * R ≤ R - r) :
    Arc n R c i j true w ∧ Arc n R c j i false w.reverse := by
  have f (x : ℂ) (hx : ‖x‖ ≤ R) :
      Walk n R w (base n i c x) (base n j c (step n j x)) := by
    have hh : ‖-(2 * c * conj x)‖ ≤ R - r := by
      rw [norm_neg, norm_mul, norm_conj]
      exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hfit
    rw [← flip ha]
    exact trim (h.shift he hh)
  refine ⟨f, fun x hx ↦ ?_⟩
  change Walk n R w.reverse _ (base n i c (step n i (step n i x)))
  rw [show step n i (step n i x) = x by simp]
  exact (f x hx).reverse

/-- Splice arbitrary consecutive arcs. Disk checks on the common edge come
from the arcs themselves. No test on a discarded excursion is required. -/
theorem Arc.splice (hw : Arc n R c i j d w) (hv : Arc n R c j k e v)
    (ha : zeta n ^ a = conj (zeta n ^ j)) (hz : ‖z‖ ≤ R) (ht : ‖step n j z‖ ≤ R) :
    Walk n R (w ++ turn a d e ++ v) (side n i c z d)
      (side n k c (step n k (step n j z)) e) := by
  have h := hw z hz
  have h' := hv _ ht
  refine (h.append ?_).append h'
  by_cases hd : d = e
  · subst e
    rw [turn, ite_eq_left rfl]
    exact ⟨h.reverse.1.norm_le, rfl⟩
  have hf : step n a (side n j c (step n j z) d) = side n j c (step n j z) e := by
    cases d <;> cases e
    · exact (hd rfl).elim
    · change step n a (base n j c (step n j (step n j z))) = base n j c (step n j z)
      rw [show step n j (step n j z) = z by simp, flip ha]
    · exact flip ha
    · exact (hd rfl).elim
  rw [turn, ite_eq_right hd]
  exact ⟨⟨h.reverse.1.norm_le, by rw [wordValid_nil, hf]; exact h'.1.norm_le⟩, hf⟩

/-- A consecutive pair and the direction of the following pair. -/
abbrev Mark := ℕ × ℕ × Bool

/-- Encode the overlapping pairs that have a successor. -/
def encode (dir : ℕ → ℕ → Bool) : List ℕ → List Mark
  | i :: j :: k :: w => (i, j, dir j k) :: encode dir (j :: k :: w)
  | _ => []

/-- Read a block with the two predicted digits of its successor. -/
def subst (dir : ℕ → ℕ → Bool) (block : Mark → List ℕ)
    (next : ℕ → Bool → ℕ × ℕ) (s : Mark) : List Mark :=
  let b := next s.2.1 s.2.2
  encode dir (block s ++ [b.1, b.2])

/-- The second mark and the bit predict the next two digits at every cut. -/
def FitsNext (block : Mark → List ℕ) (next : ℕ → Bool → ℕ × ℕ)
    (l : List Mark) (tail : List ℕ) : Prop :=
  ∀ p s q, l = p ++ s :: q →
    ∃ u, q.flatMap block ++ tail =
      (next s.2.1 s.2.2).1 :: (next s.2.1 s.2.2).2 :: u

private theorem encode_append (dir : ℕ → ℕ → Bool) (l u : List ℕ) (a b : ℕ) :
    encode dir (l ++ a :: b :: u) =
      encode dir (l ++ [a, b]) ++ encode dir (a :: b :: u) := by
  induction l with
  | nil => simp [encode]
  | cons m l ih =>
    cases l with
    | nil => simp [encode]
    | cons j l =>
      cases l with
      | nil => simp [encode]
      | cons k l =>
        simp only [List.cons_append, encode, List.cons_append] at ih ⊢
        rw [ih]

/-- A single common substitution works for all compatible runs, with arbitrary
continuation after the two lookahead digits. -/
theorem encode_flatMap (dir : ℕ → ℕ → Bool) (block : Mark → List ℕ)
    (next : ℕ → Bool → ℕ × ℕ) (l : List Mark) (tail : List ℕ)
    (h : FitsNext block next l tail) :
    encode dir (l.flatMap block ++ tail) =
      l.flatMap (subst dir block next) ++ encode dir tail := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have ht : FitsNext block next l tail := by
      intro p t q hp
      exact h (s :: p) t q (by rw [hp, List.cons_append])
    obtain ⟨u, hu⟩ := h [] s l rfl
    rw [List.flatMap_cons, List.append_assoc, List.flatMap_cons,
      List.append_assoc, ← ih ht, hu]
    exact encode_append _ _ _ _ _

/-- A turn contribution on the diagonal cannot split into independent
length contributions of the two incident pairs, even with endpoint costs. -/
theorem no_additive_lengths (u v : Bool → ℕ) :
    ¬ ∃ a b : Bool → ℕ, ∀ i j, a i + b j = u i + v j + (if i = j then 1 else 0) := by
  rintro ⟨a, b, h⟩
  have h₁ := h true true
  have h₂ := h true false
  have h₃ := h false true
  have h₄ := h false false
  simp at h₁ h₂ h₃ h₄
  omega

/-- Distances between two occurrences with the same departure data shrink
by a fixed factor at the cut just after the first digit of their child blocks. -/
theorem dist_child (n i a : ℕ) (c z t : ℂ) (d : Bool) :
    dist (step n a (side n i c z d)) (step n a (side n i c t d)) =
      ‖2 * c‖ * dist z t := by
  have he (y u : ℂ) : dist (step n a (base n i c y)) (step n a (base n i c u)) =
      ‖2 * c‖ * dist y u := by
    rw [dist_eq_norm, dist_eq_norm, step_apply, step_apply, sub_sub_sub_cancel_left,
      base, base, sub_sub_sub_cancel_left, ← mul_sub, ← map_sub, norm_mul, norm_conj]
  cases d
  · change dist (step n a (base n i c (step n i z))) (step n a (base n i c (step n i t))) = _
    rw [he, dist_eq_norm, step_apply, step_apply, sub_sub_sub_cancel_left, norm_sub_rev,
      ← dist_eq_norm]
  · exact he z t

end TDCSG.CriticalRadius.ReducedPair

end

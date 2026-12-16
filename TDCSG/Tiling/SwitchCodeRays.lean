/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeRank
public import TDCSG.Tiling.SwitchCodeLocal

/-! # The partition by proportional amplitude rows -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

open Submodule

/-- Positions carrying some mass. -/
def live (T : Fin (2 * m) → Word m) (V : Fin k → Word m → ℂ) :=
  Finset.univ.filter fun x ↦ amp T V x ≠ 0

/-- Lines represented by at least one occupied position. -/
abbrev Ray (T : Fin (2 * m) → Word m) (V : Fin k → Word m → ℂ) :=
  ↥((live T V).image fun x ↦ ℂ ∙ amp T V x)

namespace Ray

/-- The positions on one line. -/
def fiber (r : Ray T V) := (live T V).filter fun x ↦ ℂ ∙ amp T V x = r.val

theorem mem (r : Ray T V) (x : Fin (2 * m)) :
    x ∈ fiber r ↔ amp T V x ≠ 0 ∧ ℂ ∙ amp T V x = r.val := by
  simp [fiber, live]

theorem nonempty (r : Ray T V) : (fiber r).Nonempty := by
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp r.property
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩

theorem sum_fibers {M : Type} [AddCommMonoid M] (f : Fin (2 * m) → M) :
    ∑ r : Ray T V, ∑ x ∈ fiber r, f x = ∑ x ∈ live T V, f x := by
  classical
  let g := fun x ↦ ℂ ∙ amp T V x
  let s := (live T V).image g
  have h := Finset.sum_fiberwise_of_maps_to (s := live T V) (t := s) (g := g)
    (fun _ hx ↦ Finset.mem_image_of_mem g hx) f
  rw [Finset.sum_subtype s (p := fun r ↦ r ∈ s) (fun _ ↦ Iff.rfl)] at h
  exact h

private def rep (r : Ray T V) := amp T V (nonempty r).choose

private theorem rep_data (r : Ray T V) : rep r ≠ 0 ∧ ℂ ∙ rep r = r.val :=
  (mem _ _).mp (nonempty r).choose_spec

private theorem factor (r : Ray T V) (x : Fin (2 * m)) (hx : x ∈ fiber r) :
    ∃ c : ℂ, c • rep r = amp T V x := by
  apply mem_span_singleton.mp
  rw [(rep_data r).2, ← ((mem r x).mp hx).2]
  exact mem_span_singleton_self _

private def coeff (r : Ray T V) (x : Fin (2 * m)) :=
  if h : x ∈ fiber r then (factor r x h).choose else (0 : ℂ)

private theorem coeff_spec (r : Ray T V) {x : Fin (2 * m)} (hx : x ∈ fiber r) :
    coeff r x • rep r = amp T V x := by
  rw [coeff, dite_eq_left hx]
  exact (factor r x hx).choose_spec

private def mass (r : Ray T V) (s : Finset (Fin (2 * m))) : ℂ :=
  ∑ x ∈ s, (Complex.normSq (coeff r x) : ℂ)

private theorem mass_ne_zero (r : Ray T V) {s : Finset (Fin (2 * m))}
    (hs : s ⊆ fiber r) (hn : s.Nonempty) : mass r s ≠ 0 := by
  have hp : 0 < ∑ x ∈ s, Complex.normSq (coeff r x) := by
    apply Finset.sum_pos _ hn
    intro x hx
    apply Complex.normSq_pos.mpr
    intro he
    have he' := coeff_spec r (hs hx)
    rw [he, zero_smul] at he'
    exact ((mem r x).mp (hs hx)).1 he'.symm
  simpa only [mass, Complex.ofReal_sum] using Complex.ofReal_ne_zero.mpr hp.ne'

private theorem form (r : Ray T V) {s : Finset (Fin (2 * m))} (hs : s ⊆ fiber r)
    (i j : Fin k) :
    conj (rep r i) * mass r s * rep r j = ∑ x ∈ s, conj (amp T V x i) * amp T V x j := by
  rw [mass, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← coeff_spec r (hs hx), ← Complex.mul_conj, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, map_mul]
  ring

/-- A nonempty portion of one line cannot compress to a scalar. -/
theorem nonscalar (r : Ray T V) {s : Finset (Fin (2 * m))}
    (hs : s ⊆ fiber r) (hn : s.Nonempty) (hk : 2 ≤ k) :
    ¬Scalar fun i j ↦ ∑ x ∈ s, conj (amp T V x i) * amp T V x j := by
  intro h
  let A : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ ↦ conj (rep r i) * mass r s
  let B : Matrix Unit (Fin k) ℂ := Matrix.of fun _ j ↦ rep r j
  have he (i j : Fin k) :
      (A * B) i j = ∑ x ∈ s, conj (amp T V x i) * amp T V x j := by
    simpa [Matrix.mul_apply, A, B] using form r hs i j
  have hz := scalar_zero (by simp; omega) A B (by simp_rw [he]; exact h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (rep_data r).1
  change rep r i ≠ 0 at hi
  have hw := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i i) hz
  simp [Matrix.mul_apply, A, B, hi, mass_ne_zero r hs hn] at hw

private theorem group_forms (p : Fin (2 * m) → Prop) [DecidablePred p] (i j : Fin k) :
    (∑ r : Ray T V, conj (rep r i) * mass r ((fiber r).filter p) * rep r j) =
      ∑ x, if p x then conj (amp T V x i) * amp T V x j else 0 := by
  simp_rw [form _ (Finset.filter_subset p _), Finset.sum_filter]
  rw [sum_fibers]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  simp [live] at hx
  simp [hx]

/-- A ray concentrated on one side of an active bit participates in a
relation, so it may have cost below four. -/
theorem budget (hs : Supported T V) (hi : Function.Injective T) (ha : Active V)
    (hc : IsCode V) (hd : ∀ t, Detects V {t}) (q : Ray T V → ℕ)
    (hq : ∀ r, 2 ≤ q r)
    (hconst : ∀ r, q r < 4 → ∃ t b, ∀ x ∈ fiber r, T x t ≠ b) :
    4 * k ≤ ∑ r, q r := by
  let w := fun r : Ray T V ↦ mass r (fiber r)
  have hw (i j : Fin k) : (∑ r : Ray T V, conj (rep r i) * w r * rep r j) =
      if i = j then 1 else 0 := by
    rw [← hs.total hi hc i j]
    simpa [w] using group_forms (T := T) (V := V) (fun _ ↦ True) i j
  apply rank_budget rep w q hw hq
  intro r hr
  obtain ⟨t, b, he⟩ := hconst r hr
  obtain ⟨c, hn, hc'⟩ := hs.side hi ha (hd t) b
  let p := fun x ↦ T x t = b
  refine ⟨fun l ↦ mass l ((fiber l).filter p) - c * w l, ?_, ?_⟩
  · intro i j
    have ident (l : Ray T V) :
        conj (rep l i) * (mass l ((fiber l).filter p) - c * w l) * rep l j =
          conj (rep l i) * mass l ((fiber l).filter p) * rep l j -
          c * (conj (rep l i) * w l * rep l j) := by ring
    simp_rw [ident, Finset.sum_sub_distrib, ← Finset.mul_sum, hw i j, group_forms p i j]
    unfold p
    rw [hc']
    split <;> simp
  · have hz : (fiber r).filter p = ∅ := Finset.filter_eq_empty_iff.mpr he
    dsimp only
    rw [hz, show mass r ∅ = 0 by simp [mass], zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hn (mass_ne_zero r (Finset.Subset.refl _) (nonempty r)))

end Ray

end TDCSG.Tiling.SwitchCode

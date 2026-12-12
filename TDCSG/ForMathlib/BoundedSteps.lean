/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UnitInterval

/-!
# Bounded paths with three displacements

Rounding coefficients along a segment keeps the rounded points within the sum of the
displacement norms from the segment. The rounded points at each parameter are joined by
individual displacement steps, so membership in a set propagates along the segment.

When one displacement lies in the real span of the other two and has infinite order modulo
their integer span, applying this construction to segments from zero to zero gives infinitely
many points in the bounded component of zero.
-/

@[expose] public section

namespace TDCSG

open Set
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem abs_floor_sub_lt_one (t : ℝ) : |(⌊t⌋ : ℝ) - t| < 1 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
  exact Int.fract_lt_one t

private theorem norm_zsmul_sum_sub_le (v w d : E) {a b c : ℝ} {i j k : ℤ}
    (hi : |(i : ℝ) - a| < 1) (hj : |(j : ℝ) - b| < 1) (hk : |(k : ℝ) - c| < 1) :
    ‖i • v + j • w + k • d - (a • v + b • w + c • d)‖ ≤ ‖v‖ + ‖w‖ + ‖d‖ := by
  have heq : i • v + j • w + k • d - (a • v + b • w + c • d) =
      ((i : ℝ) - a) • v + ((j : ℝ) - b) • w + ((k : ℝ) - c) • d := by
    simp only [sub_smul, Int.cast_smul_eq_zsmul]
    abel
  have hsmul {r : ℝ} (hr : |r| < 1) (u : E) : ‖r • u‖ ≤ ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.le
  rw [heq]
  exact (norm_add_le _ _).trans <| add_le_add
    ((norm_add_le _ _).trans (add_le_add (hsmul hi v) (hsmul hj w))) (hsmul hk d)

omit [NormedSpace ℝ E] in
private theorem mem_iff_of_close {P : Set E} {u z : E} {R t : ℝ} {i j : ℤ} {f : ℤ → E}
    (hf : ∀ l, f l = z + l • u) (hi : |(i : ℝ) - t| < 1) (hj : |(j : ℝ) - t| < 1)
    (hiR : ‖f i‖ ≤ R) (hjR : ‖f j‖ ≤ R)
    (hstep : ∀ y : E, ‖y‖ ≤ R → ‖y + u‖ ≤ R → (y ∈ P ↔ y + u ∈ P)) :
    f i ∈ P ↔ f j ∈ P := by
  have hij : (i : ℝ) < (j : ℝ) + 2 := by linarith [(abs_lt.mp hi).2, (abs_lt.mp hj).1]
  have hji : (j : ℝ) < (i : ℝ) + 2 := by linarith [(abs_lt.mp hj).2, (abs_lt.mp hi).1]
  have hij' : i < j + 2 := by exact_mod_cast hij
  have hji' : j < i + 2 := by exact_mod_cast hji
  have hsucc (l : ℤ) : f (l + 1) = f l + u := by
    rw [hf, hf, add_zsmul, one_zsmul, add_assoc]
  rcases (show i = j ∨ j = i + 1 ∨ i = j + 1 by omega) with rfl | rfl | rfl
  · rfl
  · rw [hsucc] at hjR ⊢
    exact hstep _ hiR hjR
  · rw [hsucc] at hiR ⊢
    exact (hstep _ hjR hiR).symm

/-- Suppose membership in `P` is preserved by each of three displacements whenever both
endpoints lie in the closed ball of radius `‖x‖ + (‖v‖ + ‖w‖ + ‖d‖)`. If `0 ∈ P`, rounding
any real coefficients for `x` to integers within strict distance one gives a point of `P` within
distance `‖v‖ + ‖w‖ + ‖d‖` of `x`. -/
theorem rounded_zsmul_mem_of_bounded_steps {P : Set E} {x v w d : E} {a b c : ℝ} {i j k : ℤ}
    (hcoord : x = a • v + b • w + c • d)
    (hi : |(i : ℝ) - a| < 1) (hj : |(j : ℝ) - b| < 1) (hk : |(k : ℝ) - c| < 1)
    (hzero : 0 ∈ P)
    (hstep : ∀ u ∈ ({v, w, d} : Set E), ∀ z : E, ‖z‖ ≤ ‖x‖ + (‖v‖ + ‖w‖ + ‖d‖) →
      ‖z + u‖ ≤ ‖x‖ + (‖v‖ + ‖w‖ + ‖d‖) → (z ∈ P ↔ z + u ∈ P)) :
    i • v + j • w + k • d ∈ P ∧ ‖i • v + j • w + k • d - x‖ ≤ ‖v‖ + ‖w‖ + ‖d‖ := by
  let F (i j k : ℤ) : E := i • v + j • w + k • d
  let Close (t : I) (i j k : ℤ) : Prop :=
    |(i : ℝ) - (t : ℝ) * a| < 1 ∧ |(j : ℝ) - (t : ℝ) * b| < 1 ∧ |(k : ℝ) - (t : ℝ) * c| < 1
  let R := ‖x‖ + (‖v‖ + ‖w‖ + ‖d‖)
  have hbound {t : I} {i j k : ℤ} (ht : Close t i j k) : ‖F i j k‖ ≤ R := by
    have ht' : (t : ℝ) • x = ((t : ℝ) * a) • v + ((t : ℝ) * b) • w + ((t : ℝ) * c) • d := by
      rw [hcoord, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hnorm : ‖(t : ℝ) • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    calc
      ‖F i j k‖ = ‖(t : ℝ) • x + (F i j k - (t : ℝ) • x)‖ := by
        congr 1
        abel
      _ ≤ ‖(t : ℝ) • x‖ + ‖F i j k - (t : ℝ) • x‖ := norm_add_le _ _
      _ ≤ R := add_le_add hnorm (by
        rw [ht']
        exact norm_zsmul_sum_sub_le v w d ht.1 ht.2.1 ht.2.2)
  -- The coordinate constraints allow changing one integer at a time inside the same ball.
  have hmem {t : I} {i j k i' j' k' : ℤ} (ht : Close t i j k) (ht' : Close t i' j' k') :
      F i j k ∈ P ↔ F i' j' k' ∈ P := by
    have ht₁ : Close t i' j k := ⟨ht'.1, ht.2⟩
    have ht₂ : Close t i' j' k := ⟨ht'.1, ht'.2.1, ht.2.2⟩
    calc
      F i j k ∈ P ↔ F i' j k ∈ P :=
        mem_iff_of_close (f := fun l ↦ F l j k) (z := j • w + k • d)
          (by
            intro l
            dsimp [F]
            abel) ht.1 ht'.1 (hbound ht) (hbound ht₁) (hstep v (by simp))
      _ ↔ F i' j' k ∈ P :=
        mem_iff_of_close (f := fun l ↦ F i' l k) (z := i' • v + k • d)
          (by
            intro l
            dsimp [F]
            abel) ht.2.1 ht'.2.1 (hbound ht₁) (hbound ht₂) (hstep w (by simp))
      _ ↔ F i' j' k' ∈ P :=
        mem_iff_of_close (f := fun l ↦ F i' j' l) (z := i' • v + j' • w)
          (fun _ ↦ rfl) ht.2.2 ht'.2.2 (hbound ht₂) (hbound ht') (hstep d (by simp))
  have hopen (i j k : ℤ) : IsOpen {t : I | Close t i j k} := by
    have hcoordOpen (l : ℤ) (r : ℝ) : IsOpen {t : I | |(l : ℝ) - (t : ℝ) * r| < 1} :=
      isOpen_lt (continuous_const.sub (continuous_subtype_val.mul continuous_const)).abs
        continuous_const
    exact (hcoordOpen i a).inter ((hcoordOpen j b).inter (hcoordOpen k c))
  -- Existence of a rounded point in `P` is locally constant along the segment.
  let U : Set I := {t | ∃ i j k : ℤ, Close t i j k ∧ F i j k ∈ P}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨i, j, k, ht, hm⟩
    exact Filter.mem_of_superset ((hopen i j k).mem_nhds ht) (fun _ hs ↦ ⟨i, j, k, hs, hm⟩)
  have hUcompl : IsOpen Uᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro t ht
    let i := ⌊(t : ℝ) * a⌋
    let j := ⌊(t : ℝ) * b⌋
    let k := ⌊(t : ℝ) * c⌋
    have hclose : Close t i j k :=
      ⟨abs_floor_sub_lt_one _, abs_floor_sub_lt_one _, abs_floor_sub_lt_one _⟩
    have hout : F i j k ∉ P := fun hm ↦ ht ⟨i, j, k, hclose, hm⟩
    apply Filter.mem_of_superset ((hopen i j k).mem_nhds hclose)
    rintro s hs ⟨i', j', k', hs', hm⟩
    exact hout ((hmem hs hs').mpr hm)
  have hUzero : (0 : I) ∈ U := ⟨0, 0, 0, by simp [Close], by simpa [F] using hzero⟩
  have hUuniv : U = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hUcompl, hU⟩ ⟨0, hUzero⟩
  have hUone : (1 : I) ∈ U := by
    rw [hUuniv]
    exact mem_univ _
  obtain ⟨i', j', k', hone, hpoint⟩ := hUone
  have hclose : Close 1 i j k := by simpa [Close] using And.intro hi (And.intro hj hk)
  refine ⟨(hmem hclose hone).mpr hpoint, ?_⟩
  rw [hcoord]
  exact norm_zsmul_sum_sub_le v w d hi hj hk

/-- If membership in `P` is preserved by `v` and `w` between endpoints of norm at most
`‖x‖ + (‖v‖ + ‖w‖)`, then the real linear combination `x` of `v` and `w` is within distance
`‖v‖ + ‖w‖` of some point of `P` whenever `0 ∈ P`. -/
theorem exists_mem_norm_sub_le_of_bounded_steps {P : Set E} {x v w : E} {a b : ℝ}
    (hcoord : x = a • v + b • w) (hzero : 0 ∈ P)
    (hstep : ∀ u ∈ ({v, w} : Set E), ∀ z : E, ‖z‖ ≤ ‖x‖ + (‖v‖ + ‖w‖) →
      ‖z + u‖ ≤ ‖x‖ + (‖v‖ + ‖w‖) → (z ∈ P ↔ z + u ∈ P)) :
    ∃ y ∈ P, ‖y - x‖ ≤ ‖v‖ + ‖w‖ := by
  have hcoord' : x = a • v + b • w + (0 : ℝ) • (0 : E) := by simpa using hcoord
  have h := rounded_zsmul_mem_of_bounded_steps hcoord' (abs_floor_sub_lt_one a)
    (abs_floor_sub_lt_one b) (show |((0 : ℤ) : ℝ) - 0| < 1 by simp) hzero
    (by
      intro u hu z hz hzu
      rcases (show u ∈ ({v, w} : Set E) ∨ u = 0 by simpa [or_assoc] using hu) with hu | rfl
      · exact hstep u hu z (by simpa using hz) (by simpa using hzu)
      · simp)
  exact ⟨⌊a⌋ • v + ⌊b⌋ • w, by simpa using h⟩

/-- The part of `P` in the closed ball of radius `‖v‖ + ‖w‖ + ‖d‖` is infinite if it
contains `0` and membership in `P` is preserved by steps of `v`, `w` and `d` inside that ball.
The displacement `d` must lie in the real span of `v` and `w` and have infinite order modulo
their integer span. -/
theorem infinite_of_bounded_steps {P : Set E} {v w d : E} {α β : ℝ}
    (hcoord : d = α • v + β • w)
    (horder : ∀ (k : ℕ), 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w)
    (hzero : 0 ∈ P)
    (hstep : ∀ u ∈ ({v, w, d} : Set E), ∀ x : E, ‖x‖ ≤ ‖v‖ + ‖w‖ + ‖d‖ →
      ‖x + u‖ ≤ ‖v‖ + ‖w‖ + ‖d‖ → (x ∈ P ↔ x + u ∈ P)) :
    {x ∈ P | ‖x‖ ≤ ‖v‖ + ‖w‖ + ‖d‖}.Infinite := by
  let i (k : ℕ) : ℤ := ⌊-((k : ℝ) * α)⌋
  let j (k : ℕ) : ℤ := ⌊-((k : ℝ) * β)⌋
  let x (k : ℕ) : E := i k • v + j k • w + k • d
  have hx (k : ℕ) : x k ∈ P ∧ ‖x k‖ ≤ ‖v‖ + ‖w‖ + ‖d‖ := by
    have hcoord' : (0 : E) = -((k : ℝ) * α) • v + -((k : ℝ) * β) • w + (k : ℝ) • d := by
      simp only [hcoord, smul_add, smul_smul, neg_smul]
      abel
    have h := rounded_zsmul_mem_of_bounded_steps hcoord'
      (abs_floor_sub_lt_one (-((k : ℝ) * α))) (abs_floor_sub_lt_one (-((k : ℝ) * β)))
      (show |((k : ℤ) : ℝ) - (k : ℝ)| < 1 by simp) hzero
      (fun u hu z hz hzu ↦ hstep u hu z (by simpa using hz) (by simpa using hzu))
    simpa only [natCast_zsmul, sub_zero, x, i, j] using h
  have hinj : Function.Injective x := by
    intro a b he
    wlog hab : a ≤ b generalizing a b
    · exact (this he.symm (le_of_not_ge hab)).symm
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hab hne
    refine horder (b - a) (Nat.sub_pos_of_lt hlt) (i a - i b) (j a - j b) ?_
    rw [sub_zsmul, sub_zsmul, ← Nat.cast_smul_eq_nsmul ℤ,
      Int.ofNat_sub hab, sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_zero]
    change i a • v + j a • w + a • d = i b • v + j b • w + b • d at he
    convert sub_eq_zero.mpr he.symm using 1
    abel
  refine (infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact hx k

end TDCSG

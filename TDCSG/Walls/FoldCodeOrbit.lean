/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FoldCodeGeometry
public import TDCSG.Group

/-!
# Loss after identifying the angular register

One left-disk orbit contains all five directions at any fixed radial level.
Tracing out both address and direction leaves a constant normalized matrix.
-/

@[expose] public section

open TDCSG.Physics.Code TDCSG.Five.Label
open scoped ComplexConjugate

namespace TDCSG.Five.FoldCode

noncomputable section

/-- Discard direction after tracing out the address in the translated charts. -/
def radialDensity (x y : Symbol → ℂ) (c d : Symbol) : ℂ :=
  ∑ b : Symbol, foldedDensity x y (folded (b,c)) (folded (b,d))

/-- Probability of a classical event in a coordinate measurement after folding. -/
def eventMass (P : ℂ → Prop) (x : Symbol → ℂ) : ℝ :=
  ∑ s : Pair, Set.indicator {z | P z} (fun _ ↦ (foldedDensity x x (folded s) (folded s)).re)
    (folded s)

theorem left_turn {r : ℝ} (hr : 1 / 2 ≤ r) (b c : Symbol) :
    permA 5 r (folded (b,c)) = folded (b + 4,c) := by
  rw [permA_apply, genA, diskRotation_of_mem (folded_mem hr (b,c)), rotation]
  simp only [Nat.cast_ofNat, exp_rotationAngle_five, leftCenter, folded, offset,
    add_sub_cancel_left, dir_add, show dir 4 = zeta ^ 4 by rfl]
  ring

theorem folded_orbit {r : ℝ} (hr : 1 / 2 ≤ r) (b b' c : Symbol) :
    folded (b',c) ∈ orbit 5 5 r r (folded (b,c)) := by
  have step {i : Symbol} (h : folded (i,c) ∈ orbit 5 5 r r (folded (b,c))) :
      folded (i + 4,c) ∈ orbit 5 5 r r (folded (b,c)) := by
    rw [← left_turn hr]
    exact apply_mem_orbit (permA_mem_GG 5 5 r r) h
  have h : ∀ i j : Fin 5, j = i ∨ j = i+4 ∨ j = i+4+4 ∨ j = i+4+4+4 ∨
      j = i+4+4+4+4 := by decide
  have h₀ := mem_orbit_self 5 5 r r (folded (b,c))
  rcases h b b' with rfl | rfl | rfl | rfl | rfl
  · exact h₀
  · exact step h₀
  · exact step (step h₀)
  · exact step (step (step h₀))
  · exact step (step (step (step h₀)))

theorem radialDensity_eq (x y : Symbol → ℂ) (c d : Symbol) :
    radialDensity x y c d = if c = d then overlap y x / 5 else 0 := by
  have hk := knill_laflamme .radial y x d c
  simp only [show d = c ↔ c = d from eq_comm] at hk
  rw [← hk]
  simp only [radialDensity, foldedDensity_eq, Patch.Correctable.erase, overlap]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]
  rfl

theorem radialDensity_normalized {x : Symbol → ℂ} (hx : overlap x x = 1) :
    radialDensity x x = fun c d ↦ if c = d then (1 : ℂ) / 5 else 0 := by
  funext c d
  rw [radialDensity_eq, hx]

/-- Even a nonlinear decoder on the residual matrix cannot recover all normalized inputs. -/
theorem no_recovery :
    ¬ ∃ D : (Symbol → Symbol → ℂ) → Symbol → Symbol → ℂ,
      ∀ x : Symbol → ℂ, overlap x x = 1 →
        ∀ b c, D (radialDensity x x) b c = x b * conj (x c) := by
  rintro ⟨D,h⟩
  have hn (j : Symbol) : overlap (ket j) (ket j) = 1 := by simp [overlap_ket]
  have h₀ := h (ket 0) (hn 0) 0 0
  have h₁ := h (ket 1) (hn 1) 0 0
  rw [radialDensity_normalized (hn 0)] at h₀
  rw [radialDensity_normalized (hn 1)] at h₁
  have he := h₀.symm.trans h₁
  norm_num [ket] at he

/-- Every orbit-invariant event has a fixed probability for arbitrary normalized inputs. -/
theorem eventMass_eq {r : ℝ} (hr : 1 / 2 ≤ r) {P : ℂ → Prop}
    (hP : ∀ z w, w ∈ orbit 5 5 r r z → (P z ↔ P w))
    {x : Symbol → ℂ} (hx : overlap x x = 1) :
    eventMass P x = ∑ c : Symbol, Set.indicator {z | P z} (fun _ ↦ (1 : ℝ) / 5) (folded (0,c)) := by
  rw [eventMass, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have he (b : Symbol) : P (folded (b,c)) ↔ P (folded (0,c)) :=
    hP _ _ (folded_orbit hr b 0 c)
  by_cases h : P (folded (0,c))
  · have hd := congrArg Complex.re (radialDensity_eq x x c c)
    simp [radialDensity, Complex.re_sum, hx] at hd
    simpa only [one_div, Set.indicator_of_mem (show folded (0,c) ∈ {z | P z} from h),
      Set.indicator_of_mem (show folded (_,c) ∈ {z | P z} from (he _).mpr h)] using hd
  · simp [Set.indicator, he, h]

/-- No event tested on the orbit label can distinguish logical basis inputs. -/
theorem eventMass_ket {r : ℝ} (hr : 1 / 2 ≤ r) {P : ℂ → Prop}
    (hP : ∀ z w, w ∈ orbit 5 5 r r z → (P z ↔ P w)) (j k : Symbol) :
    eventMass P (ket j) = eventMass P (ket k) := by
  have hn (i : Symbol) : overlap (ket i) (ket i) = 1 := by simp [overlap_ket]
  rw [eventMass_eq hr hP (hn j), eventMass_eq hr hP (hn k)]

end

end TDCSG.Five.FoldCode

end

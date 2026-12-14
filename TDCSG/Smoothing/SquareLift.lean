/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SquareLiftWords
public import TDCSG.Walls.MatchingCode
import Mathlib.NumberTheory.Real.Irrational

/-!
# From the smooth square orbit to the five-register obstruction

A forward word in two radial twists acts on all six sites and their half-angle spin lines.
At both square parameters the resulting monomials are precisely the signed word table.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Smoothing.SquareLift

open FourierOrbit MatchingCode MatchingCode.Five

/-- The hypotheses on the actual smooth turns at the two squared distances. -/
structure Profile (a h : ℝ) (n : ℕ) : Prop where
  order : 3 ≤ n
  width : h ≠ 0
  active : activation (logisticCoordinate a h (1 / 2)) = n / 4
  fixed : (5 / 2 : ℝ) = a + h * endpointLogOdds

theorem order_four : Profile (3 / 2) (1 / endpointLogOdds) 4 := by
  have hw := div_mul_cancel₀ (1 : ℝ) endpointLogOdds_pos.ne'
  have hh : 1 / endpointLogOdds ≠ 0 := div_ne_zero one_ne_zero endpointLogOdds_pos.ne'
  refine ⟨by decide, hh, ?_, by rw [hw]; norm_num⟩
  rw [show (↑(4 : ℕ) : ℝ) / 4 = 1 by norm_num, activation_logistic_eq_one_iff hh, hw]
  norm_num

theorem order_three :
    let h := 2 / (endpointLogOdds + threeQuarterLogOdds)
    Profile (1 / 2 + h * threeQuarterLogOdds) h 3 := by
  let h := 2 / (endpointLogOdds + threeQuarterLogOdds)
  have hp := add_pos endpointLogOdds_pos threeQuarterLogOdds_pos
  have hw : h * (endpointLogOdds + threeQuarterLogOdds) = 2 := div_mul_cancel₀ _ hp.ne'
  have hh : h ≠ 0 := div_ne_zero (by norm_num) hp.ne'
  change Profile (1 / 2 + h * threeQuarterLogOdds) h 3
  rw [mul_add] at hw
  refine ⟨by decide, hh, ?_, by linarith⟩
  have he := logisticCoordinate_logOdds (1 / 2 + h * threeQuarterLogOdds) hh threeQuarterLogOdds
  rw [add_sub_cancel_right] at he
  rw [he, activation_threeQuarterLogOdds, Nat.cast_ofNat]

/-- A smooth step on position and spin amplitude. Half the signed turn is taken before reduction. -/
def step (a h : ℝ) (n : ℕ) (left right : Bool) (v : ℂ × ℂ) (side : Bool) : ℂ × ℂ :=
  let c := Chart.center side
  let f := turns a h n (if side then right else left)
  (twist c f v.1, phase (f ‖v.1 - c‖ / 2) * v.2)

/-- One common forward word on the actual complex sites, starting with unit amplitudes. -/
def action (a h : ℝ) (n : ℕ) (left right : Bool) : Action Site :=
  fun π φ ↦ ∃ w : List Bool, ∀ i, w.foldl (step a h n left right)
    (squaresAtEdge.vertex i, 1) = (squaresAtEdge.vertex (π i), φ i)

/-- Convert the eighth-turn counter to a complex phase. -/
def root (e : Fin 8) : ℂ := phase (1 / 8) ^ e.val

@[simp] theorem norm_root (e : Fin 8) : ‖root e‖ = 1 := by simp [root]

@[simp] theorem root_zero : root 0 = 1 := pow_zero _

theorem root_two : root 2 = Complex.I := by
  change phase (1 / 8) ^ 2 = _
  rw [← phase_nat_mul, phase, Circle.coe_exp,
    show 2 * Real.pi * ((2 : ℕ) * (1 / 8 : ℝ)) = Real.pi / 2 by push_cast; ring,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

theorem root_six : root 6 = -Complex.I := by
  change phase (1 / 8) ^ (2 * 3) = _
  rw [pow_mul, show phase (1 / 8) ^ 2 = Complex.I from root_two, Complex.I_pow_three]

theorem root_add (e f : Fin 8) : root (e + f) = root e * root f := by
  have he : phase (1 / 8) ^ 8 = 1 := by
    rw [show 8 = 2 * 4 by rfl, pow_mul, show phase (1 / 8) ^ 2 = Complex.I from root_two,
      Complex.I_pow_four]
  unfold root
  rw [Fin.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (e.val + f.val) 8, pow_add, pow_mul, he, one_pow, mul_one]

private theorem root_seven : root 7 = phase (-1 / 4 / 2) := by
  have h : phase (1 / 8) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply mul_right_cancel₀ h
  have he : phase (1 / 8) = root 1 := (pow_one _).symm
  rw [he, ← root_add, show (7 + 1 : Fin 8) = 0 by rfl, root_zero, ← he, ← phase_add,
    show (-1 : ℝ) / 4 / 2 + 1 / 8 = 0 by ring, phase_zero]

variable {a h : ℝ} {n : ℕ} (P : Profile a h n) (left right : Bool)

include P in
theorem step_eq (side : Bool) (i : Site) (z : ℂ) :
    let l := letter left right side
    step a h n left right (squaresAtEdge.vertex i, z) side =
      (squaresAtEdge.vertex (move l i), root (tick l i) * z) := by
  dsimp only [step]
  rw [twist_squaresAtEdge P.order P.width P.active P.fixed,
    turns_squaresAtEdge P.order P.width P.active P.fixed, move_eq_next]
  congr 2
  unfold tick
  simp only [move_eq_self_iff, letter]
  by_cases hact : squaresAtEdge.radiusSq side (squaresAtEdge.site i) = squaresAtEdge.active
  · rw [ite_eq_left hact, ite_eq_right (not_not.mpr hact)]
    suffices ∀ b : Bool, phase ((if b then 1 else -1) / 4 / 2) =
        root (if b then 1 else 7) from this (if side then right else left)
    rintro (_ | _)
    · exact root_seven.symm
    · change phase (1 / 4 / 2) = root 1
      rw [show (1 : ℝ) / 4 / 2 = 1 / 8 by ring]
      exact (pow_one _).symm
  · rw [ite_eq_right hact, ite_eq_left hact, zero_div, phase_zero, root_zero]

include P in
/-- Exact transfer of a chronological word from the continuous action to the finite table. -/
theorem run_eq (v : List Bool) (i : Site) (z : ℂ) :
    let w := v.map (letter left right)
    v.foldl (step a h n left right) (squaresAtEdge.vertex i, z) =
      (squaresAtEdge.vertex (dest w i), root (ticks w i) * z) := by
  induction v generalizing i z with
  | nil => simp [ticks, dest]
  | cons side v ih =>
    simp only [List.foldl_cons, step_eq P, ih, List.map_cons, dest, ticks, root_add]
    congr 1
    ring

theorem vertex_injective : Function.Injective squaresAtEdge.vertex :=
  squaresAtEdge.point_injective.comp
    (show Function.Injective squaresAtEdge.site from by unfold Function.Injective; decide +kernel)

/-- The signed word table, independent of the Fourier parameters and orientations. -/
def table : Action Site := fun π φ ↦ ∃ w, π = perm w ∧ φ = fun i ↦ root (ticks w i)

include P in
/-- Any fixed generator orientations give exactly the signed table, with all phases retained. -/
theorem action_eq_table : action a h n left right = table := by
  funext π φ
  apply propext
  constructor
  · rintro ⟨v, hv⟩
    simp only [run_eq P, mul_one, Prod.mk.injEq] at hv
    exact ⟨v.map (letter left right), Equiv.ext fun i ↦ vertex_injective (hv i).1.symm,
      funext fun i ↦ (hv i).2.symm⟩
  · rintro ⟨w, rfl, rfl⟩
    obtain ⟨v, hv⟩ := forward_word left right w
    refine ⟨v, fun i ↦ ?_⟩
    simp only [run_eq P, mul_one, (hv i).1, (hv i).2]
    rfl

/-- Concatenation of words reads the second phase at the first image. -/
theorem table_comp {π σ : Equiv.Perm Site} {φ ψ : Site → ℂ}
    (hπ : table π φ) (hσ : table σ ψ) :
    table (π.trans σ) (fun i ↦ ψ (π i) * φ i) := by
  obtain ⟨u, rfl, rfl⟩ := hπ
  obtain ⟨v, rfl, rfl⟩ := hσ
  refine ⟨u ++ v, Equiv.ext fun i ↦ (dest_append u v i).symm, funext fun i ↦ ?_⟩
  rw [ticks_append, root_add, mul_comm]
  rfl

theorem table_pair (x y : Site) (hxy : x ≠ y) : table (Equiv.refl Site) (pairPhase x y) := by
  obtain ⟨w, hw⟩ := pair_loop x y hxy
  refine ⟨w, Equiv.ext fun i ↦ (hw i).1.symm, funext fun i ↦ ?_⟩
  rw [(hw i).2]
  simp only [pairPhase, apply_ite root, root_two, root_six, root_zero]

theorem table_rich : Rich table := by
  constructor
  · exact ⟨[], rfl, funext fun _ ↦ root_zero.symm⟩
  · rintro _ _ ⟨w, rfl, rfl⟩ i
    exact norm_ne_zero_iff.mp (by simp)
  · intro f hf ρ
    obtain ⟨w, hw⟩ := three_transitive f (f ∘ ρ) hf (hf.comp ρ.injective)
    exact ⟨_, _, ⟨w, rfl, rfl⟩, hw⟩
  · intro f g hfg
    obtain ⟨x, y, hxy, he⟩ := exists_separating_pair (by simp [Site]) f g hfg
    exact ⟨_, he, fun _ _ hπ ↦ table_comp (table_pair x y hxy) hπ⟩

include P in
theorem rich : Rich (action a h n left right) := by
  rw [action_eq_table P]
  exact table_rich

include P in
/-- On either smooth square orbit the same-erased-letter tests force every entry to vanish. -/
theorem five_zero {V : Code Site} (hv : CollectiveKL (action a h n left right) V)
    (x : Fin 5 → Site) : V x = 0 :=
  (rich P left right).zero hv x

/-- The three-site chart puts a vertex at the center of the right twist. -/
theorem triangle_center : (triangleAtCenter false).vertex 0 = 1 := by
  apply Complex.ext <;> norm_num [Chart.vertex, Chart.point, triangleAtCenter]

theorem center_turn :
    turns 2 (1 / endpointLogOdds) 3 true 0 = (2495 + 1602 * Real.sqrt 3) / 13182 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hx : logisticCoordinate 2 (1 / endpointLogOdds) 0 = (6 * Real.sqrt 3 - 2) / 13 := by
    rw [logisticCoordinate, show (0 - 2) / (1 / endpointLogOdds) =
        -(endpointLogOdds + endpointLogOdds) by rw [one_div, div_inv_eq_mul]; ring,
      Real.exp_neg, Real.exp_add, endpointLogOdds, Real.exp_log (by positivity)]
    field_simp
    linear_combination (-24 * Real.sqrt 3 - 12) * hs
  simp only [turns, ↓reduceIte, sq, mul_zero, hx, one_mul, activation, Nat.cast_ofNat]
  linear_combination (72 - 72 * Real.sqrt 3) / 2197 * hs

/-- A finite planar orbit can have an infinite half-angle lift. The right twist fixes this
vertex but no positive power returns its spin amplitude. -/
theorem center_infinite (k : ℕ) (hk : k ≠ 0) :
    let z := (triangleAtCenter false).vertex 0
    (step 2 (1 / endpointLogOdds) 3 true true (z, 1) true).2 ^ k ≠ 1 := by
  have hi : Irrational ((2495 + 1602 * Real.sqrt 3) / 13182 / 2) := by
    have hs := Nat.Prime.irrational_sqrt (show Nat.Prime 3 by decide)
    have hm := hs.natCast_mul (show 1602 ≠ 0 by decide)
    have hd := (hm.natCast_add 2495).div_natCast (show 13182 ≠ 0 by decide)
    simpa using hd.div_natCast (show 2 ≠ 0 by decide)
  simp only [triangle_center, step, Chart.center, ↓reduceIte, sub_self, norm_zero,
    center_turn, mul_one, ← phase_nat_mul, ne_eq, phase_eq_one_iff]
  rintro ⟨m, hm⟩
  exact (hi.natCast_mul hk).ne_int m hm

end TDCSG.Smoothing.SquareLift

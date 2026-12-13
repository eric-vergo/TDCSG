/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenFourCosets
import TDCSG.CriticalRadius.AlgebraicLines
import TDCSG.CriticalRadius.SevenChordCopy
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Prod

/-!
# At least five parallel lines for order-seven switch walks

Two projections, before and after multiplication by the primitive seventh root, control
the rank obstruction for a line. The finite four-coset obstruction then bounds the number
of occupied parallel lines.
-/

@[expose] public section

open Complex Set
open scoped BigOperators Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

/-- The transverse coordinate for lines of direction `V`. -/
noncomputable def parallelLineHeight (V : ℂ) : ℂ →ₗ[ℚ] ℝ :=
  (Complex.imLm.restrictScalars ℚ).comp (LinearMap.mulLeft ℚ V⁻¹)

/-- The transverse coordinate is the imaginary part after dividing by the direction. -/
theorem parallelLineHeight_apply (V z : ℂ) : parallelLineHeight V z = (z / V).im := by
  change (V⁻¹ * z).im = _
  rw [div_eq_mul_inv, mul_comm]

/-- A real multiple of the direction has transverse coordinate zero. -/
theorem parallelLineHeight_real_mul_self {V : ℂ} (hV : V ≠ 0) (t : ℝ) :
    parallelLineHeight V ((t : ℂ) * V) = 0 := by
  rw [parallelLineHeight_apply, mul_div_cancel_right₀ _ hV, ofReal_im]

private theorem zeta_im_ne_zero : (ζ).im ≠ 0 := by
  have hz : ζ = exp ((↑(2 * π / 7 : ℝ) : ℂ) * I) := by
    rw [FoldedWalk.zeta_eq_exp]
    push_cast
    ring_nf
  rw [hz, exp_ofReal_mul_I_im]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

/-- A line has enough transverse direction rank for the order-seven coset bound. Rotation
by the seventh root gives a second independent transverse coordinate. -/
theorem hasSevenDirectionRank_parallel_line {V : ℂ} (hV : V ≠ 0) :
    HasSevenDirectionRank (parallelLineHeight V).ker.toAddSubgroup := by
  intro J _ hJ x m hm e he
  let P := parallelLineHeight V
  let S := Submodule.span ℚ (range fun j ↦ P (x j))
  let F := P.prod (P.comp (LinearMap.mulLeft ℚ ζ))
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h₁ : (z / V).im = 0 := by
      rw [← parallelLineHeight_apply]
      exact congrArg Prod.fst hz
    have h₂ : (ζ * (z / V)).im = 0 := by
      rw [← mul_div_assoc, ← parallelLineHeight_apply]
      exact congrArg Prod.snd hz
    rw [mul_im, h₁, mul_zero, zero_add] at h₂
    have hRe : (z / V).re = 0 := (mul_eq_zero.1 h₂).resolve_left zeta_im_ne_zero
    exact (div_eq_zero_iff.1 (Complex.ext hRe h₁)).resolve_right hV
  let w (d : Fin 7) : ℂ := m • (2 * ζ ^ (d : ℕ))
  have hw (d : Fin 7) : P (w d) ∈ S := by
    have h : P (w d - ∑ j, e d j • x j) = 0 := he d
    rw [map_sub, sub_eq_zero, map_sum] at h
    rw [h]
    exact S.sum_mem fun j _ ↦ by
      rw [map_zsmul]
      exact S.toAddSubgroup.zsmul_mem (Submodule.subset_span (mem_range_self j)) _
  let q (d : Fin 6) : S × S := (⟨P (w d.castSucc), hw _⟩, ⟨P (w d.succ), hw _⟩)
  have hq : (S.subtype.prodMap S.subtype) ∘ q = F ∘ fun d : Fin 6 ↦ w d.castSucc := by
    funext d
    refine Prod.ext rfl ?_
    change P (w d.succ) = P (ζ * w d.castSucc)
    congr 1
    simp only [w, Fin.val_castSucc, Fin.val_succ, pow_succ, zsmul_eq_mul]
    ring
  have hlin := (linearIndependent_seven_direction_multiples hm).map_injOn F hF.injOn
  have hlinq : LinearIndependent ℚ q :=
    LinearIndependent.of_comp (S.subtype.prodMap S.subtype) (hq.symm ▸ hlin)
  let : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (finite_range _)
  have hcard := hlinq.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_prod] at hcard
  have hS : Module.finrank ℚ S ≤ Fintype.card J :=
    finrank_range_le_card (R := ℚ) (fun j ↦ P (x j))
  omega

/-- Two points have the same transverse coordinate exactly when they lie on the same line
of direction `V`. -/
theorem parallelLineHeight_eq_iff {V z w : ℂ} (hV : V ≠ 0) :
    parallelLineHeight V z = parallelLineHeight V w ↔ ∃ t : ℝ, z = w + (t : ℂ) * V := by
  constructor
  · intro h
    let q := (z - w) / V
    have him : q.im = 0 := by
      rw [show q.im = parallelLineHeight V (z - w) from (parallelLineHeight_apply _ _).symm,
        map_sub, h, sub_self]
    have hre : (q.re : ℂ) = q := Complex.ext (ofReal_re _) ((ofReal_im _).trans him.symm)
    refine ⟨q.re, ?_⟩
    rw [hre]
    change z = w + (z - w) / V * V
    rw [div_mul_cancel₀ _ hV]
    abel
  · rintro ⟨t, rfl⟩
    rw [map_add, parallelLineHeight_real_mul_self hV, add_zero]

/-- At radius at most `1.6236`, an infinite-range order-seven switch walk needs at least
five representatives in every parallel line cover. -/
theorem five_le_card_switch_parallel_line_cover {r : ℝ} {p V : ℂ} {a c : ℕ → ℂ}
    {A : Finset ℂ} (hV : V ≠ 0) (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcover : ∀ i, ∃ b ∈ A, ∃ t : ℝ, a i = b + (t : ℂ) * V)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    5 ≤ A.card := by
  refine five_le_card_switch_coset_cover_of_direction_rank
    (hasSevenDirectionRank_parallel_line hV) hr hinf (fun i ↦ ?_) hcenter hactive hstep
  obtain ⟨b, hb, hbline⟩ := hcover i
  refine ⟨b, hb, ?_⟩
  change parallelLineHeight V (a i - b) = 0
  rw [map_sub, (parallelLineHeight_eq_iff hV).2 hbline, sub_self]

/-- At radius at most `1.6236`, an infinite-range order-seven switch walk visits at least
five distinct lines in every nonzero direction. -/
theorem five_le_encard_switch_parallel_lines_of_radius_le {r : ℝ} {p V : ℂ} {a c : ℕ → ℂ}
    (hV : V ≠ 0) (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    5 ≤ (range fun i ↦ parallelLineHeight V (a i)).encard := by
  classical
  let P := parallelLineHeight V
  let S := range fun i ↦ P (a i)
  change 5 ≤ S.encard
  by_cases hS : S.Finite
  · let b (y : ℝ) := (y : ℂ) * I * V
    let A := hS.toFinset.image b
    have hb (y : ℝ) : P (b y) = y := by
      change parallelLineHeight V ((y : ℂ) * I * V) = y
      rw [parallelLineHeight_apply, mul_div_cancel_right₀ _ hV, mul_im]
      simp
    have hcover (i : ℕ) : ∃ z ∈ A, ∃ t : ℝ, a i = z + (t : ℂ) * V :=
      ⟨b (P (a i)), Finset.mem_image.2 ⟨P (a i), hS.mem_toFinset.2 (mem_range_self i), rfl⟩,
        (parallelLineHeight_eq_iff hV).1 (hb _).symm⟩
    have hcard := five_le_card_switch_parallel_line_cover hV hr hinf hcover hcenter hactive hstep
    rw [hS.encard_eq_coe_toFinset_card]
    exact_mod_cast hcard.trans Finset.card_image_le
  · simp [Infinite.encard_eq hS]

/-- At the order-seven critical radius, an infinite-range switch walk visits at least five
distinct lines in every nonzero direction. -/
theorem five_le_encard_switch_parallel_lines_criticalRadius {p V : ℂ} {a c : ℕ → ℂ}
    (hV : V ≠ 0) (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius 7)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    5 ≤ (range fun i ↦ parallelLineHeight V (a i)).encard :=
  five_le_encard_switch_parallel_lines_of_radius_le hV
    (criticalRadius_le_chordCopy.trans (by norm_num)) hinf hcenter hactive hstep

/-- Any finite line cover of an infinite-range order-seven switch walk at radius at most
`1.6236` contains at least five distinct parallel lines. -/
theorem exists_five_parallel_lines_of_switch_line_cover {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {T : Finset (ℂ × ℂ)} (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcover : ∀ i, ∃ l ∈ T, ∃ t : ℝ, a i = l.1 + (t : ℂ) * l.2)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ V : ℂ, V ≠ 0 ∧
      5 ≤ {y : ℝ | ∃ l ∈ T, l.2 ≠ 0 ∧ (∃ s : ℝ, l.2 = (s : ℂ) * V) ∧
        y = parallelLineHeight V l.1}.encard := by
  classical
  obtain ⟨x, y, hinj, hsub, hstep'⟩ :=
    exists_injective_switch_walk_in_range (n := 7) (by decide) hinf hcenter hactive hstep
  have hdata (i : ℕ) : ∃ j : ℕ, a j = x i ∧ c j = y i := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact ⟨j, Prod.mk.inj hj⟩
  choose j hj using hdata
  have hy (i : ℕ) : y i ∈ ({leftCenter, rightCenter} : Set ℂ) := (hj i).2 ▸ hcenter (j i)
  have hx (i : ℕ) : dist p (x i) ≤ r := (hj i).1 ▸ hactive (j i)
  have hyfin : (range y).Finite :=
    ((finite_singleton rightCenter).insert leftCenter).subset (range_subset_iff.2 hy)
  have hlines (i : ℕ) : ∃ l ∈ T, ∃ t : ℝ, x i = l.1 + (t : ℂ) * l.2 :=
    (hj i).1 ▸ hcover (j i)
  choose l hl t ht using hlines
  have hlfin : (range l).Finite := T.finite_toSet.subset (range_subset_iff.2 hl)
  obtain ⟨N, hV, hparallel⟩ := exists_parallel_tail (p := 0)
    (fun i ↦ by simpa only [sub_zero] using ht i) hinj hlfin hyfin
    (finite_range_switch_displacement (n := 7) (by decide) hy hstep')
  let V := (l N).2
  have hinf' : (range fun i ↦ x (N + i)).Infinite := by
    intro hfin
    have hinj' : Function.Injective (fun i ↦ (x (N + i), y (N + i))) :=
      fun _ _ he ↦ Nat.add_left_cancel (hinj he)
    refine infinite_range_of_injective hinj' ((hfin.prod hyfin).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, mem_range_self (N + i)⟩
  have hcard := five_le_encard_switch_parallel_lines_of_radius_le (V := V) hV hr hinf'
    (fun i ↦ hy (N + i)) (fun i ↦ hx (N + i))
    (fun i ↦ by simpa only [Nat.add_assoc, Nat.cast_ofNat] using hstep' (N + i))
  refine ⟨V, hV, hcard.trans (encard_le_encard ?_)⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨hnz, s, hs⟩ := hparallel i
  refine ⟨l (N + i), hl (N + i), hnz, ⟨s, hs⟩, ?_⟩
  change parallelLineHeight V (x (N + i)) = parallelLineHeight V (l (N + i)).1
  rw [ht (N + i), hs, ← mul_assoc, ← ofReal_mul, map_add,
    parallelLineHeight_real_mul_self hV, add_zero]

/-- At the order-seven critical radius, any finite line cover of an infinite-range switch
walk contains at least five distinct parallel lines. -/
theorem exists_five_parallel_lines_of_criticalRadius_switch_line_cover {p : ℂ} {a c : ℕ → ℂ}
    {T : Finset (ℂ × ℂ)} (hinf : (range a).Infinite)
    (hcover : ∀ i, ∃ l ∈ T, ∃ t : ℝ, a i = l.1 + (t : ℂ) * l.2)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius 7)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ V : ℂ, V ≠ 0 ∧
      5 ≤ {y : ℝ | ∃ l ∈ T, l.2 ≠ 0 ∧ (∃ s : ℝ, l.2 = (s : ℂ) * V) ∧
        y = parallelLineHeight V l.1}.encard :=
  exists_five_parallel_lines_of_switch_line_cover
    (criticalRadius_le_chordCopy.trans (by norm_num)) hinf hcover hcenter hactive hstep

end TDCSG.Seven

end

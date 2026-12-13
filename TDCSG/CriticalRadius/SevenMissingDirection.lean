/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Five.Levels
public import TDCSG.CriticalRadius.DenseCosetInterior
public import TDCSG.CriticalRadius.FoldedWalk
import Mathlib.Analysis.Complex.ReImTopology
import TDCSG.CriticalRadius.LocalCopy
import TDCSG.CriticalRadius.SevenUpper

/-!
# A missing direction obstructs order-seven walks

For a bounded alternating real walk with three permitted signed increments, crossings of
the lowest increment are confined when its crossing interval is narrower than the gap between
the other two increments. A projection applies the obstruction to an order-seven switch walk
that omits one direction.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius

open Classical in
private noncomputable def signedCount (side : ℕ → Bool) (d : ℕ → ℝ) (t : ℝ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => signedCount side d t i + (if d i = t then if side i then -1 else 1 else 0)

private theorem finite_affine_lattice_in_interval (x R : ℝ) {D : ℝ} (hD : 0 < D) :
    ((range fun j : ℤ ↦ x + D * j) ∩ Icc (-R) R).Finite := by
  obtain ⟨N, hN⟩ := exists_int_gt ((R + |x|) / D)
  refine ((finite_Icc (-N) N).image fun j : ℤ ↦ x + D * j).subset ?_
  rintro y ⟨⟨j, rfl⟩, hy⟩
  refine ⟨j, abs_le.1 ?_, rfl⟩
  have hy' : |x + D * (j : ℝ)| ≤ R := abs_le.2 hy
  have hj : D * |(j : ℝ)| ≤ R + |x| := by
    have h := abs_sub (x + D * (j : ℝ)) x
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hD] at h
    exact h.trans (add_le_add_left hy' _)
  have hj' : |(j : ℝ)| < N := by
    apply lt_of_le_of_lt _ hN
    exact (le_div_iff₀ hD).2 (by simpa only [mul_comm] using hj)
  exact_mod_cast hj'.le

/-- A bounded alternating walk of three projected directions has finite range if the
interval of left endpoints of the smallest step is narrower than the gap between the
other two steps. -/
theorem finite_range_of_alternating_three_steps {p d : ℕ → ℝ} {side : ℕ → Bool}
    {R A B C : ℝ} (hCB : C < B) (hBA : B < A) (hwidth : 2 * R + C < A - B)
    (hside : ∀ i, side (i + 1) = !(side i))
    (hd : ∀ i, d i = A ∨ d i = B ∨ d i = C)
    (hstep : ∀ i, p (i + 1) = p i + (if side i then -d i else d i))
    (hbound : ∀ i, |p i| ≤ R) : (range p).Finite := by
  classical
  let k := signedCount side d C
  let j := signedCount side d A
  let offset (s : Bool) := if s then B else 0
  let q (i : ℕ) := p i - offset (side i)
  let α := C - B
  let D := A - B
  have hD : 0 < D := sub_pos.2 hBA
  have hq (i : ℕ) : q i = q 0 + α * k i + D * j i := by
    induction i with
    | zero => simp [k, j, signedCount]
    | succ i ih =>
      have he : q (i + 1) = q i + (if side i then -(d i - B) else d i - B) := by
        cases hs : side i <;> simp [q, offset, hstep i, hside i, hs] <;> ring
      rw [he, ih]
      change _ = q 0 + α * (signedCount side d C (i + 1) : ℝ) +
        D * (signedCount side d A (i + 1) : ℝ)
      rw [signedCount, signedCount]
      push_cast
      rcases hd i with hdi | hdi | hdi <;> cases hs : side i <;>
        simp [hdi, hCB.ne', hBA.ne, (hCB.trans hBA).ne, (hCB.trans hBA).ne', α, D, k, j] <;>
        ring
  have hp (i : ℕ) : p i = q 0 + α * k i + D * j i + offset (side i) := by
    have h := hq i
    dsimp only [q] at h
    linarith
  let latticeWindow (x D : ℝ) := (range fun m : ℤ ↦ x + D * m) ∩ Icc (-R) R
  by_cases hirr : Irrational (α / D)
  · let η := (D - (2 * R + C)) / 4
    have hη : 0 < η := by dsimp only [η, D]; linarith
    obtain ⟨M, hM⟩ := Five.exists_abs_le_forall_lt_abs_add_mul hD hη hirr
    obtain ⟨lo, hlo, hlow⟩ := hM (q 0 + C / 2) (-(M : ℤ) - 1)
    obtain ⟨hi, hhi, hhigh⟩ := hM (q 0 + C / 2) M
    let L : ℤ := -(M : ℤ) - 1 + lo
    let U : ℤ := (M : ℤ) + hi
    have hL : L < 0 := by
      have := (abs_le.1 hlo).2
      dsimp only [L]
      omega
    have hU : 0 ≤ U := by
      have := (abs_le.1 hhi).1
      dsimp only [U]
      omega
    have hbarrier (K : ℤ)
        (hK : ∀ m : ℤ, D / 2 - η < |α * K + (q 0 + C / 2) + D * m|) :
        ∀ i, k i ≤ K ↔ k 0 ≤ K := by
      have hblocked (i : ℕ) (hk : k i = K) (hs : side i = false) (hnext : |p i + C| ≤ R) :
          False := by
        have hleft : |p i + C / 2| ≤ R + C / 2 := by
          have huv := (abs_le.1 (hbound i)).2
          have hlv := (abs_le.1 hnext).1
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have he : p i + C / 2 = α * K + (q 0 + C / 2) + D * j i := by
          have ht := hp i
          rw [hk, hs] at ht
          simp only [offset, Bool.false_eq_true, ite_false, add_zero] at ht
          linarith
        rw [he] at hleft
        have hlt := hK (j i)
        dsimp only [η] at hlt
        linarith
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        refine Iff.trans ?_ ih
        by_cases hci : d i = C
        · cases hs : side i
          · have hstep' : p (i + 1) = p i + C := by simp [hstep i, hs, hci]
            have hne : k i ≠ K := by
              intro hki
              exact hblocked i hki hs (by rw [← hstep']; exact hbound (i + 1))
            have hk' : k (i + 1) = k i + 1 := by simp [k, signedCount, hci, hs]
            omega
          · have hs' : side (i + 1) = false := by simp [hside i, hs]
            have hstep' : p (i + 1) = p i - C := by simp [hstep i, hs, hci, sub_eq_add_neg]
            have hne : k (i + 1) ≠ K := by
              intro hki
              exact hblocked (i + 1) hki hs' (by rw [hstep', sub_add_cancel]; exact hbound i)
            have hk' : k (i + 1) = k i - 1 := by simp [k, signedCount, hci, hs, sub_eq_add_neg]
            omega
        · have hk' : k (i + 1) = k i := by simp [k, signedCount, hci]
          rw [hk']
    have hkl (i : ℕ) : k i ∈ Ioc L U := by
      have hz : k 0 = 0 := rfl
      refine ⟨lt_of_not_ge fun h ↦ hL.not_ge ?_, ?_⟩
      · simpa only [hz] using (hbarrier L (by simpa only [L, Int.cast_add] using hlow) i).1 h
      · exact (hbarrier U (by simpa only [U, Int.cast_add] using hhigh) i).2 (hz.symm ▸ hU)
    let T (m : ℤ) := latticeWindow (q 0 + α * m) D ∪ latticeWindow (q 0 + α * m + B) D
    have hT (m : ℤ) : (T m).Finite :=
      (finite_affine_lattice_in_interval _ _ hD).union (finite_affine_lattice_in_interval _ _ hD)
    refine ((finite_Ioc L U).biUnion fun m _ ↦ hT m).subset ?_
    rintro _ ⟨i, rfl⟩
    refine mem_iUnion₂.2 ⟨k i, hkl i, ?_⟩
    cases hs : side i with
    | false => exact .inl ⟨⟨j i, by simpa [offset, hs] using (hp i).symm⟩, abs_le.1 (hbound i)⟩
    | true =>
      refine .inr ⟨⟨j i, ?_⟩, abs_le.1 (hbound i)⟩
      rw [hp, hs]
      simp only [offset, ite_true]
      ring
  · obtain ⟨t, ht⟩ := exists_rat_of_not_irrational hirr
    let δ := D / (t.den : ℝ)
    have hden : 0 < (t.den : ℝ) := Nat.cast_pos.2 t.den_pos
    have hδ : 0 < δ := div_pos hD hden
    have hD' : D = δ * t.den := (div_mul_cancel₀ _ hden.ne').symm
    have hα : α = δ * t.num := by
      apply (div_eq_iff hD.ne').1 at ht
      rw [Rat.cast_def] at ht
      rw [ht]
      dsimp only [δ]
      ring
    refine ((finite_affine_lattice_in_interval (q 0) R hδ).union
      (finite_affine_lattice_in_interval (q 0 + B) R hδ)).subset ?_
    rintro _ ⟨i, rfl⟩
    let m := t.num * k i + (t.den : ℤ) * j i
    have he : p i = q 0 + offset (side i) + δ * m := by
      rw [hp, hα, hD']
      dsimp only [m]
      push_cast
      ring
    cases hs : side i with
    | false => exact .inl ⟨⟨m, by simpa [offset, hs] using he.symm⟩, abs_le.1 (hbound i)⟩
    | true => exact .inr ⟨⟨m, by simpa [offset, hs] using he.symm⟩, abs_le.1 (hbound i)⟩

end TDCSG.CriticalRadius

namespace TDCSG.Seven

open Complex CriticalRadius Metric
open scoped ComplexConjugate Real

local notation "ζ" => FoldedWalk.zeta 7
local notation "θ" => (2 * Real.cos (2 * π / 7) : ℝ)

private noncomputable def direction (i : Fin 7) : ℂ := ζ ^ (i : ℕ)

private theorem direction_add (i j : Fin 7) : direction (i + j) = direction i * direction j := by
  simp only [direction, Fin.val_add,
    ← pow_eq_pow_mod _ (FoldedWalk.zeta_pow_order (n := 7) (by decide)), pow_add]

private theorem norm_direction (i : Fin 7) : ‖direction i‖ = 1 := by
  exact LocalCopy.norm_zeta_pow 7 i

private theorem direction_neg (i : Fin 7) : direction (-i) = conj (direction i) := by
  have hi : direction i ≠ 0 := norm_ne_zero_iff.1 ((norm_direction i).symm ▸ one_ne_zero)
  apply mul_left_cancel₀ hi
  rw [← direction_add, add_neg_cancel, mul_conj', norm_direction]
  simp [direction]

private theorem real_projections_of_nonzero_direction {i : Fin 7} (hi : i ≠ 0) :
    (direction i).re = (direction 1).re ∨ (direction i).re = (direction 2).re ∨
      (direction i).re = (direction 3).re := by
  fin_cases i
  · exact (hi rfl).elim
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · right
    right
    change (direction (4 : Fin 7)).re = _
    rw [show (4 : Fin 7) = -3 by decide, direction_neg, conj_re]
  · right
    left
    change (direction (5 : Fin 7)).re = _
    rw [show (5 : Fin 7) = -2 by decide, direction_neg, conj_re]
  · left
    change (direction (6 : Fin 7)).re = _
    rw [show (6 : Fin 7) = -1 by decide, direction_neg, conj_re]

private theorem real_projection_bounds :
    (direction 3).re < (direction 2).re ∧ (direction 2).re < (direction 1).re ∧
      (1.7 : ℝ) + (direction 3).re < (direction 1).re - (direction 2).re := by
  have h₁ : (direction 1).re = θ / 2 := by simpa [direction] using Coeffs.zeta_re
  have h₂ : (direction 2).re = (θ ^ 2 - 2) / 2 := by
    have hn := Complex.sq_norm_sub_sq_re ζ
    rw [show ‖ζ‖ = 1 from Letter.norm_factor 7 .aInv, Coeffs.zeta_re] at hn
    change (ζ ^ 2).re = _
    rw [pow_two, mul_re, Coeffs.zeta_re]
    linear_combination hn
  have h₃ : (direction 3).re = (1 - θ - θ ^ 2) / 2 := by
    have hn := Complex.sq_norm_sub_sq_re ζ
    rw [show ‖ζ‖ = 1 from Letter.norm_factor 7 .aInv] at hn
    have h : (ζ ^ 3).re = 4 * (ζ).re ^ 3 - 3 * (ζ).re := by
      rw [show ζ ^ 3 = (ζ * ζ) * ζ by ring, mul_re, mul_re, mul_im]
      linear_combination 3 * (ζ).re * hn
    change (ζ ^ 3).re = _
    rw [h, Coeffs.zeta_re]
    linear_combination (1 / 2 : ℝ) * theta_polynomial
  have hlo : (1.24 : ℝ) < θ :=
    (by norm_num : (1.24 : ℝ) < 1.246979603717467).trans Coeffs.theta_bounds.1
  have hhi : θ < (1.25 : ℝ) :=
    Coeffs.theta_bounds.2.trans (by norm_num)
  have hslo := pow_le_pow_left₀ (by norm_num : 0 ≤ (1.24 : ℝ)) hlo.le 2
  have hθ : 0 ≤ θ := (by norm_num : 0 ≤ (1.24 : ℝ)).trans hlo.le
  have hshi := pow_le_pow_left₀ hθ hhi.le 2
  rw [h₁, h₂, h₃]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem re_two_mul (z : ℂ) : ((2 : ℂ) * z).re = 2 * z.re := by
  simp [mul_re]

/-- An order-seven alternating switch walk at radius at most 1.7 whose pulled-back centre
closure has interior uses every direction. -/
theorem range_eq_univ_of_interior_closure_switch_directions {r : ℝ} (hr : r ≤ 1.7)
    {p : ℂ} {a c : ℕ → ℂ} {k : ℕ → Fin 7}
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hswitch : ∀ i, c (i + 1) ≠ c i) (hactive : ∀ i, dist p (a i) ≤ r)
    (hdir : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (hinterior : (interior (closure (range a))).Nonempty) : range k = univ := by
  classical
  apply eq_univ_of_forall
  intro m
  by_contra hm
  let U := direction (-m)
  let F (z : ℂ) := (U * z).re
  let x (i : ℕ) := (F (a i) - F p) / 2
  let d (i : ℕ) := (U * direction (k i)).re
  let side (i : ℕ) := decide (c i = rightCenter)
  have hcenters (i : ℕ) :
      (c i = leftCenter ∧ c (i + 1) = rightCenter) ∨
        (c i = rightCenter ∧ c (i + 1) = leftCenter) := by
    have hc := hcenter i
    have hc' := hcenter (i + 1)
    simp only [mem_insert_iff, mem_singleton_iff] at hc hc'
    rcases hc with hl | hr <;> rcases hc' with hl' | hr'
    · exact (hswitch i (hl'.trans hl.symm)).elim
    · exact .inl ⟨hl, hr'⟩
    · exact .inr ⟨hr, hl'⟩
    · exact (hswitch i (hr'.trans hr.symm)).elim
  have hside (i : ℕ) : side (i + 1) = !(side i) := by
    rcases hcenters i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      norm_num [side, h₁, h₂, leftCenter, rightCenter]
  have hd (i : ℕ) : d i = (direction 1).re ∨ d i = (direction 2).re ∨ d i = (direction 3).re := by
    have hne : -m + k i ≠ 0 := by
      intro he
      have heq := eq_of_neg_add_eq_zero he
      exact hm ⟨i, heq.symm⟩
    have he : d i = (direction (-m + k i)).re := by rw [direction_add]
    rw [he]
    exact real_projections_of_nonzero_direction hne
  have hstep (i : ℕ) : x (i + 1) = x i + (if side i then -d i else d i) := by
    have hdiff : F (a (i + 1)) - F (a i) = ((c (i + 1) - c i) * (U * direction (k i))).re := by
      change (U * a (i + 1)).re - (U * a i).re = _
      rw [← sub_re, ← mul_sub, hdir i, mul_left_comm]
      rfl
    rcases hcenters i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have he : c (i + 1) - c i = 2 := by norm_num [h₁, h₂, leftCenter, rightCenter]
      have hs : side i = false := by norm_num [side, h₁, leftCenter, rightCenter]
      rw [he, re_two_mul] at hdiff
      change F (a (i + 1)) - F (a i) = 2 * d i at hdiff
      simp only [x, hs, Bool.false_eq_true, ite_false]
      linarith
    · have he : c (i + 1) - c i = -2 := by norm_num [h₁, h₂, leftCenter, rightCenter]
      have hs : side i = true := by simp [side, h₁]
      rw [he, neg_mul, neg_re, re_two_mul] at hdiff
      change F (a (i + 1)) - F (a i) = -(2 * d i) at hdiff
      simp only [x, hs, ite_true]
      linarith
  have hUnorm : ‖U‖ = 1 := norm_direction _
  have hbound (i : ℕ) : |x i| ≤ r / 2 := by
    have hi : |(U * (a i - p)).re| ≤ r := (abs_re_le_norm _).trans (by
      rw [norm_mul, hUnorm, one_mul, ← dist_eq_norm, dist_comm]
      exact hactive i)
    change |((U * a i).re - (U * p).re) / 2| ≤ r / 2
    rw [← sub_re, ← mul_sub, abs_div, abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
    exact div_le_div_of_nonneg_right hi zero_le_two
  obtain ⟨hCB, hBA, hwidth⟩ := real_projection_bounds
  have hfinite := finite_range_of_alternating_three_steps hCB hBA
    (show 2 * (r / 2) + (direction 3).re < (direction 1).re - (direction 2).re by linarith)
    hside hd hstep hbound
  let T := range fun i ↦ F (a i)
  have hT : T.Finite := (hfinite.image (fun y : ℝ ↦ 2 * y + F p)).subset (by
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, mem_range_self i, by dsimp only [x]; ring⟩)
  have hcont : Continuous F := continuous_re.comp (continuous_const.mul continuous_id)
  have hU : U ≠ 0 := norm_ne_zero_iff.1 (hUnorm.symm ▸ one_ne_zero)
  have hopen : IsOpenMap F := isOpenMap_re.comp (Homeomorph.mulLeft₀ U hU).isOpenMap
  have hsub : closure (range a) ⊆ F ⁻¹' T := closure_minimal
    (by rintro _ ⟨i, rfl⟩; exact mem_range_self i) (hT.isClosed.preimage hcont)
  have hT' : interior T = ∅ := by
    refine not_nonempty_iff_eq_empty.1 ?_
    rintro ⟨y, hy⟩
    exact infinite_of_mem_nhds y (isOpen_interior.mem_nhds hy) (hT.subset interior_subset)
  apply hinterior.ne_empty
  refine eq_empty_of_subset_empty ((interior_mono hsub).trans ?_)
  rw [← hopen.preimage_interior_eq_interior_preimage hcont, hT', preimage_empty]

/-- An order-seven alternating switch walk in finitely many dense cosets with proper
height uses every direction if its spatial range is infinite at radius at most 1.7. -/
theorem range_eq_univ_of_dense_coset_switch_walk {r : ℝ} (hr : r ≤ 1.7)
    {p : ℂ} {a c : ℕ → ℂ} {k : ℕ → Fin 7} {S : Finset ℂ} {H : AddSubgroup ℂ}
    (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcoset : ∀ i, ∃ b ∈ S, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hswitch : ∀ i, c (i + 1) ≠ c i) (hactive : ∀ i, dist p (a i) ≤ r)
    (hdir : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ)) :
    range k = univ := by
  apply range_eq_univ_of_interior_closure_switch_directions hr hcenter hswitch hactive hdir
  have hstep (i : ℕ) : ∃ m : ℕ,
      exp (-(2 * Real.pi * I / 7)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i := by
    refine ⟨(k i : ℕ), ?_⟩
    change Letter.factor 7 .a ^ (k i : ℕ) * (a (i + 1) - a i) = c (i + 1) - c i
    rw [hdir, mul_left_comm, FoldedWalk.factor_pow_mul_zeta_pow, mul_one]
  exact (interior_closures_nonempty_of_dense_coset_walk h hdense hproper hinf hcoset
    hcenter hactive hstep).1

end TDCSG.Seven

end

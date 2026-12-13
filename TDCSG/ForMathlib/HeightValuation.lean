/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.ForMathlib.WidthValuation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Valuation bounds for a common height

A weighted relation among widths on translated slices bounds the height by the radius
in every valuation trivial on the base field, provided no signed sum of the offsets gives
the prescribed constant after multiplication by a square root of minus one.

Consequently the normalized factors of every translated circle equation are units
at all places where the inverse radius is bounded.
-/

public section

namespace TDCSG

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  {r y t : L} {w : ι → L} {a q : ι → K} {j C : K} {V : ValuationSubring L}

-- When the scaled product lies in the maximal ideal but the scaled difference
-- does not, at least one unscaled factor lies in the maximal ideal.
private theorem sub_or_add_mem_nonunits {x u : L}
    (h : (x ^ 2 - u ^ 2) * t ∈ V.nonunits) (hu : 2 * u * t ∉ V.nonunits) :
    x - u ∈ V.nonunits ∨ x + u ∈ V.nonunits := by
  by_contra h'
  rw [not_or, V.mem_nonunits_iff_or, V.mem_nonunits_iff_or, not_or, not_or,
    not_not, not_not] at h'
  rw [sq_sub_sq, mul_assoc] at h
  have hm := mul_mem_nonunits h'.2.2 h
  rw [inv_mul_cancel_left₀ h'.2.1] at hm
  rw [mul_left_comm] at h
  have hp := mul_mem_nonunits h'.1.2 h
  rw [inv_mul_cancel_left₀ h'.1.1] at hp
  apply hu
  convert sub_mem hp hm using 1
  ring

private theorem normalized_sq_sub_mem {x u z v : L}
    (hx : x ^ 2 + u ^ 2 = r ^ 2) (hz : z ^ 2 + 1 = (r / v) ^ 2)
    (hv : v - u ∈ V) (hu : u ≠ 0) (hui : u⁻¹ ∈ V) (hr : r / v ∈ V.nonunits)
    (hv₀ : v ≠ 0) : (x ^ 2 - (z * u) ^ 2) * u⁻¹ ∈ V.nonunits := by
  have hdiff : (v ^ 2 - u ^ 2) * u⁻¹ ∈ V := by
    rw [sq_sub_sq, mul_comm (v + u), mul_assoc]
    refine mul_mem hv ?_
    convert add_mem (mul_mem hv hui) (add_mem V.one_mem V.one_mem) using 1
    linear_combination 2 * mul_inv_cancel₀ hu
  have heq : x ^ 2 - (z * u) ^ 2 = (r / v) ^ 2 * (v ^ 2 - u ^ 2) := by
    rw [mul_sub, ← mul_pow, div_mul_cancel₀ _ hv₀, ← hz]
    linear_combination hx
  rw [heq, mul_assoc, mul_comm, sq (r / v)]
  exact mul_mem_nonunits hdiff (mul_mem hr hr)

private theorem exists_circle_residue [CharZero K] (hV : ∀ b : K, algebraMap K L b ∈ V)
    (hj : j ^ 2 = -1) {z : L} (hz : z ^ 2 + 1 ∈ V.nonunits) :
    ∃ e : K, (e = j ∨ e = -j) ∧ z - algebraMap K L e ∈ V.nonunits ∧
      algebraMap K L e ≠ 0 ∧ 2 * z ∉ V.nonunits ∧ z⁻¹ ∈ V := by
  have hj₀ : j ≠ 0 := by
    rintro rfl
    simp at hj
  have htwo : 2 * algebraMap K L j * 1 ∉ V.nonunits := by
    rw [mul_one, ← map_ofNat (algebraMap K L) 2, ← map_mul]
    exact algebraMap_notMem_nonunits hV (mul_ne_zero two_ne_zero hj₀)
  have hz' : (z ^ 2 - algebraMap K L j ^ 2) * 1 ∈ V.nonunits := by
    rwa [mul_one, ← map_pow, hj, map_neg, map_one, sub_neg_eq_add]
  obtain ⟨e, he, hez⟩ : ∃ e : K, (e = j ∨ e = -j) ∧ z - algebraMap K L e ∈ V.nonunits := by
    rcases sub_or_add_mem_nonunits hz' htwo with h | h
    · exact ⟨j, Or.inl rfl, h⟩
    · exact ⟨-j, Or.inr rfl, by rwa [map_neg, sub_neg_eq_add]⟩
  have he₀ : e ≠ 0 := by rcases he with rfl | rfl <;> simpa using hj₀
  have hz₀ : 2 * z ∉ V.nonunits := by
    intro hm
    apply algebraMap_notMem_nonunits hV (mul_ne_zero two_ne_zero he₀)
    rw [map_mul, map_ofNat]
    convert sub_mem hm (add_mem hez hez) using 1
    ring
  refine ⟨e, he, hez, (map_ne_zero _).mpr he₀, hz₀, ?_⟩
  by_contra hm
  have hzV := V.mem_nonunits_iff_or.mpr (Or.inr hm)
  exact hz₀ (by rw [two_mul]; exact add_mem hzV hzV)

/-- A fixed linear relation whose constant avoids all signed offset sums bounds the
height by the radius in every valuation containing the base field. -/
theorem mul_height_mem_of_circle_relation [Fintype ι] [CharZero K]
    (hV : ∀ b : K, algebraMap K L b ∈ V)
    (hj : j ^ 2 = -1) (hw : ∀ i, w i ^ 2 + (y + algebraMap K L (a i)) ^ 2 = r ^ 2)
    (hsum : ∑ i, algebraMap K L (q i) * w i = algebraMap K L C)
    (hsep : ∀ e : ι → K, (∀ i, e i = j ∨ e i = -j) → ∑ i, q i * e i * a i ≠ C)
    (ht : t ∈ V) (htr : t * r ∈ V) : t * y ∈ V := by
  by_contra hty
  obtain ⟨k⟩ : Nonempty ι := by
    by_contra hn
    let : IsEmpty ι := ⟨fun i ↦ hn ⟨i⟩⟩
    apply hsep (fun _ ↦ j) (fun _ ↦ Or.inl rfl)
    rw [Fintype.sum_empty] at hsum ⊢
    exact (algebraMap K L).injective (by rwa [map_zero])
  -- Every translated height is unbounded, even after scaling by t.
  let Y (i : ι) := y + algebraMap K L (a i)
  have hY (i : ι) : Y i ≠ 0 ∧ (Y i)⁻¹ ∈ V ∧ r / Y i ∈ V.nonunits := by
    have htY : t * Y i ∉ V := by
      intro h
      have hm := sub_mem h (mul_mem ht (hV (a i)))
      dsimp only [Y] at hm
      rw [mul_add, add_sub_cancel_right] at hm
      exact hty hm
    have ht₀ : t ≠ 0 := fun h ↦ htY (by rw [h, zero_mul]; exact V.zero_mem)
    have hm := V.inv_mem_nonunits_iff.mpr (Or.inr htY)
    rw [mul_inv] at hm
    have h₁ := mul_mem_nonunits ht hm
    rw [mul_inv_cancel_left₀ ht₀] at h₁
    have h₂ := mul_mem_nonunits htr hm
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ht₀, one_mul, ← div_eq_mul_inv] at h₂
    exact ⟨fun h ↦ htY (by rw [h, mul_zero]; exact V.zero_mem),
      ValuationSubring.nonunits_subset h₁, h₂⟩
  -- Use one width to normalize all the others. The resulting slope reduces to ±j.
  let z := w k / Y k
  have hz : z ^ 2 + 1 = (r / Y k) ^ 2 := by
    dsimp only [z]
    rw [div_pow, div_pow, ← div_self (pow_ne_zero 2 (hY k).1), ← add_div, hw k]
  have hzm : z ^ 2 + 1 ∈ V.nonunits := by
    rw [hz, sq]
    exact mul_mem (hY k).2.2 (hY k).2.2
  obtain ⟨e, he, hez, he₀, hz₂, hzi⟩ := exists_circle_residue hV hj hzm
  let b := algebraMap K L e
  -- Absorb this slope into the common height and replace it by its residue on the offsets.
  let y' := b⁻¹ * (z * y)
  have happrox (i : ι) : ∃ f : K, (f = j ∨ f = -j) ∧
      w i - algebraMap K L f * (y' + algebraMap K L (a i)) ∈ V.nonunits := by
    have hdiff : Y k - Y i ∈ V := by
      dsimp only [Y]
      rw [add_sub_add_left_eq_sub]
      exact sub_mem (hV _) (hV _)
    have hm := normalized_sq_sub_mem (hw i) hz hdiff (hY i).1 (hY i).2.1
      (hY k).2.2 (hY k).1
    have hsep' : 2 * (z * Y i) * (Y i)⁻¹ ∉ V.nonunits := by
      rwa [← mul_assoc, mul_inv_cancel_right₀ (hY i).1]
    have hby : b * y' = z * y := mul_inv_cancel_left₀ he₀ _
    have hcorr := mul_mem_nonunits (hV (a i)) hez
    rcases sub_or_add_mem_nonunits hm hsep' with h | h
    · refine ⟨e, he, ?_⟩
      convert add_mem h hcorr using 1
      rw [mul_add, hby]
      ring
    · refine ⟨-e, ?_, ?_⟩
      · rcases he with rfl | rfl <;> simp
      convert sub_mem h hcorr using 1
      rw [map_neg, neg_mul, mul_add, hby]
      ring
  choose f hf hcongr using happrox
  have hy' := (circle_place_sum hV hcongr hsum (hsep f hf)).2.1
  have hz₀ : z ≠ 0 := fun h ↦ hz₂ (by rw [h, mul_zero]; exact V.nonunits.zero_mem)
  have hy := mul_mem hzi (mul_mem (hV e) hy')
  dsimp only [y', b] at hy
  rw [mul_inv_cancel_left₀ he₀, inv_mul_cancel_left₀ hz₀] at hy
  exact hty (mul_mem ht hy)

/-- Where the inverse radius belongs to the valuation subring, each circle factor divided
by the radius is a unit. The tested width may be absent from the weighted relation. -/
theorem width_ratio_units_of_circle_relation [Fintype ι] [CharZero K] {u : L} {b : K}
    (hV : ∀ b : K, algebraMap K L b ∈ V)
    (hj : j ^ 2 = -1) (hw : ∀ i, w i ^ 2 + (y + algebraMap K L (a i)) ^ 2 = r ^ 2)
    (hsum : ∑ i, algebraMap K L (q i) * w i = algebraMap K L C)
    (hsep : ∀ e : ι → K, (∀ i, e i = j ∨ e i = -j) → ∑ i, q i * e i * a i ≠ C)
    (hC : C ≠ 0) (hr : r ≠ 0) (hinv : r⁻¹ ∈ V)
    (hu : u ^ 2 + (y + algebraMap K L b) ^ 2 = r ^ 2) :
    let z := (u + algebraMap K L j * (y + algebraMap K L b)) / r
    z ∈ V ∧ z⁻¹ ∈ V := by
  have hy := mul_height_mem_of_circle_relation hV hj hw hsum hsep hinv
    (by rw [inv_mul_cancel₀ hr]; exact V.one_mem)
  have hw' := mul_width_mem_of_circle_relation hV hw hsum hC hu hinv hy
  have hm := mul_mem (hV j) (add_mem hy (mul_mem hinv (hV b)))
  rw [← mul_add, mul_left_comm] at hm
  let A := algebraMap K L j * (y + algebraMap K L b)
  have hsq : algebraMap K L j ^ 2 = -1 := by rw [← map_pow, hj, map_neg, map_one]
  have heq : (u + A) / r * ((u - A) / r) = 1 := by
    rw [div_mul_div_comm, ← sq_sub_sq]
    dsimp only [A]
    rw [mul_pow, hsq, neg_one_mul, sub_neg_eq_add, hu, ← sq, div_self (pow_ne_zero 2 hr)]
  change (u + A) / r ∈ V ∧ ((u + A) / r)⁻¹ ∈ V
  rw [inv_eq_of_mul_eq_one_right heq, div_eq_mul_inv, div_eq_mul_inv,
    mul_comm _ r⁻¹, mul_comm _ r⁻¹, mul_add, mul_sub]
  exact ⟨add_mem hw' hm, sub_mem hw' hm⟩

end TDCSG

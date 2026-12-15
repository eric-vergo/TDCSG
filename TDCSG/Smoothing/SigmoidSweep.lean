/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SigmoidSweepAnalytic
public import TDCSG.Smoothing.SigmoidPolesPair

/-!
# Coordinate rotations from a logistic sweep

An irrational angle supplies an angular sweep even when the initial left
radii differ. The local identities of the right sigmoid give an independent
right rotation, including when the vertical point has a centered antipode.
-/

public section

open Complex Filter Set
open scoped ComplexConjugate Real Topology

namespace TDCSG.Smoothing.SigmoidSweep

variable {ι : Type*} {K : Set (ι → ℂ)} {z : ι → ℂ} {f : ℝ → ℝ}
    {s R h : ℝ} {n : ℕ}

local notation "G" => logisticTurns (· ^ 2) s n R h

@[simp] theorem sweep_zero (z : ι → ℂ) (v : ι → ℝ) : sweep z v 0 = z := by
  ext j
  simp [sweep]

@[simp] theorem norm_sweep (z : ι → ℂ) (v : ι → ℝ) (t : ℝ) (j : ι) :
    ‖sweep z v t j‖ = ‖z j‖ := by
  rw [sweep, norm_mul, norm_exp_ofReal_mul_I, one_mul]

private theorem sweep_add (z : ι → ℂ) (v : ι → ℝ) (t u : ℝ) :
    sweep z v (t + u) = sweep (sweep z v t) v u := by
  funext j
  simp only [sweep, mul_add, ofReal_add, add_mul, exp_add]
  ring

private theorem sweep_injective {v : ι → ℝ} (hd : Function.Injective z)
    (hv : ∀ i j, ‖z i‖ = ‖z j‖ → v i = v j) (t : ℝ) :
    Function.Injective (sweep z v t) := by
  intro i j hij
  have he := hv i j (by simpa using congrArg norm hij)
  exact hd (mul_left_cancel₀ (exp_ne_zero _) (by simpa only [sweep, he] using hij))

/-- An irrational left turn gives an entire left angular sweep through the
configuration. Coordinates at the same radius have the same speed. -/
theorem exists_sweep_of_irrational [Finite ι] (hK : IsClosed K)
    (hL : MapsTo (fun y j ↦ twist 0 f (y j)) K K) (hz : z ∈ K)
    {i : ι} (hi : Irrational (f ‖z i‖)) :
    ∃ v : ι → ℝ, v i = 1 ∧ (∀ j l, ‖z j‖ = ‖z l‖ → v j = v l) ∧
      ∀ t, sweep z v t ∈ K := by
  classical
  let := Fintype.ofFinite ι
  let a j := f ‖z j‖
  have hspan : a i ∉ Submodule.span ℚ (insert 1 (a '' (∅ : Set ι))) := by
    simp only [image_empty, insert_empty_eq]
    intro he
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp he
    exact hi ⟨q, by simpa [a, Rat.smul_def] using hq⟩
  obtain ⟨v, hvi, _, hv⟩ := exists_direction_of_notMem_turn_span a ∅ i hspan
  refine ⟨v, hvi, ?_, fun t ↦ ?_⟩
  · intro j l he
    let k (m : ι) : ℤ := (if m = j then 1 else 0) - (if m = l then 1 else 0)
    have hsum := hv k ⟨0, by simp [k, a, he, sub_mul, Finset.sum_sub_distrib, ite_mul]⟩
    simpa [k, sub_mul, Finset.sum_sub_distrib, ite_mul, sub_eq_zero] using hsum
  have hsub : closure (range (fun (m : ℕ) j ↦ (twist 0 f)^[m] (z j))) ⊆ K := by
    refine closure_minimal (range_subset_iff.mpr fun m ↦ ?_) hK
    induction m with
    | zero => exact hz
    | succ m ih => simpa only [Function.iterate_succ_apply'] using hL ih
  apply hsub
  rw [closure_range_iterate_twist]
  let u := t / (2 * π)
  refine ⟨fun j ↦ ((u * v j : ℝ) : AddCircle (1 : ℝ)), ?_, ?_⟩
  · intro k hk
    exact (UnitAddTorus.mem_closure_range_nsmul_iff _ _).mp
      (smul_coe_real_mem_closure_range_nsmul a v hv u) k
      ((mFourier_coe_real_eq_one_iff _ _).mpr (by simpa only [sub_zero] using hk))
  · funext j
    have hp : 2 * π * (u * v j) = v j * t := by dsimp only [u]; field_simp
    simp only [sweep, rotation, sub_zero, zero_add, AddCircle.toCircle_apply_mk, div_one,
      Circle.coe_exp, hp]

variable [Finite ι] [DecidableEq ι]

omit [DecidableEq ι] [Finite ι] in
private theorem displace_of_sweep [Fintype ι] (hK : IsClosed K)
    (hT : MapsTo (fun y j ↦ twist 1 G (y j)) K K) (hn : n ≠ 0)
    {v : ι → ℝ} (hS : ∀ t, sweep z v t ∈ K) (w : ι → ℝ)
    (hrel : ∀ x (k : ι → ℤ) (b : ℝ),
      let S := (Finset.univ : Finset ι).filter fun j ↦ z j ≠ 0 ∧ v j ≠ 0
      (∀ᶠ t in 𝓝 x, ∑ j ∈ S, (k j : ℝ) * G ‖sweep z v t j - 1‖ = b) →
      ∑ j, (k j : ℝ) * w j = 0) (t : ℝ) :
    (fun j ↦ 1 + phase (t * w j) * (z j - 1)) ∈ K := by
  classical
  let S := (Finset.univ : Finset ι).filter fun j ↦ z j ≠ 0 ∧ v j ≠ 0
  have hfix (j) (hj : j ∉ S) (t : ℝ) : sweep z v t j = z j := by
    have h' : z j = 0 ∨ v j = 0 := by
      by_contra hn
      push Not at hn
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    rcases h' with h' | h' <;> simp [sweep, h']
  have he := SigmoidPoles.displace_of_local hK hT
    (continuous_logisticTurns (continuous_id.pow 2) hn _ _ _)
    (z := sweep z v) (by apply continuous_pi; intro j; unfold sweep; fun_prop) hS w ?_ 0 t
  · simpa using he
  · intro x k m hm
    apply hrel x k (m - ∑ j ∈ Sᶜ, (k j : ℝ) * G ‖z j - 1‖)
    filter_upwards [hm] with y hy
    rw [eq_sub_iff_add_eq, ← hy, ← Finset.sum_add_sum_compl S]
    exact congrArg₂ (· + ·) (by rfl) (Finset.sum_congr rfl fun j hj ↦ by
      rw [hfix j (Finset.mem_compl.mp hj)])

private theorem right_single (hK : IsClosed K)
    (hT : MapsTo (fun y j ↦ twist 1 G (y j)) K K) (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    {v : ι → ℝ} (hS : ∀ t, sweep z v t ∈ K) (hd : Function.Injective z)
    (hv : ∀ i j, ‖z i‖ = ‖z j‖ → v i = v j)
    {i : ι} (hi : z i ≠ 0) (hvi : v i ≠ 0) (ho : ∀ j, ¬centeredOpposite R z i j)
    (u : Circle) : Function.update z i (rotation 1 u (z i)) ∈ K := by
  let := Fintype.ofFinite ι
  let w (j : ι) : ℝ := if j = i then 1 else 0
  obtain ⟨t, ht⟩ := exists_phase_eq u
  have he := displace_of_sweep hK hT hn hS w (fun x k b hm ↦ ?_) t
  · convert he using 1
    funext j
    by_cases hj : j = i <;> simp [hj, w, ht, rotation]
  · let S := (Finset.univ : Finset ι).filter fun j ↦ z j ≠ 0 ∧ v j ≠ 0
    have hiS : i ∈ S := by simp [S, hi, hvi]
    simp only [w, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact coeff_eq_zero hs hn hh hd.injOn (fun l hl ↦ (Finset.mem_filter.mp hl).2)
      (fun i _ j _ ↦ hv i j) hm hiS (fun j _ ↦ ho j)

private theorem right_pair (hK : IsClosed K)
    (hT : MapsTo (fun y j ↦ twist 1 G (y j)) K K) (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    {v : ι → ℝ} (hS : ∀ t, sweep z v t ∈ K) (hd : Function.Injective z)
    (hv : ∀ i j, ‖z i‖ = ‖z j‖ → v i = v j)
    {i j : ι} (hi : z i ≠ 0) (hvi : v i ≠ 0) (ho : centeredOpposite R z i j)
    (u : Circle) : Function.update (Function.update z i (rotation 1 u (z i))) j
      (rotation 1 u⁻¹ (z j)) ∈ K := by
  let := Fintype.ofFinite ι
  have hij : i ≠ j := fun he ↦ hi (self_eq_neg.mp (by simpa only [← he] using ho.1))
  let w (l : ι) : ℝ := (if l = i then 1 else 0) - (if l = j then 1 else 0)
  obtain ⟨t, ht⟩ := exists_phase_eq u
  have hneg : phase (-t) = (↑u⁻¹ : ℂ) := by
    have he := phase_add (-t) t
    rw [neg_add_cancel, phase_zero, ht] at he
    apply mul_right_cancel₀ (Circle.coe_ne_zero u)
    rw [← he]
    simp
  have he := displace_of_sweep hK hT hn hS w (fun x k b hm ↦ ?_) t
  · convert he using 1
    funext l
    by_cases hli : l = i
    · simp [hli, w, hij, rotation, ht]
    by_cases hlj : l = j
    · simp [hlj, w, hij.symm, rotation, hneg]
    simp [hli, hlj, w]
  · let S := (Finset.univ : Finset ι).filter fun j ↦ z j ≠ 0 ∧ v j ≠ 0
    have hiS : i ∈ S := by simp [S, hi, hvi]
    have hjS : j ∈ S := by simp [S, ho.1, hi, ← hv i j (by rw [ho.1, norm_neg]), hvi]
    simp only [w, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_eq_zero]
    exact antipodal_coeff hs hn hh hd.injOn (fun l hl ↦ (Finset.mem_filter.mp hl).2)
      (fun i _ j _ ↦ hv i j) hm hiS hjS ho

/-- A vertical active point can rotate about one while every other coordinate
stays fixed. All radii and speeds of the other points are allowed. -/
theorem right_circle_of_sweep (hK : IsClosed K)
    (hL : MapsTo (fun y j ↦ twist 0 f (y j)) K K)
    (hT : MapsTo (fun y j ↦ twist 1 G (y j)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    {v : ι → ℝ} (hS : ∀ t, sweep z v t ∈ K) (hd : Function.Injective z)
    (hv : ∀ i j, ‖z i‖ = ‖z j‖ → v i = v j) {i : ι} (hi : 0 < ‖z i‖)
    (hvi : v i ≠ 0) (hvert : z i = (‖z i‖ : ℂ) * I) (u : Circle) :
    Function.update z i (rotation 1 u (z i)) ∈ K := by
  by_cases hpair : ∃ j, centeredOpposite R z i j
  · obtain ⟨j, hj⟩ := hpair
    have hi₀ := norm_pos_iff.mp hi
    have hij : i ≠ j := fun he ↦ hi₀ (self_eq_neg.mp (by simpa only [← he] using hj.1))
    have hp : 1 < ‖z i - 1‖ := by
      have hRe : (z i).re = 0 := by rw [hvert, mul_I_re, ofReal_im, neg_zero]
      have he : ‖z i - 1‖ ^ 2 = ‖z i‖ ^ 2 + 1 := by
        rw [← normSq_eq_norm_sq, normSq_sub, normSq_one, normSq_eq_norm_sq, map_one, mul_one, hRe]
        ring
      nlinarith [norm_nonneg (z i - 1)]
    have hc : z j = conj (z i) := by rw [hj.1, hvert]; simp
    exact SigmoidPoles.free_pair hs hn hh hK hL hT hcf hif hij (hd.ne hij.symm) hc hp hj.2
      (right_pair hK hT hs hn hh hS hd hv hi₀ hvi hj) u
  · exact right_single hK hT hs hn hh hS hd hv (norm_pos_iff.mp hi) hvi
      (not_exists.mp hpair) u

/-- An irrational left turn at a positive radius gives, at a point of the
same sweep, a whole right circle in the fibre of the other coordinates. -/
theorem exists_right_circle_of_irrational (hK : IsClosed K)
    (hL : MapsTo (fun y j ↦ twist 0 f (y j)) K K)
    (hT : MapsTo (fun y j ↦ twist 1 G (y j)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hz : z ∈ K) (hd : Function.Injective z) {i : ι} (hi : 0 < ‖z i‖)
    (hirr : Irrational (f ‖z i‖)) :
    ∃ y ∈ K, Function.Injective y ∧ 1 < ‖y i - 1‖ ∧
      ∀ u : Circle, Function.update y i (rotation 1 u (y i)) ∈ K := by
  obtain ⟨v, hvi, hv, hS⟩ := exists_sweep_of_irrational hK hL hz hirr
  obtain ⟨u, hu⟩ := exists_rotation_eq_of_norm_sub_eq (c := 0) (z := z i) (w := ‖z i‖ * I)
    (by simp)
  obtain ⟨t, ht⟩ := Circle.exp_surjective u
  let y := sweep z v t
  have hy : y i = (‖z i‖ : ℂ) * I := by
    simpa only [y, sweep, hvi, one_mul, ← Circle.coe_exp, ht, rotation, zero_add, sub_zero]
      using hu
  refine ⟨y, hS t, sweep_injective hd hv t, ?_, ?_⟩
  · have hnormY : ‖y i‖ = ‖z i‖ := norm_sweep z v t i
    have he : ‖y i - 1‖ ^ 2 = ‖z i‖ ^ 2 + 1 := by
      rw [← normSq_eq_norm_sq, normSq_sub, normSq_one, normSq_eq_norm_sq, hnormY,
        map_one, mul_one, hy, mul_I_re, ofReal_im]
      ring
    nlinarith [norm_nonneg (y i - 1)]
  · apply right_circle_of_sweep hK hL hT hcf hif hs hn hh
    · intro q
      exact sweep_add z v t q ▸ hS (t + q)
    · exact sweep_injective hd hv t
    · intro j l he
      exact hv j l (by simpa only [y, norm_sweep] using he)
    · simpa only [y, norm_sweep] using hi
    · rw [hvi]; exact one_ne_zero
    · simpa only [y, norm_sweep] using hy

end TDCSG.Smoothing.SigmoidSweep

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent checks of finite occupation readout -/

open MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Physics
open TDCSG.Physics.DiffuseWindow TDCSG.Physics.ObservationMenu
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel
open scoped InnerProductSpace

namespace TDCSG.WindowReadoutReview

variable {ι α β κ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype κ]

private theorem sum_first_fibre {L : Type} [AddCommMonoid L] [DecidableEq α]
    (J : α × β → L) (a : α) :
    (∑ p : α × β, if p.1 = a then J p else 0) = ∑ b, J (a, b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp
  · intro c _ hc
    simp [hc]

private theorem sum_second_fibre {L : Type} [AddCommMonoid L] [DecidableEq β]
    (J : α × β → L) (b : β) :
    (∑ p : α × β, if p.2 = b then J p else 0) = ∑ a, J (a, b) := by
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · simp
  · intro c _ hc
    simp [hc]

/-- At a fixed encoder and erasure, two finite occupation measurements have a joint
occupation measurement. Its marginals agree as operators on the entire input space. -/
theorem joint_measurement {r : ι → ℝ} {E : Set ℂ} {V : K κ →ₗᵢ[ℂ] Space ι}
    {M : α → K κ →L[ℂ] K κ} {N : β → K κ →L[ℂ] K κ}
    (hM : Measures r E V M) (hN : Measures r E V N) :
    ∃ J : α × β → K κ →L[ℂ] K κ, Measures r E V J ∧ IsPOVM J ∧
      (∀ a, ∑ b, J (a, b) = M a) ∧ (∀ b, ∑ a, J (a, b) = N b) := by
  classical
  obtain ⟨m, zM, hzM, dM, hM⟩ := hM
  obtain ⟨n, zN, hzN, dN, hN⟩ := hN
  let z := Fin.append zM zN
  let d (b : Fin (m + n) → Bool) : α × β :=
    (dM (fun j ↦ b (j.castAdd n)), dN (fun j ↦ b (j.natAdd m)))
  let U := V.toContinuousLinearMap
  let J (p : α × β) := U.adjoint.comp ((event r z (d ⁻¹' {p})).comp U)
  have hJ (p : α × β) (v w : K κ) :
      response r z (d ⁻¹' {p}) (V v) (V w) = ⟪v, J p w⟫_ℂ := by
    rw [response_eq_inner]
    simp [J, U, ContinuousLinearMap.adjoint_inner_right]
  have hmeasure : Measures r E V J := by
    refine ⟨m + n, z, ?_, d, hJ⟩
    intro i
    induction i using Fin.addCases with
    | left j => simpa [z] using hzM j
    | right j => simpa [z] using hzN j
  have hleft (s : ℝ) (x : ℂ) : (Prod.fst ∘ d) (bits z s x) = dM (bits zM s x) := by
    change dM (fun j ↦ bits z s x (j.castAdd n)) = _
    congr 1
    ext j
    simp [z, bits]
  have hright (s : ℝ) (x : ℂ) : (Prod.snd ∘ d) (bits z s x) = dN (bits zN s x) := by
    change dN (fun j ↦ bits z s x (j.natAdd m)) = _
    congr 1
    ext j
    simp [z, bits]
  have hMarginal {γ : Type} [DecidableEq γ] (g : α × β → γ) (c : γ) (v w : K κ) :
      response r z ((g ∘ d) ⁻¹' {c}) (V v) (V w) =
        ⟪v, (∑ p, if g p = c then J p else 0) w⟫_ℂ := by
    rw [response_fibre, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : g p = c <;> simp [hp, hJ]
  refine ⟨J, hmeasure, hmeasure.isPOVM, ?_, ?_⟩
  · intro a
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
    rw [← sum_first_fibre, ← hMarginal, ← hM a v w]
    simp only [response, indicator, mem_preimage, mem_singleton_iff, hleft]
  · intro b
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
    rw [← sum_second_fibre, ← hMarginal, ← hN b v w]
    simp only [response, indicator, mem_preimage, mem_singleton_iff, hright]

/-- A fixed code with a sector for each pair of outcomes and input coordinate realizes
two measurements with one private input isometry precisely when they have a joint POVM. -/
theorem shared_input_iff_joint_povm {r : (α × β) × κ → ℝ} (C : Code r)
    (M : α → K κ →L[ℂ] K κ) (N : β → K κ →L[ℂ] K κ) :
    (∃ J : α × β → K κ →L[ℂ] K κ, IsPOVM J ∧
      (∀ a, ∑ b, J (a, b) = M a) ∧ (∀ b, ∑ a, J (a, b) = N b)) ↔
    ∃ U : K κ →ₗᵢ[ℂ] K ((α × β) × κ), Private r (C.encoder.comp U) ∧
      ∀ E : Set ℂ, ¬ RelativelyDense E →
        Measures r E (C.encoder.comp U) M ∧ Measures r E (C.encoder.comp U) N := by
  classical
  constructor
  · rintro ⟨J, hJ, hM, hN⟩
    obtain ⟨U, hprivate, hread⟩ := realize C hJ
    refine ⟨U, hprivate, fun E hE ↦ ?_⟩
    have hleft := (hread E hE).postprocess Prod.fst
    have hright := (hread E hE).postprocess Prod.snd
    simpa [sum_first_fibre, sum_second_fibre, hM, hN] using And.intro hleft hright
  · rintro ⟨U, -, hread⟩
    obtain ⟨hM, hN⟩ := hread ∅ (not_relativelyDense_of_bounded Bornology.isBounded_empty)
    obtain ⟨J, -, hJ, hM, hN⟩ := joint_measurement hM hN
    exact ⟨J, hJ, hM, hN⟩

/-- If one site has both outcomes with positive probability, every logical letter
uses a different realized bit string for each of those outcomes. -/
theorem card_bound_of_nontrivial_bit {n : ℕ} {r : ι → ℝ} {C : Code r} {z : Fin n → Label}
    {d : (Fin n → Bool) → ι} (hd : Decodes C z d) (j : Fin n)
    (hp : C.profile (2 * proj (z j)) ∈ Ioo (0 : ℝ) 1) :
    2 * Fintype.card ι ≤ 2 ^ n := by
  classical
  have hsupport (k : ι) (b : Bool) :
      ∃ (i : ι) (x : ℂ), C.amp k i x ≠ 0 ∧ bits z (r i) x j = b := by
    by_contra h
    have hvalue (i : ι) (x : ℂ) (hx : C.amp k i x ≠ 0) :
        value (r i) x (2 * proj (z j)) = if b then 0 else 1 := by
      have hbit : bits z (r i) x j ≠ b := fun he ↦ h ⟨i, x, hx, he⟩
      cases b with
      | false =>
        have hmem : 2 * proj (z j) - x ∈ closedSublevel (r i) := by
          simpa [bits] using hbit
        simp [value, DiffuseWindow.window, hmem]
      | true =>
        have hmem : 2 * proj (z j) - x ∉ closedSublevel (r i) := by
          simpa [bits] using hbit
        simp [value, DiffuseWindow.window, hmem]
    have hprod (i : ι) (x : ℂ) :
        C.amp k i x ^ 2 * value (r i) x (2 * proj (z j)) =
          C.amp k i x ^ 2 * (if b then 0 else 1) := by
      by_cases hx : C.amp k i x = 0
      · simp [hx]
      · rw [hvalue i x hx]
    have hprob := C.reading (2 * proj (z j)) k
    simp_rw [hprod] at hprob
    cases b with
    | false =>
      have he : (1 : ℝ) = C.profile (2 * proj (z j)) := by
        simpa [C.norm_sq k] using hprob
      exact hp.2.ne he.symm
    | true =>
      have he : (0 : ℝ) = C.profile (2 * proj (z j)) := by simpa using hprob
      exact hp.1.ne he
  have hword (p : ι × Bool) : ∃ w : Fin n → Bool, d w = p.1 ∧ w j = p.2 := by
    obtain ⟨i, x, hx, hb⟩ := hsupport p.1 p.2
    exact ⟨bits z (r i) x, hd p.1 i x (subset_tsupport _ hx), hb⟩
  choose f hf using hword
  have hinj : Function.Injective f := by
    intro p q hpq
    exact Prod.ext ((hf p).1.symm.trans ((congrArg d hpq).trans (hf q).1))
      ((hf p).2.symm.trans ((congrFun hpq j).trans (hf q).2))
  simpa [Fintype.card_prod, Fintype.card_fun, mul_comm] using Fintype.card_le_of_injective f hinj

/-- For every admissible pair of radii, the same swapped code leaks at an arbitrarily deep
internal site of small nonzero physical displacement and has a separate exclusion test. -/
theorem deep_small_and_exclusion {r s : ℝ} (hr : criticalRadius 5 < r) (hrs : r < s) :
    ∃ t : ℂ, ∃ C : Code (pair r s), t ≠ 0 ∧ Swapped C t ∧ ∀ H : ℝ,
      (∃ a : Label, weight a = 0 ∧ H < ‖internal a‖ ∧ 0 < ‖2 * proj a‖ ∧
        ‖2 * proj a‖ < s - r ∧
        TwoSites.joint C (2 * proj a) false < C.profile 0 ∧
        TwoSites.joint C (2 * proj a) true = C.profile 0) ∧
      ∃ a : Label, weight a = 0 ∧ H < ‖internal a‖ ∧
        TwoSites.joint C (2 * proj a) false = 0 ∧ 0 < TwoSites.joint C (2 * proj a) true := by
  obtain ⟨t, C, ht, hC⟩ := exists_swapped hr (hr.trans hrs) hrs.ne
  refine ⟨t, C, ht, hC, fun H ↦ ⟨?_, TwoSites.exists_distant_exclusion hC hrs H⟩⟩
  let U : Set ℂ := {z | 0 < ‖z‖} ∩ {z | ‖z‖ < s - r}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hnonempty : U.Nonempty := by
    refine ⟨((s - r) / 2 : ℝ), ?_⟩
    change 0 < ‖(((s - r) / 2 : ℝ) : ℂ)‖ ∧ ‖(((s - r) / 2 : ℝ) : ℂ)‖ < s - r
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos (sub_pos.mpr hrs))]
    exact ⟨half_pos (sub_pos.mpr hrs), half_lt_self (sub_pos.mpr hrs)⟩
  obtain ⟨B, -, hB⟩ := relativelyDense_internal hU hnonempty
  let v : ℂ := ((H + B + 1 : ℝ) : ℂ)
  obtain ⟨_, ⟨a, ha, rfl, hzero, hsmall⟩, hdist⟩ := hB v
  have hv : H + B + 1 ≤ ‖v‖ := by
    rw [show v = _ from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  have hdeep : H < ‖internal a‖ := by linarith [norm_sub_norm_le v (internal a)]
  obtain ⟨hfalse, htrue⟩ := TwoSites.joint_small hC hrs (norm_pos_iff.mp hzero) hsmall.le
  exact ⟨a, ha, hdeep, hzero, hsmall, hfalse, htrue⟩

/-- The radius-four and radius-five example has a concrete nonzero shift, a private
origin with both possible readings, and the claimed one-sided bound. -/
theorem nondegenerate_four_five :
    ∃ t : ℂ, ∃ C : Code (pair 4 5), t ≠ 0 ∧ Swapped C t ∧ C.profile 0 ∈ Ioo (0 : ℝ) 1 ∧
      TwoSites.joint C 10 false = 0 ∧ 1 / 328 ≤ TwoSites.joint C 10 true := by
  obtain ⟨t, C, ht, hC⟩ := exists_swapped (s := 5) critical_lt_four
    (critical_lt_four.trans (by norm_num)) (by norm_num)
  exact ⟨t, C, ht, hC, hC.profile_zero_mem, TwoSites.joint_four_five hC⟩

open Walls.AdaptiveReadout in
/-- The fixed-pair collision is across different full observations and different parities. -/
theorem distinct_fixed_pair_collision (u : Fin 2 → ℂ) :
    ∃ i j : Fin 6, Even i.val ∧ ¬ Even j.val ∧
      (∀ l, u l ∈ observation i ↔ u l ∈ observation j) ∧ observation i ≠ observation j := by
  obtain ⟨k, hk⟩ := fixed_pair_collides u
  have hne : (k.castSucc : Fin 6) ≠ k.succ := by
    intro he
    have := congrArg Fin.val he
    simp at this
  by_cases h : Even k.val
  · refine ⟨k.castSucc, k.succ, h, ?_, hk, observation_injective.ne hne⟩
    simpa [Nat.even_add_one] using h
  · refine ⟨k.succ, k.castSucc, ?_, h, fun l ↦ (hk l).symm, observation_injective.ne hne.symm⟩
    simpa [Nat.even_add_one] using h

#print axioms joint_measurement
#print axioms shared_input_iff_joint_povm
#print axioms card_bound_of_nontrivial_bit
#print axioms deep_small_and_exclusion
#print axioms nondegenerate_four_five
#print axioms distinct_fixed_pair_collision
#print axioms Walls.OrbitRow.eq_of_row_sdiff_eq
#print axioms ObservationMenu.exists_decoder
#print axioms ObservationMenu.private_encoder
#print axioms ObservationMenu.realize
#print axioms ObservationMenu.universal
#print axioms TwoSites.joint_eq
#print axioms TwoSites.joint_small
#print axioms TwoSites.exists_distant_exclusion
#print axioms TwoSites.event_channel
#print axioms TwoSites.joint_four_five
#print axioms TwoSites.joint_four_fourteen
#print axioms TwoSites.not_restores_four_five
#print axioms Walls.AdaptiveReadout.abs_le_five_of_mem_crop
#print axioms Walls.AdaptiveReadout.probeAnswer_eq_table
#print axioms Walls.AdaptiveReadout.adaptive_decodes
#print axioms Walls.AdaptiveReadout.no_fixed_pair_decoder

end TDCSG.WindowReadoutReview

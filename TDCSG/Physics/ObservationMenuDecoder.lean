/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ObservationMenuBasic

/-!
# A finite decoder for all letters of a diffuse code
-/

@[expose] public noncomputable section

open Set MeasureTheory
open TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius TDCSG.Walls.OrbitRow
open TDCSG.Walls.OrbitMeter TDCSG.Physics.DiffuseWindow
open scoped InnerProductSpace

namespace TDCSG.Physics.ObservationMenu

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable {E : Set ℂ} {r : ι → ℝ} {z : Fin n → Label} {d : (Fin n → Bool) → ι}

/-- On the closed support of every amplitude the decoded bit string
identifies its logical letter, without the sector as side information. -/
def Decodes (C : Code r) (z : Fin n → Label) (d : (Fin n → Bool) → ι) : Prop :=
  ∀ k i, ∀ x ∈ tsupport (C.amp k i), d (bits z (r i) x) = k

/-- Compact separation gives one finite menu, even outside an erasure with
arbitrarily large holes. None of the decoding decisions requires the input state. -/
theorem exists_decoder (C : Code r) (hE : ¬ RelativelyDense E) :
    ∃ n : ℕ, ∃ z : Fin n → Label, Outside z E ∧ ∃ d, Decodes C z d := by
  classical
  let L (k : ι) : Set (ℝ × ℂ) := ⋃ i, {r i} ×ˢ tsupport (C.amp k i)
  have hc (k : ι) : IsCompact (L k) :=
    isCompact_iUnion fun i ↦ isCompact_singleton.prod (C.compact k i).isCompact
  have hr (k : ι) (p : ℝ × ℂ) (hp : p ∈ L k) : criticalRadius 5 < p.1 := by
    obtain ⟨i, hi, _⟩ := mem_iUnion.mp hp
    exact (mem_singleton_iff.mp hi).symm ▸ C.above i
  have hd {k l : ι} (hkl : k ≠ l) : Disjoint (L k) (L l) := by
    refine Set.disjoint_left.mpr fun p hp hq ↦ ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion.mp hp
    obtain ⟨j, hj, hxj⟩ := mem_iUnion.mp hq
    have hij := C.distinct ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj))
    subst j
    exact Set.disjoint_left.mp (C.separated k l hkl i) hxi hxj
  let S := ⋃ k, ⋃ l, ⋃ (_ : k ≠ l), L k ×ˢ L l
  have hs : IsCompact S := isCompact_iUnion fun k ↦ isCompact_iUnion fun l ↦
    isCompact_iUnion fun _ ↦ (hc k).prod (hc l)
  have hk : ∀ p ∈ S, criticalRadius 5 < p.1.1 ∧ criticalRadius 5 < p.2.1 ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨k, l, h⟩ := mem_iUnion₂.mp hp
    obtain ⟨hne, hi, hj⟩ := mem_iUnion.mp h
    exact ⟨hr k _ hi, hr l _ hj, fun he ↦ disjoint_left.mp (hd hne) (he ▸ hi) hj⟩
  obtain ⟨n, z, hz, ht⟩ := exists_strict_menu_outside hs hk hE
  let valid (b : Fin n → Bool) (k : ι) := ∃ p ∈ L k, bits z p.1 p.2 = b
  have hu (b : Fin n → Bool) (k l : ι) (hk : valid b k) (hl : valid b l) : k = l := by
    obtain ⟨p, hp, hpb⟩ := hk
    obtain ⟨q, hq, hqb⟩ := hl
    by_contra hne
    obtain ⟨j, hj⟩ := ht (p, q) (mem_iUnion₂.mpr ⟨k, l, mem_iUnion.mpr ⟨hne, hp, hq⟩⟩)
    have he : bits z p.1 p.2 j = true ↔ bits z q.1 q.2 j = true := by rw [hpb, hqb]
    simp [bits] at he
    rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h₂.not_ge (he.mp h₁.le)
    · exact h₂.not_ge (he.mpr h₁.le)
  have hn : Nonempty ι := by
    by_contra! h
    have hzero := C.normalized
    simp at hzero
  let d (b : Fin n → Bool) := if h : ∃ k, valid b k then h.choose else Classical.choice hn
  refine ⟨n, z, hz, d, fun k i x hx ↦ ?_⟩
  have hv : valid (bits z (r i) x) k :=
    ⟨(r i, x), mem_iUnion.mpr ⟨i, mem_singleton _, hx⟩, rfl⟩
  have h : ∃ l, valid (bits z (r i) x) l := ⟨k, hv⟩
  rw [show d (bits z (r i) x) = _ from dite_eq_left h]
  exact hu _ _ _ h.choose_spec hv

variable {C : Code r}

/-- A decoded event acts exactly on every basis vector, including the sectors
where the amplitude might vanish almost everywhere on the event. -/
theorem Decodes.event_state (hd : Decodes C z d) (A : Set ι) (k : ι) :
    event r z (d ⁻¹' A) (C.state k) = A.indicator C.state k := by
  refine PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [event_ae r z (d ⁻¹' A) (C.state k) i, C.state_ae k i] with x hm hs
  rw [hm]
  by_cases hx : x ∈ tsupport (C.amp k i)
  · by_cases hk : k ∈ A <;> simp [hd k i x hx, hk]
  · have hzero : C.amp k i x = 0 := by
      by_contra h
      exact hx (subset_tsupport _ h)
    by_cases hk : k ∈ A <;> by_cases hy : d (bits z (r i) x) ∈ A <;>
      simp [hy, hk, hs, hzero]

/-- Before compression, the decoded event also preserves the encoded subspace. -/
theorem Decodes.event_encoder (hd : Decodes C z d) (A : Set ι) (v : K ι) :
    event r z (d ⁻¹' A) (C.encoder v) = C.encoder (WithLp.toLp 2 (A.indicator v)) := by
  rw [C.encoder_apply, map_sum, C.encoder_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hd.event_state]
  by_cases hk : k ∈ A <;> simp [hk]

/-- All matrix elements, with any additional isometry on the input. -/
theorem Decodes.response (hd : Decodes C z d) (U : K κ →ₗᵢ[ℂ] K ι) (A : Set ι) (v w : K κ) :
    response r z (d ⁻¹' A) (C.encoder (U v)) (C.encoder (U w)) =
      ∑ i, A.indicator (fun i ↦ ⟪U v i, U w i⟫_ℂ) i := by
  rw [response_eq_inner, hd.event_encoder, LinearIsometry.inner_map_map, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : k ∈ A <;> simp [h]

/-- The sector and site scalars remain unchanged by the input isometry. -/
theorem private_encoder (C : Code r) (U : K κ →ₗᵢ[ℂ] K ι) :
    Private r (C.encoder.comp U) := by
  constructor
  · intro z
    refine ⟨C.profile z, C.profile_mem z, fun v w ↦ ?_⟩
    exact (C.compress z (U v) (U w)).trans (by rw [U.inner_map_map])
  · intro i
    have hi : C.prior i ≤ 1 := by
      rw [← C.normalized]
      exact Finset.single_le_sum (fun j _ ↦ (C.positive j).le) (Finset.mem_univ i)
    refine ⟨C.prior i, ⟨C.positive i, hi⟩, fun v w ↦ ?_⟩
    exact (C.sector_compress i (U v) (U w)).trans (by rw [U.inner_map_map])

/-- A single finite menu outside any prescribed internal closed ball
recovers all logical events for every input isometry. -/
theorem outside_ball (C : Code r) (H : ℝ) :
    ∃ n : ℕ, ∃ z : Fin n → Label, (∀ j, weight (z j) = 0 ∧ H < ‖internal (z j)‖) ∧
      ∃ d, Decodes C z d ∧ ∀ (U : K κ →ₗᵢ[ℂ] K ι) (A : Set ι) v w,
        response r z (d ⁻¹' A) (C.encoder (U v)) (C.encoder (U w)) =
          ∑ i, A.indicator (fun i ↦ ⟪U v i, U w i⟫_ℂ) i := by
  obtain ⟨n, z, hz, d, hd⟩ := exists_decoder C
    (not_relativelyDense_of_bounded (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := H)))
  exact ⟨n, z, fun j ↦ ⟨(hz j).1, by simpa using (hz j).2⟩, d, hd, hd.response⟩

end TDCSG.Physics.ObservationMenu

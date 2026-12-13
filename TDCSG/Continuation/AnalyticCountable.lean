/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticSpace

/-!
# Second countability of connected families of germs

For a separated local homeomorphism to a locally connected second-countable base,
take all sections over a countable basis of connected opens. Over a fixed basic
open, two such sections either agree or have disjoint images. Any one chart meets
only countably many others, and finite chains of overlapping charts suffice.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TDCSG.Continuation

private theorem countable_chains {I E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    (W : I → Set E) (ho : ∀ i, IsOpen (W i)) (hc : ∀ x, ∃ i, x ∈ W i)
    (hn : ∀ i, {j | (W i ∩ W j).Nonempty}.Countable) :
    ∃ t : Set I, t.Countable ∧ ⋃ i : t, W i = univ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  obtain ⟨i₀, h₀⟩ := hc x
  let stage : ℕ → Set I := Nat.rec {i₀} fun _ s ↦ ⋃ i ∈ s, {j | (W i ∩ W j).Nonempty}
  have count (k : ℕ) : (stage k).Countable := by
    induction k with
    | zero => exact countable_singleton _
    | succ k ih => exact ih.biUnion fun i _ ↦ hn i
  let t := ⋃ k, stage k
  let A := ⋃ i : t, W i
  have hA : IsOpen A := isOpen_iUnion fun i ↦ ho _
  have hB : IsOpen Aᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨j, hj⟩ := hc y
    refine ⟨W j, ?_, ho j, hj⟩
    intro z hz h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨k, hk⟩ := mem_iUnion.mp i.2
    have hnext : j ∈ stage (k + 1) :=
      mem_iUnion₂.mpr ⟨i, hk, z, hi, hz⟩
    exact hy (mem_iUnion.mpr ⟨⟨j, mem_iUnion.mpr ⟨k + 1, hnext⟩⟩, hj⟩)
  refine ⟨t, countable_iUnion count, IsClopen.eq_univ ⟨isOpen_compl_iff.mp hB, hA⟩ ?_⟩
  exact ⟨x, mem_iUnion.mpr ⟨⟨i₀, mem_iUnion.mpr ⟨0, rfl⟩⟩, h₀⟩⟩

/-- A connected, Hausdorff space locally projected homeomorphically onto a locally
connected second-countable base is second countable. -/
theorem secondCountable_of_localHomeomorph {E X : Type*} [TopologicalSpace E] [ConnectedSpace E]
    [T2Space E] [TopologicalSpace X] [LocallyConnectedSpace X] [SecondCountableTopology X]
    {p : E → X} (hp : IsLocalHomeomorph p) : SecondCountableTopology E := by
  obtain ⟨B, hb, hc, hbasis⟩ :=
    (IsTopologicalBasis.isOpen_isPreconnected (α := X)).exists_countable
  let : Countable B := hc.to_subtype
  let Sec (U : B) := {s : C(U.1, E) // p ∘ s = Subtype.val}
  let W : (Σ U, Sec U) → Set E := fun i ↦ range i.2.val
  have ho (i : Σ U, Sec U) : IsOpen (W i) := by
    have he : IsOpenEmbedding (p ∘ i.2.val) := by
      rw [i.2.property]
      exact (hb i.1.2).1.isOpenEmbedding_subtypeVal
    exact (hp.isOpenEmbedding_of_comp he i.2.val.continuous).isOpen_range
  have cov (x : E) : ∃ i, x ∈ W i := by
    let e := hp.localInverseAt x
    obtain ⟨U, hu, hx, hsub⟩ := hbasis.exists_subset_of_mem_open
      (show p x ∈ e.source from hp.apply_self_mem_localInverseAt_source) e.open_source
    let s : C(U, E) := ⟨e ∘ Subtype.val, e.continuousOn.comp_continuous
      continuous_subtype_val (fun z ↦ hsub z.2)⟩
    have hs : p ∘ s = Subtype.val := funext fun z ↦ hp.apply_localInverseAt_of_mem (hsub z.2)
    exact ⟨⟨⟨U, hu⟩, s, hs⟩, ⟨p x, hx⟩, hp.localInverseAt_apply_self⟩
  have neighbors (i : Σ U, Sec U) (V : B) :
      {t : Sec V | (W i ∩ W ⟨V, t⟩).Nonempty}.Countable := by
    let : PreconnectedSpace V.1 := isPreconnected_iff_preconnectedSpace.mp (hb V.2).2
    let a : Sec V → Set i.1.1 := fun t ↦ i.2.val ⁻¹' W ⟨V, t⟩
    apply Set.PairwiseDisjoint.countable_of_isOpen (s := a)
    · intro s _ t _ hne
      rw [Function.onFun, disjoint_left]
      rintro z ⟨u, hu⟩ ⟨v, hv⟩
      have h : s.val u = t.val v := hu.trans hv.symm
      have he : u = v := Subtype.ext ((congrFun s.property u).symm.trans
        ((congrArg p h).trans (congrFun t.property v)))
      subst v
      apply hne
      apply Subtype.ext
      exact DFunLike.coe_injective ((T2Space.isSeparatedMap p).eq_of_comp_eq
        hp.isLocallyInjective s.val.continuous t.val.continuous
        (s.property.trans t.property.symm) u h)
    · exact fun t _ ↦ (ho ⟨V, t⟩).preimage i.2.val.continuous
    · rintro t ⟨e, ⟨z, rfl⟩, ht⟩
      exact ⟨z, ht⟩
  have hn (i : Σ U, Sec U) : {j | (W i ∩ W j).Nonempty}.Countable := by
    refine (countable_iUnion fun V ↦ (neighbors i V).image (Sigma.mk V)).mono ?_
    rintro ⟨V, t⟩ h
    exact mem_iUnion.mpr ⟨V, t, h, rfl⟩
  obtain ⟨t, ht, hall⟩ := countable_chains W ho cov hn
  let : Countable t := ht.to_subtype
  let : ∀ i : t, SecondCountableTopology (W i) := fun i ↦ by
    have he : IsOpenEmbedding (p ∘ i.val.2.val) := by
      rw [i.val.2.property]
      exact (hb i.val.1.2).1.isOpenEmbedding_subtypeVal
    have hsec := hp.isOpenEmbedding_of_comp he i.val.2.val.continuous
    exact hsec.toIsEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact secondCountableTopology_of_countable_cover (fun i : t ↦ ho i) hall

end TDCSG.Continuation

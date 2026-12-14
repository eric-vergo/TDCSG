/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.TuplePropagation

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Generic simultaneous density

For each finite index type a dense countable intersection of open sets of
starting tuples has dense common forward orbit. A prescribed starting tuple
is covered whenever its orbit closure contains a product of positive circles.
-/

@[expose] public section

open Set Metric

namespace TDCSG.Smoothing

variable {ι : Type*} {f g : ℝ → ℝ} {U : Set (ι → ℂ)}

private theorem isOpen_hits_forwardWord (hcf : Continuous f) (hcg : Continuous g)
    (hU : IsOpen U) :
    IsOpen {z : ι → ℂ | ∃ l, (fun i ↦ forwardWord f g l (z i)) ∈ U} := by
  rw [ofPred_exists]
  exact isOpen_iUnion fun l ↦ hU.preimage (continuous_pi fun i ↦
    (continuous_forwardWord hcf hcg l).comp (continuous_apply i))

/-- For any nonempty open target the starting tuples reaching it under
one common word are dense. -/
theorem dense_hits_forwardWord [Finite ι] (hcf : Continuous f) (hcg : Continuous g)
    (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0)) (hU : IsOpen U) (hne : U.Nonempty) :
    Dense {z : ι → ℂ | ∃ l, (fun i ↦ forwardWord f g l (z i)) ∈ U} := by
  let := Fintype.ofFinite ι
  let K := {z : ι → ℂ | ∃ l, (fun i ↦ forwardWord f g l (z i)) ∈ U}ᶜ
  have hK : IsClosed K := (isOpen_hits_forwardWord hcf hcg hU).isClosed_compl
  have h₀ : MapsTo (fun z i ↦ twist 0 f (z i)) K K := by
    rintro z hz ⟨l, hl⟩
    exact hz ⟨false :: l, hl⟩
  have h₁ : MapsTo (fun z i ↦ twist 1 g (z i)) K K := by
    rintro z hz ⟨l, hl⟩
    exact hz ⟨true :: l, hl⟩
  apply Metric.dense_iff.mpr
  intro x ε hε
  by_contra hmiss
  have hx : x ∈ productSphereCenters K (fun _ ↦ ε / 2) := by
    intro z hz hhit
    apply hmiss
    refine ⟨z, mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun i ↦ ?_), hhit⟩
    exact (mem_sphere.mp (hz i)).trans_lt (half_lt_self hε)
  have he := eq_univ_of_product_sphere_subset hcf hcg hif hig hK h₀ h₁
    (fun _ ↦ half_pos hε) hx
  obtain ⟨z, hz⟩ := hne
  have hzK : z ∈ K := he.symm ▸ mem_univ _
  exact hzK ⟨[], hz⟩

/-- A dense countable intersection of open sets of finite tuples admits
simultaneous approximation of arbitrary targets by common forward words.
The number of coordinates is arbitrary and neither profile needs a turn bound. -/
theorem generic_denseRange_forwardWord (ι : Type*) [Finite ι] (hcf : Continuous f)
    (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0)) :
    Dense {z : ι → ℂ | DenseRange (fun l i ↦ forwardWord f g l (z i))} ∧
    IsGδ {z : ι → ℂ | DenseRange (fun l i ↦ forwardWord f g l (z i))} := by
  obtain ⟨B, hB, hne, hb⟩ := TopologicalSpace.exists_countable_basis (ι → ℂ)
  have hnonempty (U : Set (ι → ℂ)) (hU : U ∈ B) : U.Nonempty :=
    nonempty_iff_ne_empty.mpr (fun he ↦ hne (he ▸ hU))
  have he : {z : ι → ℂ | DenseRange (fun l i ↦ forwardWord f g l (z i))} =
      ⋂ U ∈ B, {z : ι → ℂ | ∃ l, (fun i ↦ forwardWord f g l (z i)) ∈ U} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun hd U hU ↦ hd.exists_mem_open (hb.isOpen hU) (hnonempty U hU)
    · intro hh
      apply hb.dense_iff.mpr
      intro U hU _
      obtain ⟨l, hl⟩ := hh U hU
      exact ⟨_, hl, mem_range_self l⟩
  rw [he]
  have ho := fun U hU ↦ isOpen_hits_forwardWord hcf hcg (hb.isOpen (show U ∈ B from hU))
  exact ⟨dense_biInter_of_isOpen ho hB
    (fun U hU ↦ dense_hits_forwardWord hcf hcg hif hig (hb.isOpen hU) (hnonempty U hU)),
    IsGδ.biInter hB (fun U hU ↦ (ho U hU).isGδ)⟩

end TDCSG.Smoothing

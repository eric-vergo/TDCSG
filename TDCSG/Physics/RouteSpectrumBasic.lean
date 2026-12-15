/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftSpanBasic

/-! # Certificates for covering a binary vector space by affine subspaces -/

@[expose] public section

namespace TDCSG.Physics.RouteSpectrum

variable {V J : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem dual_subset [Finite J] (f : Module.Dual (ZMod 2) (J → ZMod 2)) :
    ∃ T : Finset J, ∀ x, f x = ∑ j ∈ T, x j := by
  classical
  let := Fintype.ofFinite J
  refine ⟨Finset.univ.filter (fun j ↦ f (Pi.single j 1) = 1), fun x ↦ ?_⟩
  have hx : x = ∑ j, x j • Pi.single j (1 : ZMod 2) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [hx, map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  exact (by decide +kernel : ∀ a b : ZMod 2, a * b = if b = 1 then a else 0) _ _

/-- An affine hyperplane cover is certified by summing a subset of the complementary
equations to the contradiction `0 = 1`. This also handles zero functionals and repeats. -/
theorem cover_iff (ℓ : J → Module.Dual (ZMod 2) V) (b : J → ZMod 2) (A : Finset J) :
    (∀ x, ∃ j ∈ A, ℓ j x = b j) ↔
      ∃ T ⊆ A, ∑ j ∈ T, ℓ j = 0 ∧ ∑ j ∈ T, (b j + 1) = 1 := by
  classical
  have bit (a b : ZMod 2) : a ≠ b ↔ a = b + 1 := by revert a b; decide +kernel
  constructor
  · intro h
    let L : V →ₗ[ZMod 2] (A → ZMod 2) := LinearMap.pi fun j : A ↦ ℓ j
    let y := fun j : A ↦ b j + 1
    have hy : y ∉ LinearMap.range L := by
      rintro ⟨x, hx⟩
      obtain ⟨j, hj, he⟩ := h x
      exact (bit _ _).mpr (congrFun hx ⟨j, hj⟩) he
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hy
    push Not at hy
    obtain ⟨f, hf, hn⟩ := hy
    rw [Submodule.mem_dualAnnihilator] at hf
    obtain ⟨T, hT⟩ := dual_subset f
    refine ⟨T.image Subtype.val, ?_, ?_, ?_⟩
    · exact Finset.image_subset_iff.mpr fun j _ ↦ j.property
    · ext x
      rw [LinearMap.sum_apply, Finset.sum_image (Subtype.val_injective.injOn)]
      exact (hT (L x)).symm.trans (hf _ (LinearMap.mem_range_self L x))
    · rw [Finset.sum_image (Subtype.val_injective.injOn)]
      exact (hT y).symm.trans ((by decide +kernel : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hn)
  rintro ⟨T, hT, hℓ, hb⟩ x
  by_contra! h
  have hz : (0 : ZMod 2) = 1 := calc
    0 = (∑ j ∈ T, ℓ j) x := by rw [hℓ]; rfl
    _ = ∑ j ∈ T, (b j + 1) := by
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j hj ↦ (bit _ _).mp (h j (hT hj))
    _ = 1 := hb
  exact zero_ne_one hz

/-- For intersections of tests each choice of one test per route must give a cover.
The test sets may depend on the route and may be empty. -/
theorem cover_all_iff {C : Type*} (test : J → C → Prop)
    (ℓ : J → C → Module.Dual (ZMod 2) V) (b : J → C → ZMod 2) (A : Finset J) :
    (∀ x, ∃ j ∈ A, ∀ c, test j c → ℓ j c x = b j c) ↔
      ∀ c : A → C, (∀ j : A, test j (c j)) →
        ∃ T : Finset A, ∑ j ∈ T, ℓ j (c j) = 0 ∧ ∑ j ∈ T, (b j (c j) + 1) = 1 := by
  classical
  have h (c : A → C) :
      (∀ x, ∃ j : A, ℓ j (c j) x = b j (c j)) ↔
      ∃ T : Finset A, ∑ j ∈ T, ℓ j (c j) = 0 ∧ ∑ j ∈ T, (b j (c j) + 1) = 1 := by
    simpa only [Finset.mem_univ, true_and, Finset.subset_univ] using
      cover_iff (fun j : A ↦ ℓ j (c j)) (fun j ↦ b j (c j)) Finset.univ
  simp_rw [← h]
  constructor
  · intro H c hc x
    obtain ⟨j, hj, he⟩ := H x
    exact ⟨⟨j, hj⟩, he _ (hc ⟨j, hj⟩)⟩
  intro H x
  by_contra! hx
  choose c hc hn using fun j : A ↦ hx j j.property
  obtain ⟨j, hj⟩ := H c hc x
  exact hn j hj

end TDCSG.Physics.RouteSpectrum
end

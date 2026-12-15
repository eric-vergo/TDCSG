/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # Sections for permutation actions with prescribed phase products -/

@[expose] public section

open Equiv MulAction Subgroup

namespace TDCSG.Physics.SpinSection

variable {ι G A : Type*} [Group G] [MulAction G ι] [CommGroup A]

/-- Multiplicative choice from the actual phase fibres, indexed by input site. -/
def Compatible (F : G → (ι → A) → Prop) : Prop :=
  ∃ f : G → ι → A, (∀ g, F g (f g)) ∧ ∀ g h i, f (g * h) i = f g (h • i) * f h i

variable (o : ι) (t : ι → G) (ht : ∀ i, t i • o = i)

/-- Return to the base site along the chosen access paths. -/
def back (g : G) (i : ι) : stabilizer G o :=
  ⟨(t (g • i))⁻¹ * g * t i, by
    rw [mem_stabilizer_iff, mul_smul, ht, mul_smul, inv_smul_eq_iff, ht]⟩

/-- A stabilizer character gives a multiplicative row before imposing any fibre constraint. -/
theorem back_mul (χ : stabilizer G o →* A) (g h : G) (i : ι) :
    χ (back o t ht (g * h) i) = χ (back o t ht g (h • i)) * χ (back o t ht h i) := by
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  simp [back, mul_smul, mul_assoc]

/-- Every multiplicative choice has this form up to phases at the sites, even in a
restricted fibre. Its character is read off on loops at the base site. -/
theorem normal_form (f : G → ι → A) (hf : ∀ g h i, f (g * h) i = f g (h • i) * f h i) :
    ∃ χ : stabilizer G o →* A, (∀ h : stabilizer G o, χ h = f h.val o) ∧
      ∀ g i, f g i = f (t (g • i)) o * χ (back o t ht g i) * (f (t i) o)⁻¹ := by
  let χ : stabilizer G o →* A :=
    { toFun h := f h.val o
      map_one' := by
        have h := hf 1 1 o
        rw [one_mul, one_smul] at h
        exact (mul_right_cancel (h.symm.trans (one_mul _).symm))
      map_mul' := fun g h ↦ by
        rw [Subgroup.coe_mul, hf, mem_stabilizer_iff.mp h.property] }
  refine ⟨χ, fun _ ↦ rfl, fun g i ↦ ?_⟩
  have e : t (g • i) * (back o t ht g i).val = g * t i := by simp [back, mul_assoc]
  rw [eq_mul_inv_iff_mul_eq]
  have k := congrArg (fun a ↦ f a o) e
  simp only [hf, mem_stabilizer_iff.mp (back o t ht g i).property, ht] at k
  exact k.symm

variable [Fintype ι]

/-- Site product in the access coordinates is Mathlib's transfer homomorphism. -/
theorem transfer_apply [(stabilizer G o).FiniteIndex] (χ : stabilizer G o →* A) (g : G) :
    χ.transfer g = ∏ i, χ (back o t ht g i) := by
  let H := stabilizer G o
  let e : G ⧸ H ≃ ι :=
    Equiv.ofBijective (ofQuotientStabilizer G o)
      ⟨injective_ofQuotientStabilizer G o, fun i ↦ ⟨QuotientGroup.mk (t i), ht i⟩⟩
  let r : G ⧸ H → G := fun q ↦ t (e q)
  have hr (q : G ⧸ H) : (r q : G ⧸ H) = q := e.injective (ht (e q))
  let S : H.LeftTransversal := ⟨Set.range r, isComplement_range_left hr⟩
  have hs (q : G ⧸ H) : (S.2.leftQuotientEquiv q : G) = t (e q) :=
    IsComplement.leftQuotientEquiv_apply hr q
  let := H.fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_def χ S]
  unfold leftTransversals.diff
  refine Fintype.prod_equiv ((toPerm g : Perm (G ⧸ H)).symm.trans e) _ _ fun q ↦ ?_
  congr 1
  apply Subtype.ext
  have he (q : G ⧸ H) : e (g⁻¹ • q) = g⁻¹ • e q := ofQuotientStabilizer_smul G o _ _
  simp only [smul_apply_eq_smul_apply_inv_smul, hs, smul_eq_mul, back,
    Equiv.trans_apply, toPerm_symm_apply, he, smul_inv_smul, mul_assoc]

include ht in
/-- The product condition suffices precisely when the prescribed total character
is transferred from the stabilizer. Completeness of each fibre is used for sufficiency. -/
theorem compatible_iff_transfer [(stabilizer G o).FiniteIndex] (σ : G →* A)
    (F : G → (ι → A) → Prop) (hF : ∀ g s, F g s ↔ ∏ i, s i = σ g) :
    Compatible F ↔ ∃ χ : stabilizer G o →* A, χ.transfer = σ := by
  constructor
  · rintro ⟨f, hmem, hf⟩
    obtain ⟨χ, _, hk⟩ := normal_form o t ht f hf
    refine ⟨χ, MonoidHom.ext fun g ↦ ?_⟩
    rw [transfer_apply o t ht, ← (hF g _).mp (hmem g)]
    have he : (∏ i, f (t (g • i)) o) = ∏ i, f (t i) o :=
      Equiv.prod_comp (toPerm g : Perm ι) (fun i ↦ f (t i) o)
    conv_rhs => arg 2; ext i; rw [hk]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, he, Finset.prod_inv_distrib]
    rw [mul_comm _ (∏ i, χ _), mul_inv_cancel_right]
  · rintro ⟨χ, rfl⟩
    exact ⟨fun g i ↦ χ (back o t ht g i), fun g ↦
      (hF _ _).mpr (transfer_apply o t ht χ g).symm, back_mul o t ht χ⟩

variable [DecidableEq ι]

/-- For a symmetric position action in even degree, no multiplicative choice
can have nontrivial total phase over a transposition. -/
theorem prod_swap {x y : ι} (hxy : x ≠ y) (he : Even (Fintype.card ι))
    (f : Perm ι → ι → A) (hf : ∀ g h i, f (g * h) i = f g (h i) * f h i) :
    ∏ i, f (swap x y) i = 1 := by
  let p := swap x y
  have hone (i : ι) : f 1 i = 1 := by
    have h := hf 1 1 i
    rw [one_mul, Perm.one_apply] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)
  have hinv (i : ι) : f p (p i) * f p i = 1 := by
    rw [← hf, show p * p = 1 from swap_mul_self _ _, hone]
  let S : Finset ι := {x, y}
  have hs : ∏ i ∈ S, f p i = 1 := by
    rw [Finset.prod_pair hxy, mul_comm]
    simpa only [p, swap_apply_left] using hinv x
  rw [← Finset.prod_mul_prod_compl S, hs, one_mul]
  rcases Sᶜ.eq_empty_or_nonempty with hem | ⟨u, hu⟩
  · rw [hem, Finset.prod_empty]
  have hfix {i : ι} (hi : i ∈ Sᶜ) : p i = i := by
    simpa [p, S, Perm.support_swap hxy, ← Perm.notMem_support] using hi
  have hconst (i : ι) (hi : i ∈ Sᶜ) : f p i = f p u := by
    have hcomm : p * swap u i = swap u i * p := by
      rw [mul_swap_eq_swap_mul, hfix hu, hfix hi]
    have h := congrArg (fun g ↦ f g u) hcomm
    simpa only [hf, swap_apply_left, hfix hu, mul_comm (f (swap u i) u),
      mul_left_inj] using h
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hcard : Even Sᶜ.card := by
    rw [Finset.card_compl, show S.card = 2 from Finset.card_pair hxy]
    rw [Nat.even_iff] at he ⊢
    omega
  obtain ⟨k, hk⟩ := hcard
  rw [hk, ← two_mul, pow_mul, sq]
  have h := hinv u
  rw [hfix hu] at h
  rw [h, one_pow]

end TDCSG.Physics.SpinSection

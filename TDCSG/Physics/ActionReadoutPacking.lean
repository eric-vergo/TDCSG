/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutBasic
import Mathlib.Combinatorics.Hall.Finite

/-!
# Packing free strings across diagonal sectors

Each allowed planar orbit supplies one string in total, even if it meets
several sectors. Hall's condition follows by counting strings before
identifying the members of each orbit.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace TDCSG.Physics.ActionReadout

variable {C I O X P R : Type*}

/-- The union of the chosen sectors meets each orbit in at most m strings.
The hypotheses allow different numbers of strings in different sectors. -/
theorem select_orbits [Finite C] [Fintype I]
    (E : C → Finset X) (key : X → O) (bucket : O → Finset X)
    (hd : ∀ c d, c ≠ d → Disjoint (E c) (E d))
    (hk : ∀ c, ∀ x ∈ E c, x ∈ bucket (key x))
    {m : ℕ} (hm : 0 < m) (hb : ∀ o, (bucket o).card ≤ m)
    (he : ∀ c, Fintype.card I * m ≤ (E c).card) :
    ∃ s : C × I → X, (∀ z, s z ∈ E z.1) ∧ Function.Injective (key ∘ s) := by
  classical
  let t (z : C × I) := (E z.1).image key
  have hall (A : Finset (C × I)) : A.card ≤ (A.biUnion t).card := by
    let D := A.image Prod.fst
    have ha : A ⊆ D ×ˢ Finset.univ :=
      fun z hz ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩
    have hsub : D.biUnion E ⊆ (A.biUnion t).biUnion bucket := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_biUnion.mpr ⟨key x, Finset.mem_biUnion.mpr
        ⟨z, hz, Finset.mem_image_of_mem _ hxc⟩, hk _ _ hxc⟩
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      A.card * m ≤ (D ×ˢ (Finset.univ : Finset I)).card * m :=
        Nat.mul_le_mul_right _ (Finset.card_le_card ha)
      _ = ∑ _ ∈ D, Fintype.card I * m := by simp [mul_assoc]
      _ ≤ (D.biUnion E).card := by
        rw [Finset.card_biUnion (fun c _ d _ h ↦ hd c d h)]
        exact Finset.sum_le_sum fun c _ ↦ he c
      _ ≤ ((A.biUnion t).biUnion bucket).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le_card_mul _ _ m fun o _ ↦ hb o
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  choose s hs heq using fun z ↦ Finset.mem_image.mp (hmem z)
  exact ⟨s, hs, (show key ∘ s = f from funext heq).symm ▸ hf⟩

variable [Fintype C] [Fintype X] [DecidableEq X]

/-- A computational basis string. -/
def ket (x : X) : Space X := EuclideanSpace.single x 1

/-- Equal amplitudes on one selected string in each extension sector. -/
def encode (s : C × I → X) (i : I) : Space X :=
  ((Real.sqrt (Fintype.card C) : ℂ)⁻¹) • ∑ c, ket (s (c, i))

variable [Nonempty C]

/-- A single coherent encoder for all planar lifts and all residual phases.
The row test is the unnormalized character orthogonality identity. -/
theorem joint_of_selection [DecidableEq R]
    (s : C × I → X) (U : P → R → Space X →ₗ[ℂ] Space X)
    (move : P → X → X) (phase : P → R → X → ℂ)
    (hu : ∀ p r z, U p r (ket (s z)) = phase p r (s z) • ket (move p (s z)))
    (hi : Function.Injective fun z : P × C × I ↦ move z.1 (s z.2))
    (hf : ∀ p i r t, ∑ c, conj (phase p r (s (c, i))) * phase p t (s (c, i)) =
      if r = t then (Fintype.card C : ℂ) else 0) :
    Joint (fun z : (P × R) × I ↦ U z.1.1 z.1.2 (encode s z.2)) := by
  classical
  have ho : Orthonormal ℂ (fun z : P × C × I ↦ ket (move z.1 (s z.2))) :=
    EuclideanSpace.orthonormal_single.comp _ hi
  have hket (p q : P) (c d : C) (i j : I) :
      ⟪ket (move p (s (c, i))), ket (move q (s (d, j)))⟫_ℂ =
        if p = q ∧ c = d ∧ i = j then 1 else 0 := by
    simpa using (orthonormal_iff_ite.mp ho (p, c, i) (q, d, j))
  rw [Joint, orthonormal_iff_ite]
  rintro ⟨⟨p, r⟩, i⟩ ⟨⟨q, t⟩, j⟩
  simp only [encode, map_smul, map_sum, hu]
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp only [inner_smul_left, inner_smul_right,
    inner_sum, hket, map_inv₀, Complex.conj_ofReal]
  by_cases hp : p = q
  · subst q
    by_cases hi' : i = j
    · subst j
      have hn : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
      have he : (Real.sqrt (Fintype.card C) : ℂ) ^ 2 = Fintype.card C := by
        exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card C))
      simp only [and_true, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Prod.mk.injEq]
      simp_rw [mul_comm (phase p t _) (conj _)]
      rw [hf, ← mul_assoc, ← sq, inv_pow, he]
      simp [mul_ite, hn]
    · simp [hi']
  · simp [hp]

/-- Attain the free-string lower bound with the supplied physical operators. -/
theorem joint_lower [Fintype I] [DecidableEq R]
    (E : C → Finset X) (key : X → O) (bucket : O → Finset X)
    (hd : ∀ c d, c ≠ d → Disjoint (E c) (E d))
    (hk : ∀ c, ∀ x ∈ E c, x ∈ bucket (key x))
    {m : ℕ} (hm : 0 < m) (hb : ∀ o, (bucket o).card ≤ m)
    (he : ∀ c, Fintype.card I * m ≤ (E c).card)
    (U : P → R → Space X →ₗ[ℂ] Space X) (move : P → X → X) (phase : P → R → X → ℂ)
    (hu : ∀ c, ∀ x ∈ E c, ∀ p r, U p r (ket x) = phase p r x • ket (move p x))
    (ho : ∀ c d, ∀ x ∈ E c, ∀ y ∈ E d, ∀ p q,
      move p x = move q y → key x = key y)
    (hfree : ∀ c, ∀ x ∈ E c, Function.Injective fun p ↦ move p x)
    (hf : ∀ s : C → X, (∀ c, s c ∈ E c) → ∀ p r t,
      ∑ c, conj (phase p r (s c)) * phase p t (s c) =
        if r = t then (Fintype.card C : ℂ) else 0) :
    ∃ s : C × I → X, (∀ z, s z ∈ E z.1) ∧
      Joint (fun z : (P × R) × I ↦ U z.1.1 z.1.2 (encode s z.2)) := by
  obtain ⟨s, hs, hkey⟩ := select_orbits E key bucket hd hk hm hb he
  refine ⟨s, hs, joint_of_selection s U move phase (fun p r z ↦ hu _ _ (hs z) p r) ?_
    (fun p i ↦ hf (fun c ↦ s (c, i)) (fun c ↦ hs (c, i)) p)⟩
  rintro ⟨p, x⟩ ⟨q, y⟩ e
  have heq : x = y := hkey (ho _ _ _ (hs x) _ (hs y) p q e)
  subst y
  exact Prod.ext (hfree _ _ (hs x) e) rfl

end TDCSG.Physics.ActionReadout

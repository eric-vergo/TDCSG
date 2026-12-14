/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalCoverCharacter

/-!
# Linear and projective orbits of the transported germs
-/

@[expose] public section

open Filter Topology Finset ZMod Metric
open scoped Real

namespace TDCSG.Continuation.ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {x : ℂ}

/-- The synthesis map in the local variable upstairs. -/
def germ (N : ℕ) [NeZero N] (x : ℂ) : (ZMod N → ℂ) →ₗ[ℂ] Germ (𝓝 x) ℂ where
  toFun c := kernel c
  map_add' c d := by
    rw [← Germ.coe_add]
    congr 1
    funext z
    simp [kernel, residue, add_mul, sum_add_distrib]
  map_smul' r c := by
    rw [RingHom.id_apply, ← Germ.coe_smul]
    congr 1
    funext z
    simp [kernel, residue, mul_sum, mul_assoc]

theorem germ_injective (N : ℕ) [NeZero N] (hx : ‖x‖ < 1) :
    Function.Injective (germ N x) := by
  intro c d he
  have hz : germ N x (c - d) = 0 := by rw [map_sub, he, sub_self]
  have hg : (0 : ℂ → ℂ) =ᶠ[𝓝 x] kernel (c - d) := Germ.coe_eq.mp hz.symm
  have ha : AnalyticOnNhd ℂ (kernel (c - d)) (ball 0 1) :=
    fun _ hz ↦ kernel_analytic _ (by simpa [mem_ball] using hz)
  have heq := (show AnalyticOnNhd ℂ (0 : ℂ → ℂ) (ball 0 1) from
    fun _ _ ↦ analyticAt_const).eqOn_of_preconnected_of_eventuallyEq ha
      (convex_ball 0 1).isPreconnected (by simpa [mem_ball]) hg
  have hh : dft.symm (c - d) = 0 := funext fun j ↦
    residue_eq_of_continuous j heq continuousAt_const
  rw [map_sub, sub_eq_zero] at hh
  exact dft.symm.injective hh

theorem projective_iff (c : ZMod N → ℂ) (hx : ‖x‖ < 1) (j : ZMod N) (r : ℂ) :
    germ N x (twist c j) = r • germ N x c ↔
      ∀ n, c n ≠ 0 → stdAddChar (n * j) = r := by
  rw [← _root_.map_smul, (germ_injective N hx).eq_iff]
  constructor
  · intro h n hn
    exact mul_right_cancel₀ hn (congrFun h n)
  · intro h
    funext n
    rw [twist, Pi.smul_apply, smul_eq_mul]
    by_cases hn : c n = 0
    · simp [hn]
    rw [h n hn]

private theorem unit_mul_two_torsion {j n : ZMod N} (hj : j + j = 0) (hn : IsUnit n) :
    n * j = j := by
  obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd n.val
  · have he : n * j = 0 := by
      rw [← natCast_zmod_val n, hm, Nat.cast_add, add_mul, ← mul_add, hj, mul_zero]
    rw [hn.mul_right_eq_zero.mp he, mul_zero]
  · rw [← natCast_zmod_val n, hm, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one,
      add_mul, one_mul, mul_comm (2 : ZMod N), mul_assoc, two_mul, hj, mul_zero, zero_add]

/-- The ray returns precisely on the two-torsion of the base loop group. -/
theorem character_projective (χ : DirichletCharacter ℂ N) (hx : ‖x‖ < 1)
    (j : ZMod N) (r : ℂ) :
    germ N x (twist χ j) = r • germ N x χ ↔ j + j = 0 ∧ r = stdAddChar j := by
  rw [projective_iff _ hx]
  constructor
  · intro h
    have hr : stdAddChar j = r := by simpa using h 1 (by simp)
    have hn := h (-1) (MulChar.apply_ne_zero_iff.mpr isUnit_one.neg)
    rw [neg_one_mul, ← hr, injective_stdAddChar.eq_iff] at hn
    exact ⟨(congrArg (· + j) hn.symm).trans (neg_add_cancel j), hr.symm⟩
  · rintro ⟨hj, rfl⟩ n hn
    rw [unit_mul_two_torsion hj (MulChar.apply_ne_zero_iff.mp hn)]

/-- Nonzero positions in the Taylor table, as distinct from the Fourier list. -/
def columns (c : ZMod N → ℂ) : Finset (ZMod N) := univ.filter fun n ↦ c n ≠ 0

private def embed (c : ZMod N → ℂ) : (↥(columns c) → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun d n := if h : n ∈ columns c then d ⟨n, h⟩ * c n else 0
  map_add' d e := by
    funext n
    by_cases h : n ∈ columns c <;> simp [h, add_mul]
  map_smul' r d := by
    funext n
    by_cases h : n ∈ columns c <;> simp [h, mul_assoc]

private theorem embed_inj (c : ZMod N → ℂ) : Function.Injective (embed c) := by
  intro d e h
  funext n
  have hn := n.property
  apply mul_right_cancel₀ (show c n ≠ 0 by simpa [columns] using hn)
  simpa [embed, hn] using congrFun h n.val

private theorem embed_range (c : ZMod N → ℂ) :
    LinearMap.range (embed c) = Submodule.span ℂ (Set.range (twist c)) := by
  apply le_antisymm
  · rintro _ ⟨d, rfl⟩
    let f : ZMod N → ℂ := fun n ↦ if h : n ∈ columns c then d ⟨n, h⟩ else 0
    have he : embed c d = ∑ j, ((N : ℂ)⁻¹ * dft f j) • twist c j := by
      funext n
      have hh := congrFun (dft.symm_apply_apply f) n
      rw [invDFT_apply, smul_eq_mul, mul_sum] at hh
      calc
        _ = f n * c n := by
          by_cases h : n ∈ columns c <;> simp [f, embed, h]
        _ = _ := by
          rw [← hh, sum_mul, Finset.sum_apply]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, twist, mul_comm j n]
          ring
    rw [he]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨fun n ↦ stdAddChar (n.val * j), ?_⟩
    funext n
    change (if _ : n ∈ columns c then stdAddChar (n * j) * c n else 0) = _
    by_cases h : c n = 0 <;> simp [columns, h, twist]

/-- The actual germ span counts nonzero Taylor classes. -/
theorem orbit_dimension (c : ZMod N → ℂ) (hx : ‖x‖ < 1) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun j ↦ germ N x (twist c j))) =
      (columns c).card := by
  have h := LinearMap.finrank_range_of_inj (f := (germ N x).comp (embed c))
    ((germ_injective N hx).comp (embed_inj c))
  rw [LinearMap.range_comp, embed_range, Submodule.map_span, ← Set.range_comp,
    Module.finrank_pi, Fintype.card_coe] at h
  exact h

theorem character_dimension (χ : DirichletCharacter ℂ N) (hx : ‖x‖ < 1) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun j ↦ germ N x (twist χ j))) =
      N.totient := by
  rw [orbit_dimension _ hx]
  let e : (ZMod N)ˣ ≃ ↥(columns χ) :=
    { toFun := fun a ↦ ⟨a, by simp [columns, MulChar.apply_ne_zero_iff]⟩
      invFun := fun a ↦ (show IsUnit a.val by
        simpa [columns, MulChar.apply_ne_zero_iff] using a.property).unit
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, card_units_eq_totient]

end

end TDCSG.Continuation.ThermalCover

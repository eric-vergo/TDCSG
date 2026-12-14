/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.InfiniteErasureBasic

/-!
# Isometric decoding after losing a known register

Index the surviving tuples by their original positions. A decoder sees these
positions and their labels, while the erased label remains in the environment.
The output index `some j` denotes logical label `j`, and `none` denotes failure.
-/

@[expose] public noncomputable section

open scoped lp InnerProductSpace

namespace TDCSG.InfiniteErasure

variable {N : ℕ} {Label H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The tuple available when the register at position `i` is lost. -/
abbrev Survivors (i : Fin N) (Label : Type*) := {k : Fin N // k ≠ i} → Label

/-- The isometry can depend on the erased position and has no access to its label. -/
abbrev Decoder (N : ℕ) (Label H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (i : Fin N) → ℓ²(Survivors i Label, ℂ) →ₗᵢ[ℂ] ℓ²(Option ℕ, H)

namespace Decoder

variable {ι E : Type*} [NormedAddCommGroup E]

theorem hasSum_sq (w : ℓ²(ι, E)) : HasSum (fun a ↦ ‖w a‖ ^ 2) (‖w‖ ^ 2) := by
  simpa using lp.hasSum_norm (by simp) w

theorem mem_two {f : ι → E} (h : Summable fun i ↦ ‖f i‖ ^ 2) : Memℓp f 2 := by
  apply (memℓp_gen_iff (by simp : 0 < (2 : ENNReal).toReal)).mpr
  simpa using h

/-- Put the erased label back in its position, keeping all survivor labels. -/
def insert (i : Fin N) (a : Label) (y : Survivors i Label) (k : Fin N) : Label :=
  if h : k = i then a else y ⟨k, h⟩

@[simp] theorem insert_self (i : Fin N) (a : Label) (y : Survivors i Label) :
    insert i a y i = a := by simp [insert]

/-- Each erased label determines a distinct fibre of physical basis tuples. -/
def fiberEquiv (i : Fin N) (a : Label) :
    Survivors i Label ≃ {x : Fin N → Label // x i = a} where
  toFun y := ⟨insert i a y, insert_self ..⟩
  invFun x k := x.val k
  left_inv y := by funext k; simp [insert, k.property]
  right_inv x := by
    ext k
    by_cases hk : k = i
    · simp [hk, x.property]
    · simp [insert, hk]

theorem insert_injective (i : Fin N) (a : Label) : Function.Injective (insert i a) :=
  Subtype.val_injective.comp (fiberEquiv i a).injective

/-- Conditional amplitudes on the survivors for a given lost label. -/
def slice (i : Fin N) (a : Label) :
    ℓ²(Fin N → Label, ℂ) →ₗ[ℂ] ℓ²(Survivors i Label, ℂ) where
  toFun f := ⟨fun y ↦ f (insert i a y),
    mem_two ((hasSum_sq f).summable.comp_injective (insert_injective i a))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem slice_apply (i : Fin N) (a : Label) (f : ℓ²(Fin N → Label, ℂ))
    (y : Survivors i Label) : slice i a f y = f (insert i a y) := rfl

theorem norm_slice_sq (i : Fin N) (a : Label) (f : ℓ²(Fin N → Label, ℂ)) :
    ‖slice i a f‖ ^ 2 = ∑' x : {x : Fin N → Label // x i = a}, ‖f x.val‖ ^ 2 := by
  rw [← (hasSum_sq (slice i a f)).tsum_eq]
  exact (fiberEquiv i a).tsum_eq (fun x ↦ ‖f x.val‖ ^ 2)

theorem hasSum_norm_slice_sq (i : Fin N) (f : ℓ²(Fin N → Label, ℂ)) :
    HasSum (fun a ↦ ‖slice i a f‖ ^ 2) (‖f‖ ^ 2) := by
  let e := Equiv.sigmaFiberEquiv (fun x : Fin N → Label ↦ x i)
  have hs := (hasSum_sq f).summable.comp_injective e.injective
  have ht := (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mp hs
  simp_rw [norm_slice_sq]
  apply ht.2.hasSum_iff.mpr
  refine hs.tsum_sigma.symm.trans ?_
  rw [← (hasSum_sq f).tsum_eq]
  exact e.tsum_eq (fun x ↦ ‖f x‖ ^ 2)

variable (D : Decoder N Label H)

/-- The coherent output retains the lost label in an inaccessible register.
Exactly the same isometry acts on every slice for the given position. -/
def decode (D : Decoder N Label H) (i : Fin N) :
    ℓ²(Fin N → Label, ℂ) →ₗᵢ[ℂ] ℓ²(Label, ℓ²(Option ℕ, H)) where
  toFun f := ⟨fun a ↦ D i (slice i a f), mem_two (by
    simpa only [LinearIsometry.norm_map] using (hasSum_norm_slice_sq i f).summable)⟩
  map_add' f g := lp.ext (by
    funext a
    change D i (slice i a (f + g)) = D i (slice i a f) + D i (slice i a g)
    rw [map_add, map_add])
  map_smul' c f := lp.ext (by
    funext a
    change D i (slice i a (c • f)) = c • D i (slice i a f)
    rw [map_smul, map_smul])
  norm_map' f := by
    let z : ℓ²(Label, ℓ²(Option ℕ, H)) :=
      ⟨fun a ↦ D i (slice i a f), mem_two (by
        simpa only [LinearIsometry.norm_map] using (hasSum_norm_slice_sq i f).summable)⟩
    have he : ‖z‖ ^ 2 = ‖f‖ ^ 2 := (hasSum_sq z).unique (by
      change HasSum (fun a ↦ ‖D i (slice i a f)‖ ^ 2) _
      simpa only [LinearIsometry.norm_map] using hasSum_norm_slice_sq i f)
    exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg f)).mp he

@[simp] theorem decode_apply (i : Fin N) (f : ℓ²(Fin N → Label, ℂ)) (a : Label) :
    decode D i f a = D i (slice i a f) := rfl

/-- Taking one coordinate of the output register is a contraction. -/
def select (k : Option ℕ) : ℓ²(Label, ℓ²(Option ℕ, H)) →ₗ[ℂ] ℓ²(Label, H) where
  toFun z := ⟨fun a ↦ z a k, mem_two (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun a ↦ pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by simp) (z a) k) 2)
    (hasSum_sq z).summable)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The environment amplitude when the output label agrees with the input. -/
def amplitude (D : Decoder N Label H) (e : ℕ → ℓ²(Fin N → Label, ℂ)) (i : Fin N) (j : ℕ) :
    ℓ²(Label, H) :=
  select (some j) (decode D i (e j))

theorem amplitude_apply (e : ℕ → ℓ²(Fin N → Label, ℂ)) (i : Fin N) (j : ℕ) (a : Label) :
    amplitude D e i j a = D i (slice i a (e j)) (some j) := rfl

/-- Each physical isometric decoder satisfies the fibre estimate. -/
theorem fiberBound (e : ℕ → ℓ²(Fin N → Label, ℂ)) : FiberBound e (amplitude D e) := by
  intro i j a
  rw [amplitude_apply, ← norm_slice_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) ((lp.norm_apply_le_norm (by simp) _ _).trans_eq
    ((D i).norm_map _)) 2

end Decoder
end TDCSG.InfiniteErasure

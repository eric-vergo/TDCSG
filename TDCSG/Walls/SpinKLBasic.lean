/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Family.SpinKernel
public import TDCSG.Walls.DiskExcitation
import TDCSG.DiskUnion

/-!
# Spin errors on a discrete site register

We retain the first line in each moving frame. Every spin lift acts on the
site Hilbert space by a permutation weighted by unit phases. The relative
errors form the same group action. A common syndrome and a common disk-test
signature suffice for point kets to satisfy the full Knill–Laflamme equations.
-/

public noncomputable section

open scoped lp InnerProductSpace
open Set TDCSG.Family TDCSG.Supercritical TDCSG.InfiniteErasure
  TDCSG.InfiniteErasure.SingleExcitation

namespace TDCSG.SpinKL

/-- One site register with counting measure on the plane. -/
abbrev Site := ℓ²(ℂ, ℂ)

variable {n : ℕ} {r : ℝ} {ι : Type*} {A : Set ℂ} {C : ι → Site}

/-- No logical basis vector has any amplitude outside the allowed sites. -/
@[expose] def Supported (A : Set ℂ) (C : ι → Site) : Prop := ∀ i x, x ∉ A → C i x = 0

theorem supported_ket {f : ι ↪ ℂ} (hf : range f ⊆ A) :
    Supported A (fun i ↦ ket (f i)) := by
  intro i x hx
  exact ket_ne fun he ↦ hx (he.symm ▸ hf (mem_range_self i))

variable (hn : n ≠ 0) (hr : 0 < r)

include hr in
private theorem fst_mem (G : spinLiftGroup n r) : G.val.1 ∈ GG n n r r := by
  have h := Subgroup.mem_map_of_mem (MonoidHom.fst (Equiv.Perm ℂ) (Equiv.Perm SpinBundle))
    G.property
  rwa [map_spinLiftGroup_fst n hr.le] at h

include hn hr in
private theorem step_sum (G : spinLiftGroup n r) (v : Site) :
    HasSum (fun y ↦ ‖spinLiftPhase G.val (G.val.1.symm y) * v (G.val.1.symm y)‖ ^ 2)
      (‖v‖ ^ 2) := by
  have hp (x : ℂ) : ‖spinLiftPhase G.val x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (spinLiftPhase_pow hn hr G.property x)
      (Nat.mul_ne_zero two_ne_zero hn)
  apply G.val.1.hasSum_iff.mp
  simpa only [Function.comp_def, Equiv.symm_apply_apply, norm_mul, hp, one_mul] using
    Decoder.hasSum_sq v

private def step (G : spinLiftGroup n r) (v : Site) : Site :=
  ⟨fun y ↦ spinLiftPhase G.val (G.val.1.symm y) * v (G.val.1.symm y),
    Decoder.mem_two (step_sum hn hr G v).summable⟩

private theorem step_image (G : spinLiftGroup n r) (v : Site) (x : ℂ) :
    step hn hr G v (G.val.1 x) = spinLiftPhase G.val x * v x := by
  simp [step]

private theorem step_one (v : Site) : step hn hr 1 v = v := by
  apply lp.ext
  funext x
  simpa only [Subgroup.coe_one, Prod.fst_one, Equiv.Perm.one_apply, spinLiftPhase_one, one_mul]
    using step_image hn hr 1 v x

private theorem step_mul (G H : spinLiftGroup n r) (v : Site) :
    step hn hr (G * H) v = step hn hr G (step hn hr H v) := by
  apply lp.ext
  funext y
  obtain ⟨x, rfl⟩ := (G * H).val.1.surjective y
  rw [step_image, Subgroup.coe_mul, spinLiftPhase_mul hn hr G.property H.property,
    Prod.fst_mul, Equiv.Perm.mul_apply, step_image, step_image, mul_assoc]

/-- The unitary of an unknown lift on the first moving-frame line. -/
def error (G : spinLiftGroup n r) : Site ≃ₗᵢ[ℂ] Site where
  toFun := step hn hr G
  invFun := step hn hr G⁻¹
  left_inv v := by rw [← step_mul, inv_mul_cancel, step_one]
  right_inv v := by rw [← step_mul, mul_inv_cancel, step_one]
  map_add' v w := by
    apply lp.ext
    funext y
    obtain ⟨x, rfl⟩ := G.val.1.surjective y
    simp only [lp.coeFn_add, Pi.add_apply, step_image, mul_add]
  map_smul' c v := by
    apply lp.ext
    funext y
    obtain ⟨x, rfl⟩ := G.val.1.surjective y
    simp only [lp.coeFn_smul, Pi.smul_apply, step_image, RingHom.id_apply, smul_eq_mul,
      mul_left_comm]
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((Decoder.hasSum_sq (step hn hr G v)).unique (step_sum hn hr G v))

theorem error_image (G : spinLiftGroup n r) (v : Site) (x : ℂ) :
    error hn hr G v (G.val.1 x) = spinLiftPhase G.val x * v x :=
  step_image hn hr G v x

@[simp] theorem error_one (v : Site) : error hn hr 1 v = v := step_one hn hr v

theorem error_mul (G H : spinLiftGroup n r) (v : Site) :
    error hn hr (G * H) v = error hn hr G (error hn hr H v) :=
  step_mul hn hr G H v

theorem error_ket (G : spinLiftGroup n r) (x : ℂ) :
    error hn hr G (ket x) = spinLiftPhase G.val x • ket (G.val.1 x) := by
  apply lp.ext
  funext y
  obtain ⟨z, rfl⟩ := G.val.1.surjective y
  rw [error_image, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hz : z = x
  · rw [hz, ket_self, ket_self]
  · rw [ket_ne hz, ket_ne (G.val.1.injective.ne hz), mul_zero, mul_zero]

theorem Supported.error_closedUnion (hs : Supported (closedUnion r) C) (G : spinLiftGroup n r) :
    Supported (closedUnion r) (fun i ↦ error hn hr G (C i)) := by
  intro i x hx
  have h := error_image hn hr G (C i) x
  rwa [apply_eq_of_notMem_diskUnion (fst_mem hr G) hx, hs i x hx, mul_zero] at h

/-- Relative errors give precisely the same family of unitaries. -/
theorem inner_error_error (G H : spinLiftGroup n r) (v w : Site) :
    ⟪error hn hr G v, error hn hr H w⟫_ℂ = ⟪v, error hn hr (G⁻¹ * H) w⟫_ℂ := by
  have h := (error hn hr G).inner_map_map v (error hn hr (G⁻¹ * H) w)
  rwa [← error_mul, mul_inv_cancel_left] at h

/-- Scalar compression on every pair of orthonormal logical basis vectors, for
every relative spin error. There is no word budget, erasure or extra register. -/
@[expose] def KL (C : ι → Site) : Prop :=
  Orthonormal ℂ C ∧ ∀ G : spinLiftGroup n r, ∃ z : ℂ, ∀ i j,
    ⟪C i, error hn hr G (C j)⟫_ℂ = z * ⟪C i, C j⟫_ℂ

theorem kl_iff_pairwise : KL hn hr C ↔ Orthonormal ℂ C ∧
    ∀ G H : spinLiftGroup n r, ∃ z : ℂ, ∀ i j,
      ⟪error hn hr G (C i), error hn hr H (C j)⟫_ℂ = z * ⟪C i, C j⟫_ℂ := by
  simp only [inner_error_error]
  exact and_congr_right' ⟨fun h G H ↦ h (G⁻¹ * H), fun h G ↦ by simpa using h 1 G⟩

include hn hr in
/-- All lifts have label-independent phases on any single signature class. -/
theorem phase_eq_of_signature (G : spinLiftGroup n r) {p q : ℂ}
    (h : diskTestSignature n r p = diskTestSignature n r q) :
    spinLiftPhase G.val p = spinLiftPhase G.val q := by
  obtain ⟨_, ht⟩ := exists_diskTests_spinLiftPhase hn hr G.property q
  exact (ht p (fun _ _ ↦ by rw [h])).1

/-- An arbitrary point alphabet works whenever both the syndrome and the
disk-test signature are common to all labels. -/
theorem kl_ket {f : ι ↪ ℂ} (hs : SyndromeSet n n r (range f))
    (he : ∀ i j, diskTestSignature n r (f i) = diskTestSignature n r (f j)) :
    KL hn hr (fun i ↦ ket (f i)) := by
  classical
  refine ⟨DiskExcitation.ket_orthonormal _ f.injective, fun G ↦ ?_⟩
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, fun i ↦ isEmptyElim i⟩
  | inr h =>
    obtain ⟨a⟩ := h
    refine ⟨if f a = G.val.1 (f a) then spinLiftPhase G.val (f a) else 0, fun i j ↦ ?_⟩
    have hc : f i = G.val.1 (f j) ↔ i = j ∧ f a = G.val.1 (f a) := by
      simpa only [Subgroup.coe_one, Equiv.Perm.one_apply, f.injective.eq_iff] using
        hs 1 ⟨_, fst_mem hr G⟩ _ (mem_range_self i) _ (mem_range_self j) _ (mem_range_self a)
    rw [error_ket, inner_smul_right, inner_ket, inner_ket, phase_eq_of_signature hn hr G (he j a)]
    rw [if_congr hc rfl rfl, if_congr f.injective.eq_iff rfl rfl]
    by_cases hij : i = j
    · simp only [hij, true_and, ↓reduceIte, mul_one]
      split <;> simp
    · simp [hij]

end TDCSG.SpinKL

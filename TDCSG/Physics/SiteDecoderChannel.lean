/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SiteDecoderGram
import Mathlib.LinearAlgebra.Center

/-! # Coherent leakage, purity and recovery of matrix entries -/

@[expose] public noncomputable section

open scoped InnerProductSpace lp ComplexConjugate

namespace TDCSG.Physics.SiteDecoder

variable {K H L ι η : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The receiver has space `H`. The environment keeps the branch index. -/
def Channel (V : ι → K →L[ℂ] H) : Prop :=
  ∀ x y, HasSum (fun b ↦ ⟪V b x, V b y⟫_ℂ) ⟪x, y⟫_ℂ

theorem channel_iff_isometry (V : ι → K →L[ℂ] H) :
    Channel V ↔ ∃ W : K →ₗᵢ[ℂ] ℓ²(ι, H), ∀ x b, W x b = V b x := by
  constructor
  · intro h
    have hm (x : K) : Memℓp (fun b ↦ V b x) 2 := by
      apply (memℓp_gen_iff (by simp : 0 < (2 : ENNReal).toReal)).mpr
      have hs := h x x
      simp only [inner_self_eq_norm_sq_to_K] at hs
      simpa using (Complex.hasSum_ofReal.mp (by simpa using hs :
        HasSum (fun b ↦ ((‖V b x‖ ^ 2 : ℝ) : ℂ)) ((‖x‖ ^ 2 : ℝ) : ℂ))).summable
    let W : K →ₗ[ℂ] ℓ²(ι, H) :=
      { toFun x := ⟨fun b ↦ V b x, hm x⟩
        map_add' x y := lp.ext (funext fun b ↦ map_add (V b) x y)
        map_smul' a x := lp.ext (funext fun b ↦ map_smul (V b) a x) }
    exact ⟨W.isometryOfInner (fun x y ↦ (h x y).tsum_eq), fun _ _ ↦ rfl⟩
  · rintro ⟨W, hW⟩ x y
    simpa only [hW, W.inner_map_map] using lp.hasSum_inner (𝕜 := ℂ) (W x) (W y)

/-- Pure-state recovery with arbitrary residual and syndrome spaces. There is
no failure component, and each syndrome returns a vector on the input ray.
The scalar is allowed to depend on the input in this definition. -/
def Restores (V : ι → K →L[ℂ] H) (D : H →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, K))) : Prop :=
  ∀ b x, (D (V b x)).fst = 0 ∧ ∀ j, ∃ a : ℂ, (D (V b x)).snd j = a • x

variable {V : ι → K →L[ℂ] H} {D : H →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, K))}

/-- Linearity removes the apparent dependence on the unknown logical input. -/
theorem Restores.syndrome (h : Restores V D) (b : ι) (j : η) :
    ∃ a : ℂ, ∀ x, (D (V b x)).snd j = a • x := by
  let f : K →ₗ[ℂ] K := (lp.evalₗ _ 2 j).comp
    ((WithLp.sndₗ 2 ℂ _ _).comp (D.toLinearMap.comp (V b).toLinearMap))
  obtain ⟨a, ha⟩ := f.exists_eq_smul_id_of_forall_notLinearIndependent fun x ↦ by
    by_cases hx : x = 0
    · simp [hx, linearIndependent_fin2]
    obtain ⟨a, ha⟩ := (h b x).2 j
    exact fun hi ↦ (LinearIndependent.pair_iff' hx).mp hi a ha.symm
  exact ⟨a, fun x ↦ show f x = _ by rw [ha]; rfl⟩

/-- Every matrix entry of the complementary channel is scalar on the code.
The decoder can have an arbitrary syndrome, including overlapping flags. -/
theorem Restores.scalar (h : Restores V D) (b c : ι) :
    ∃ q : ℂ, ∀ x y, ⟪V b x, V c y⟫_ℂ = q * ⟪x, y⟫_ℂ := by
  choose a ha using h.syndrome
  refine ⟨∑' j, conj (a b j) * a c j, fun x y ↦ ?_⟩
  rw [← D.inner_map_map]
  change ⟪(D (V b x)).fst, (D (V c y)).fst⟫_ℂ +
    ⟪(D (V b x)).snd, (D (V c y)).snd⟫_ℂ = _
  rw [(h b x).1, inner_zero_left, zero_add, lp.inner_eq_tsum, ← tsum_mul_right]
  exact tsum_congr fun j ↦ by rw [ha, ha, inner_smul_left, inner_smul_right, mul_assoc]

/-- Sum all syndrome entries for one environment index. -/
theorem Restores.branch_matrix (h : Restores V D) (b : ι) (x y u v : K) :
    HasSum (fun j ↦ ⟪u, (D (V b x)).snd j⟫_ℂ * ⟪(D (V b y)).snd j, v⟫_ℂ)
      (⟪V b u, V b x⟫_ℂ * ⟪y, v⟫_ℂ) := by
  rw [← D.inner_map_map]
  change HasSum _ ((⟪(D (V b u)).fst, (D (V b x)).fst⟫_ℂ +
    ⟪(D (V b u)).snd, (D (V b x)).snd⟫_ℂ) * _)
  rw [(h b u).1, inner_zero_left, zero_add]
  have hs := lp.hasSum_inner (𝕜 := ℂ) (D (V b u)).snd (D (V b x)).snd
  refine (hs.mul_right ⟪y, v⟫_ℂ).congr_fun fun j ↦ ?_
  obtain ⟨a, ha⟩ := h.syndrome b j
  simp only [ha, inner_smul_left, inner_smul_right]
  ring

/-- Trace out both the lost index and the decoder syndrome. All entries of
every `|x⟩⟨y|` return, including coherences between different logical vectors. -/
theorem Restores.matrix (h : Restores V D) (hc : Channel V) (x y u v : K) :
    HasSum (fun b ↦ ∑' j, ⟪u, (D (V b x)).snd j⟫_ℂ * ⟪(D (V b y)).snd j, v⟫_ℂ)
      (⟪u, x⟫_ℂ * ⟪y, v⟫_ℂ) :=
  ((hc u x).mul_right _).congr_fun fun b ↦ (h.branch_matrix b x y u v).tsum_eq

theorem CorrectsFamily.restores [DecidableEq ι] {p : ι → ℝ} (h : CorrectsFamily V p) :
    ∃ D : H →ₗᵢ[ℂ] WithLp 2 (H × ℓ²(ι, K)), Restores V D := by
  obtain ⟨D, hd⟩ := h
  refine ⟨D, fun b x ↦ ?_⟩
  rw [hd]
  refine ⟨rfl, fun j ↦ ?_⟩
  change ∃ a : ℂ, (lp.single 2 b (Real.sqrt (p b) • x) : ℓ²(ι, K)) j = a • x
  rw [lp.single_apply, Pi.single_apply]
  split
  · exact ⟨↑(Real.sqrt (p b)), by simp⟩
  · exact ⟨0, by simp⟩

variable [CompleteSpace H] [CompleteSpace K]

/-- Normalization suffices to use the discrete Gram
construction as a channel, including on an infinite index set. -/
theorem CorrectsFamily.channel [DecidableEq ι] {p : ι → ℝ} (h : CorrectsFamily V p)
    (hp : ∀ b, 0 ≤ p b) (hs : HasSum p 1) : Channel V := by
  intro x y
  simpa only [(correctsFamily_iff V p hp).mp h, ite_true, Complex.ofReal_one, one_mul]
    using (Complex.hasSum_ofReal.mpr hs).mul_right ⟪x, y⟫_ℂ

theorem Corrects.family {A : Bool → K →L[ℂ] H} {p : Bool → ℝ} (h : Corrects A p)
    (hp : ∀ b, 0 ≤ p b) : CorrectsFamily A p :=
  (correctsFamily_iff A p hp).mpr ((corrects_iff A p hp).mp h)

end TDCSG.Physics.SiteDecoder

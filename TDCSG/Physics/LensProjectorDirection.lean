/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SectorBound

/-! # One logical basis for all confidence thresholds -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open TDCSG.Physics.DiffuseWindow (Space)
open TDCSG.Physics.SectorBound (density)
open scoped InnerProductSpace ComplexConjugate

namespace TDCSG.Physics.LensProjector

local notation "Q" => EuclideanSpace ℂ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℂ

private def amp (v : Q) (z : ℂ × ℂ) : ℂ := v 0 * z.1 + v 1 * z.2

private theorem direction {z : ℂ × ℂ} (hz : z ≠ 0) :
    ∃ v w : Q, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = 0 ∧ amp v z ≠ 0 ∧ amp w z = 0 := by
  let u : Q := !₂[conj z.1, conj z.2]
  let t : Q := !₂[-z.2, z.1]
  have hu : u ≠ 0 := by
    intro he
    have h (k : Fin 2) := congrArg (fun v : Q ↦ v k) he
    exact hz (Prod.ext (by simpa [u] using h 0) (by simpa [u] using h 1))
  have ht : t ≠ 0 := by
    intro he
    have h (k : Fin 2) := congrArg (fun v : Q ↦ v k) he
    exact hz (Prod.ext (by simpa [t] using h 1) (by simpa [t] using h 0))
  have he (v : Q) : amp v z = ⟪u, v⟫_ℂ := by
    simp [u, amp, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have ho : ⟪u, t⟫_ℂ = 0 := by
    rw [← he]
    simp [amp, t, mul_comm]
  refine ⟨(‖u‖ : ℂ)⁻¹ • u, (‖t‖ : ℂ)⁻¹ • t, norm_smul_inv_norm hu,
    norm_smul_inv_norm ht, ?_, ?_, ?_⟩
  · rw [inner_smul_left, inner_smul_right, ho, mul_zero, mul_zero]
  · rw [he, inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)))
      (inner_self_ne_zero.mpr hu)
  · rw [he, inner_smul_right, ho, mul_zero]

private theorem support_direction {g : ℂ → ℂ × ℂ} (hg : AEMeasurable g volume)
    (hn : ¬ g =ᵐ[volume] 0) :
    ∃ v w : Q, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = 0 ∧ ∀ ε > (0 : ℝ),
      ¬ ∀ᵐ x ∂volume, ε * ‖amp v (g x)‖ ^ 2 ≤ ‖amp w (g x)‖ ^ 2 := by
  have hs : ∀ᵐ x ∂volume, g x ∈ (volume.map g).support :=
    ae_of_ae_map hg (p := fun z ↦ z ∈ (volume.map g).support) Measure.support_mem_ae
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ (volume.map g).support, z ≠ 0 := by
    by_contra! h
    exact hn (hs.mono fun x hx ↦ h _ hx)
  obtain ⟨v, w, hv, hw, ho, h₁, h₂⟩ := direction hz'
  refine ⟨v, w, hv, hw, ho, fun ε hε he ↦ ?_⟩
  let U := {a | ‖amp w a‖ ^ 2 < ε * ‖amp v a‖ ^ 2}
  have hc : IsOpen U := isOpen_lt (by unfold amp; fun_prop) (by unfold amp; fun_prop)
  have hu : z ∈ U := by
    simp only [U, mem_ofPred, h₂, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact mul_pos hε (pow_pos (norm_pos_iff.mpr h₁) _)
  have hp := (Measure.mem_support_iff_forall z).mp hz U (hc.mem_nhds hu)
  rw [Measure.map_apply_of_aemeasurable hg hc.measurableSet] at hp
  exact hp.ne' (measure_eq_zero_iff_ae_notMem.mpr (he.mono fun x hx ↦ hx.not_gt))

variable {ι : Type} [Fintype ι] (V : Q →ₗᵢ[ℂ] Space ι)

private def row (i : ι) (x : ℂ) : ℂ × ℂ := (V (e 0) i x, V (e 1) i x)

private theorem amp_ae (v : Q) (i : ι) :
    ∀ᵐ x ∂volume, V v i x = amp v (row V i x) := by
  have hu : V v i = v 0 • V (e 0) i + v 1 • V (e 1) i := by
    have h := congrArg V ((e).sum_repr v)
    simp only [EuclideanSpace.basisFun_repr, Fin.sum_univ_two, map_add, map_smul] at h
    rw [← h, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  rw [hu]
  filter_upwards [Lp.coeFn_add (v 0 • V (e 0) i) (v 1 • V (e 1) i),
    Lp.coeFn_smul (v 0) (V (e 0) i), Lp.coeFn_smul (v 1) (V (e 1) i)] with x hx h₀ h₁
  simp only [hx, Pi.add_apply, h₀, h₁, Pi.smul_apply, smul_eq_mul, amp, row]

/-- Pick a largest occupied sector and a single orthogonal logical pair.
The signed density is positive on a set of positive area at every tolerance.
The sector and basis do not depend on the tolerance. -/
theorem exists_direction (r : ι → ℝ) :
    ∃ (i : ι) (v w : Q), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = 0 ∧
      (∀ j, r i < r j → ∀ u, density (V u) j =ᵐ[volume] 0) ∧
      ∀ ε > (0 : ℝ), ¬ (fun x ↦ ε * density (V v) i x - density (V w) i x) ≤ᵐ[volume] 0 := by
  classical
  let S := Finset.univ.filter fun i ↦ ¬ row V i =ᵐ[volume] 0
  have hn : S.Nonempty := by
    by_contra h
    have he : V (e 0) = 0 := by
      refine PiLp.ext fun i ↦ Lp.ext ?_
      have hi : row V i =ᵐ[volume] 0 :=
        by_contra fun ha ↦ h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      filter_upwards [hi, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with x hx h₀
      rw [PiLp.zero_apply, h₀]
      exact congrArg Prod.fst hx
    exact (e).orthonormal.ne_zero 0 (V.injective (he.trans V.map_zero.symm))
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image r hn
  have hm : AEMeasurable (row V i) volume :=
    (Lp.aestronglyMeasurable _).aemeasurable.prodMk (Lp.aestronglyMeasurable _).aemeasurable
  obtain ⟨v, w, hv, hw, ho, hp⟩ := support_direction hm (Finset.mem_filter.mp hi).2
  refine ⟨i, v, w, hv, hw, ho, ?_, ?_⟩
  · intro j hj u
    have hz : row V j =ᵐ[volume] 0 :=
      by_contra fun ha ↦ hj.not_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
    filter_upwards [hz, amp_ae V u j] with x hx hu
    simp [density, hu, hx, amp]
  · intro ε hε he
    apply hp ε hε
    filter_upwards [amp_ae V v i, amp_ae V w i, he] with x hv' hw' hx
    simpa only [density, hv', hw', Pi.zero_apply, sub_nonpos] using hx

end TDCSG.Physics.LensProjector

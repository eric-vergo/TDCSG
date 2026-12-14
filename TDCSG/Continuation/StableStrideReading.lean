/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStrideCycle
public import TDCSG.Continuation.RationalRow
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# A single rationally weighted spectrum identifies the whole extension

Each line of every complex extension is a Dirichlet row at a possibly
smaller modulus. The least surviving image size supplies that modulus.
A rational reading identifies the row, whose restriction to the units
identifies the line, so an unordered spectrum suffices at a fixed level.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TDCSG.Continuation.StableStride

variable {N M : ℕ} [NeZero N] [NeZero M]
  {B C : ZMod N →* End ℂ (Space (ZMod N))} {D : ZMod M →* End ℂ (Space (ZMod M))}
  {q : ℚ}

theorem period_mul_dvd (a b : ZMod N) : period (a * b) ∣ period a := by
  rw [period, addOrderOf_dvd_iff_nsmul_eq_zero, stable_mul, ← smul_mul_assoc,
    period, addOrderOf_nsmul_eq_zero, zero_mul]

/-- An arbitrary extension gives Dirichlet rows, possibly with extra zero primes. -/
theorem Extends.dirichlet (h : Extends B) (χ : DirichletCharacter ℂ N) :
    ∃ d : ℕ, d ∣ N ∧ ∃ ψ : DirichletCharacter ℂ d, ∀ n : ℕ, h.eigen χ n = ψ n := by
  classical
  let S := univ.filter (fun a ↦ h.eigen χ a ≠ 0)
  have hS (a : ZMod N) : a ∈ S ↔ h.eigen χ a ≠ 0 := by simp [S]
  obtain ⟨a, ha, hmin⟩ := exists_min_image S period
    ⟨1, (hS 1).mpr (by rw [map_one]; exact one_ne_zero)⟩
  have hne := (hS _).mp ha
  have hc := (survives_iff χ a).mp (h.survives χ a hne)
  obtain ⟨hd, ψ, hψ⟩ := (χ.mem_conductorSet_iff_conductor_dvd (period_dvd a)).mpr hc
  refine ⟨period a, hd, ψ, fun n ↦ ?_⟩
  by_cases hn : IsUnit (n : ZMod (period a))
  · obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd hn.unit
    have he : (u.val.cast : ZMod (period a)) = n := by
      rw [← ZMod.unitsMap_val hd, hu, hn.unit_spec]
    have hu' : ↑u * stable a = (n : ZMod N) * stable a := by
      rw [restrict_eq, map_natCast, ZMod.castHom_apply, he]
    calc
      _ = h.eigen χ (↑u) := by
        have hv := congrArg (h.eigen χ) hu'.symm
        rwa [map_mul, map_mul, h.fixed χ a hne, mul_one, mul_one] at hv
      _ = _ := by rw [h.eigen_unit, hψ, DirichletCharacter.changeLevel_eq_cast_of_dvd, he]
  rw [MulChar.map_nonunit _ hn]
  by_contra hbad
  have hab : a * (n : ZMod N) ∈ S := (hS _).mpr (by rw [map_mul]; exact mul_ne_zero hne hbad)
  have he : period (a * (n : ZMod N)) = period a :=
    le_antisymm (Nat.le_of_dvd (addOrderOf_pos _) (period_mul_dvd _ _)) (hmin _ hab)
  have hdiv : period a ∣ period (n : ZMod N) := by
    rw [← he, mul_comm]
    exact period_mul_dvd _ _
  exact hn (by simpa only [map_natCast] using (unit_of_period (n : ZMod N) hd).mpr hdiv)

/-- One finite block normalized by its geometric tail factor. -/
def weighted (B : ZMod N →* End ℂ (Space (ZMod N))) (q : ℚ) : End ℂ (Space (ZMod N)) :=
  (1 - (q : ℂ) ^ N)⁻¹ • ∑ i ∈ range N, (q : ℂ) ^ (i + 1) • B (↑(i + 1 : ℕ))

/-- The ordinary generating value of one extended character line. -/
def Extends.reading (h : Extends B) (q : ℚ) (χ : DirichletCharacter ℂ N) :=
  ThermalCover.kernel (h.eigen χ) q

private theorem norm_cast_lt (hq : 0 < q) (hq' : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_ratCast, abs_of_pos (Rat.cast_pos.mpr hq)]
  exact_mod_cast hq'

theorem Extends.weighted_wave (h : Extends B) (hq : 0 < q) (hq' : q < 1)
    (χ : DirichletCharacter ℂ N) :
    weighted B q (wave χ) = h.reading q χ • wave χ := by
  have hn : 1 - (q : ℂ) ^ N ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hv : ‖(q : ℂ) ^ N‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (norm_cast_lt hq hq') (NeZero.ne N)
    rw [← he, norm_one] at hv
    exact lt_irrefl _ hv
  have he (n : ZMod N) : B n (wave χ) = h.eigen χ n • wave χ := h.diagonal χ n
  simp only [weighted, LinearMap.smul_apply, LinearMap.sum_apply, he, smul_smul, ← sum_smul]
  congr 1
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn, Extends.reading, ← RationalRow.period_kernel _
    (dvd_refl N) (norm_cast_lt hq hq'), RationalRow.block, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring

theorem Extends.reading_eq_iff (h : Extends B) (g : Extends D) (hq : 0 < q) (hq' : q < 1)
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    h.reading q χ = g.reading q ψ ↔ ∀ n : ℕ, h.eigen χ n = g.eigen ψ n := by
  obtain ⟨d, hd, x, hx⟩ := h.dirichlet χ
  obtain ⟨e, he, y, hy⟩ := g.dirichlet ψ
  have : NeZero d := ⟨fun h0 ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))⟩
  have : NeZero e := ⟨fun h0 ↦ NeZero.ne M (Nat.eq_zero_of_zero_dvd (h0 ▸ he))⟩
  have hz := norm_cast_lt hq hq'
  simp only [Extends.reading, ← (ThermalCover.hasSum_kernel _ hz).tsum_eq, hx, hy]
  exact RationalRow.series_eq_iff _ _ hq hq'

theorem Extends.spectrum_eq (h : Extends B) (hq : 0 < q) (hq' : q < 1) :
    spectrum ℂ (weighted B q) = Set.range (h.reading q) := by
  classical
  let := Fintype.ofFinite (MulChar (ZMod N) ℂ)
  let b := Basis.mk (wave_independent (ZMod N)) (span_wave (ZMod N)).ge
  have he : weighted B q = Matrix.toLin b b (Matrix.diagonal (h.reading q)) := by
    apply b.ext
    intro χ
    rw [(hasEigenvector_toLin_diagonal _ _ b).apply_eq_smul]
    simpa only [b, Basis.mk_apply] using h.weighted_wave hq hq' χ
  ext z
  rw [he, ← End.hasEigenvalue_iff_mem_spectrum, hasEigenvalue_toLin_diagonal_iff]
  rfl

theorem Extends.label_eq (h : Extends B) (g : Extends C) (hq : 0 < q) (hq' : q < 1)
    {χ ψ : DirichletCharacter ℂ N} (he : h.reading q χ = g.reading q ψ) : χ = ψ := by
  apply MulChar.ext
  intro u
  have hv := (h.reading_eq_iff g hq hq' χ ψ).mp he u.val.val
  rwa [ZMod.natCast_zmod_val, h.eigen_unit, g.eigen_unit] at hv

/-- Simple spectrum, including the dyadic setting. -/
theorem Extends.reading_injective (h : Extends B) (hq : 0 < q) (hq' : q < 1) :
    Function.Injective (h.reading q) := fun _ _ ↦ h.label_eq h hq hq'

/-- Even inclusion of the unordered spectra forces equality at a known modulus. -/
theorem spectrum_recovery (h : Extends B) (g : Extends C) (hq : 0 < q) (hq' : q < 1)
    (he : spectrum ℂ (weighted B q) ⊆ spectrum ℂ (weighted C q)) : B = C := by
  rw [h.spectrum_eq hq hq', g.spectrum_eq hq hq'] at he
  apply MonoidHom.ext
  intro n
  apply LinearMap.ext_on_range (span_wave (ZMod N))
  intro χ
  obtain ⟨ψ, hψ⟩ := he (Set.mem_range_self χ)
  obtain rfl := g.label_eq h hq hq' hψ
  have hv := (g.reading_eq_iff h hq hq' _ _).mp hψ n.val
  rw [ZMod.natCast_zmod_val] at hv
  rw [h.diagonal, g.diagonal]
  exact congrArg (· • wave ψ) hv.symm

end TDCSG.Continuation.StableStride

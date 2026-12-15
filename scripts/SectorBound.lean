/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream controls for separated area capacity -/

set_option autoImplicit false

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise Topology

namespace TDCSG.Physics.SectorBound.Controls

open DiffuseWindow (Code Space conv pair site)
open TDCSG.Five TDCSG.Five.Label TDCSG.Walls.OrbitMeter

local notation "R" => criticalRadius 5

/-- Three logical letters cannot use just two sectors under the compact
separation hypothesis, even if privacy is given only on the lattice. -/
theorem three_letters_two_sectors {r s : ℝ} (hr : R < r) (hs : R < s)
    (V : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] Space Bool)
    (hcompact : ∀ k i, IsCompact (essentialSupport (density (V (EuclideanSpace.basisFun _ ℂ k)) i)))
    (hsep : ∀ k l, k ≠ l → ∀ i : Bool,
      Disjoint (essentialSupport (density (V (EuclideanSpace.basisFun _ ℂ k)) i))
        (essentialSupport (density (V (EuclideanSpace.basisFun _ ℂ l)) i)))
    (hread : ∀ k l (a : Label), weight a = 0 →
      ⟪V (EuclideanSpace.basisFun _ ℂ k),
        site (pair r s) (2 * proj a) (V (EuclideanSpace.basisFun _ ℂ k))⟫_ℂ =
      ⟪V (EuclideanSpace.basisFun _ ℂ l),
        site (pair r s) (2 * proj a) (V (EuclideanSpace.basisFun _ ℂ l))⟫_ℂ) : False := by
  have h := card_le_of_lattice (r := pair r s) (fun i ↦ by cases i <;> simp [pair, hr, hs])
    V hcompact hsep hread
  simp at h

/-- The bound is attained by three actual distinct radii and the original
Hilbert-space encoder. -/
theorem three_radii :
    ∃ C : Code (fun i : Fin 3 ↦ R + 1 + i.val),
      (∀ k i, IsCompact (essentialSupport (density (C.state k) i))) ∧
      (∀ k l, k ≠ l → ∀ i, Disjoint (essentialSupport (density (C.state k) i))
        (essentialSupport (density (C.state l) i))) ∧
      ∀ z x y,
        ⟪C.encoder x, site (fun i : Fin 3 ↦ R + 1 + i.val) z (C.encoder y)⟫_ℂ =
          (C.profile z : ℂ) * ⟪x, y⟫_ℂ := by
  obtain ⟨C, hc, hs, -⟩ := exists_sharp (n := 3) (by decide) (fun i ↦ R + 1 + i.val)
    (fun i ↦ by
      have : 0 ≤ (i.val : ℝ) := by positivity
      linarith)
    (fun i j hij ↦ Fin.ext (by exact_mod_cast add_left_cancel hij))
  exact ⟨C, hc, hs, C.compress⟩

/-- Closed compact windows may contain isolated points of zero area.
Such points contribute nothing to the occupation profile. -/
theorem null_window (f : ℂ → ℝ) :
    let w := ({0} : Set ℂ).indicator (fun _ ↦ (1 : ℝ))
    IsCompact ({0} : Set ℂ) ∧ essentialSupport w = ∅ ∧ conv f w = 0 := by
  classical
  dsimp
  have h : ({0} : Set ℂ).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume] 0 := by
    filter_upwards [Measure.ae_ne (volume : Measure ℂ) (0 : ℂ)] with x hx
    simp [hx]
  refine ⟨isCompact_singleton, ?_, funext fun z ↦ ?_⟩
  · rw [essentialSupport_congr h]
    simp [essentialSupport]
  · rw [conv, convolution_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume z).ae h] with x hx
    rw [hx]
    simp

/-- An arbitrary compact planar window enters through the support of its
restricted area measure. No geometric regularity of its boundary is required. -/
theorem compact_window {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ}
    (hf : Integrable f volume) (hf₀ : 0 ≤ f) (hcf : IsCompact (essentialSupport f)) :
    tsupport (conv f (K.indicator fun _ ↦ 1)) =
      essentialSupport f + (volume.restrict K).support := by
  classical
  let w : ℂ → ℝ := K.indicator fun _ ↦ 1
  have hw : Integrable w volume := (integrable_indicator_iff hK.isClosed.measurableSet).mpr
    (integrableOn_const hK.measure_lt_top.ne)
  have hsw : support w = K := by ext x; by_cases h : x ∈ K <;> simp [w, h]
  have he : essentialSupport w = (volume.restrict K).support := by rw [essentialSupport, hsw]
  have hcw : IsCompact (essentialSupport w) := by
    refine hK.of_isClosed_subset (isClosed_essentialSupport _) ?_
    simpa only [tsupport, hsw, hK.isClosed.closure_eq] using essentialSupport_subset_tsupport w
  rw [← he]
  exact tsupport_conv hf hw hf₀ (fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun x ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x) hcf hcw

private def cap (c x : ℂ) : ℝ := max 0 (1 - dist x c)

private theorem support_cap (c : ℂ) : support (cap c) = ball c 1 := by
  ext x
  simp [cap, mem_support, mem_ball, not_le]

private theorem essentialSupport_cap (c : ℂ) : essentialSupport (cap c) = closedBall c 1 := by
  have hsub : ball c 1 ⊆ essentialSupport (cap c) := by
    have h := Measure.interior_inter_support (μ := (volume : Measure ℂ))
      (s := support (cap c))
    rw [support_cap, isOpen_ball.interior_eq, Measure.support_eq_univ, inter_univ] at h
    simpa only [essentialSupport, support_cap] using h
  apply le_antisymm
  · exact (essentialSupport_subset_tsupport _).trans (by
      rw [tsupport, support_cap, closure_ball _ one_ne_zero])
  · rw [← closure_ball _ one_ne_zero]
    exact closure_minimal hsub (isClosed_essentialSupport _)

/-- Tangent disks give compact densities with pointwise vanishing product
and an intersection in their closed essential supports. -/
theorem touching_is_not_separated :
    (∀ x, cap 1 x * cap (-1) x = 0) ∧
    IsCompact (essentialSupport (cap 1)) ∧ IsCompact (essentialSupport (cap (-1))) ∧
    ¬ Disjoint (essentialSupport (cap 1)) (essentialSupport (cap (-1))) := by
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp (show cap 1 x * cap (-1) x ≠ 0 from h)
    have hp : x ∈ ball (1 : ℂ) 1 := support_cap _ ▸ (show x ∈ support (cap 1) from h₁)
    have hm : x ∈ ball (-1 : ℂ) 1 := support_cap _ ▸ (show x ∈ support (cap (-1)) from h₂)
    have hdist : dist (1 : ℂ) (-1) = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real]
      norm_num
    have htriangle := dist_triangle (1 : ℂ) x (-1)
    rw [hdist, dist_comm (1 : ℂ) x] at htriangle
    exact (not_lt_of_ge htriangle) (by linarith [mem_ball.mp hp, mem_ball.mp hm])
  · rw [essentialSupport_cap]; exact isCompact_closedBall _ _
  · rw [essentialSupport_cap]; exact isCompact_closedBall _ _
  · rw [essentialSupport_cap, essentialSupport_cap]
    intro h
    have hp : (0 : ℂ) ∈ closedBall 1 1 := by simp [mem_closedBall, dist_eq_norm]
    have hm : (0 : ℂ) ∈ closedBall (-1) 1 := by simp [mem_closedBall, dist_eq_norm]
    exact Set.disjoint_left.mp h hp hm

/-- A plus and minus superposition over two disjoint packets gives an
orthonormal qubit pair in one sector with identical occupation diagonals. -/
theorem qubit_equal_diagonals_one_sector {r : ℝ} (hr : R < r) :
    ∃ ψ : Bool → Space Unit, Orthonormal ℂ ψ ∧
      (∀ k, IsCompact (essentialSupport (density (ψ k) ()))) ∧
      essentialSupport (density (ψ false) ()) = essentialSupport (density (ψ true) ()) ∧
      ∀ z, ⟪ψ false, site (fun _ ↦ r) z (ψ false)⟫_ℂ =
        ⟪ψ true, site (fun _ ↦ r) z (ψ true)⟫_ℂ := by
  classical
  obtain ⟨C⟩ := DiffuseWindow.exists_pair hr (show R < r + 1 by linarith) (by linarith)
  let a := C.amp false false
  let b := C.amp true false
  let p := C.prior false
  let s := √(2 * p)
  have hp : 0 < p := C.positive false
  have hs : s ^ 2 = 2 * p := Real.sq_sqrt (by positivity)
  let A (k : Bool) (x : ℂ) := (a x + (if k then -b x else b x)) / s
  have hab (x : ℂ) : a x * b x = 0 := C.disjoint false true Bool.false_ne_true false x
  have hA (k : Bool) (x : ℂ) : A k x ^ 2 = (a x ^ 2 + b x ^ 2) / (2 * p) := by
    cases k <;> simp only [A, Bool.false_eq_true, ↓reduceIte, div_pow, hs] <;>
      congr 1 <;> nlinarith [hab x]
  have hCross (x : ℂ) : A false x * A true x = (a x ^ 2 - b x ^ 2) / (2 * p) := by
    simp only [A, Bool.false_eq_true, ↓reduceIte, div_mul_div_comm, ← pow_two, hs]
    congr 1
    ring
  have ha : Integrable (fun x ↦ a x ^ 2) volume := C.integrable false false
  have hb : Integrable (fun x ↦ b x ^ 2) volume := C.integrable true false
  have hmeas (k : Bool) : Measurable (A k) := by
    cases k <;> simp only [A, Bool.false_eq_true, ↓reduceIte]
    · exact ((C.measurable false false).add (C.measurable true false)).div_const _
    · exact ((C.measurable false false).add (C.measurable true false).neg).div_const _
  have hmem (k : Bool) : MemLp (fun x ↦ (A k x : ℂ)) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (Complex.measurable_ofReal.comp (hmeas k)).aestronglyMeasurable).mpr
    simpa [hA] using (ha.add hb).div_const (2 * p)
  let ψ (k : Bool) : Space Unit := WithLp.toLp 2 (fun _ ↦ (hmem k).toLp _)
  have hψ (k : Bool) : ∀ᵐ x ∂volume, ψ k () x = (A k x : ℂ) := (hmem k).coeFn_toLp
  have hden : density (ψ false) () =ᵐ[volume] density (ψ true) () := by
    filter_upwards [hψ false, hψ true] with x hx hy
    simp [density, hx, hy, hA]
  have hdiag (k : Bool) : (∫ x, A k x ^ 2) = 1 := by
    simp_rw [hA, integral_div, integral_add ha hb, show (∫ x, a x ^ 2) = p from C.mass _ _,
      show (∫ x, b x ^ 2) = p from C.mass _ _, ← two_mul]
    exact div_self (by positivity : 2 * p ≠ 0)
  have hzero : (∫ x, A false x * A true x) = 0 := by
    simp_rw [hCross, integral_div, integral_sub ha hb, show (∫ x, a x ^ 2) = p from C.mass _ _,
      show (∫ x, b x ^ 2) = p from C.mass _ _, sub_self, zero_div]
  have hinner (k l : Bool) : ⟪ψ k, ψ l⟫_ℂ = ((∫ x, A k x * A l x : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Fintype.sum_unique, L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hψ k, hψ l] with x hx hy
    rw [RCLike.inner_apply, hx, hy, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  refine ⟨ψ, orthonormal_iff_ite.mpr fun k l ↦ ?_, fun k ↦ ?_,
    essentialSupport_congr hden, fun z ↦ ?_⟩
  · rw [hinner]
    cases k <;> cases l <;> simp [← pow_two, hdiag, mul_comm (A true _), hzero]
  · have hsupp : essentialSupport (density (ψ k) ()) ⊆ tsupport a ∪ tsupport b := by
      have he : density (ψ k) () =ᵐ[volume] fun x ↦ A k x ^ 2 :=
        (hψ k).mono fun x hx ↦ by simp [density, hx]
      rw [essentialSupport_congr he]
      refine (essentialSupport_subset_tsupport _).trans
        (closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _)))
      intro x hx
      by_contra hh
      rw [mem_union, not_or] at hh
      have ha₀ : a x = 0 := notMem_support.mp (fun h ↦ hh.1 (subset_tsupport a h))
      have hb₀ : b x = 0 := notMem_support.mp (fun h ↦ hh.2 (subset_tsupport b h))
      exact hx (by simp [hA, ha₀, hb₀])
    exact ((C.compact false false).isCompact.union (C.compact true false).isCompact)
      |>.of_isClosed_subset (isClosed_essentialSupport _) hsupp
  · rw [site_density, site_density, profile, profile, Fintype.sum_unique, Fintype.sum_unique,
      conv, conv, convolution_mul, convolution_mul]
    congr 1
    apply integral_congr_ae
    exact hden.mono fun x hx ↦ congrArg (fun t ↦ t * DiffuseWindow.window r (z - x)) hx

#print axioms tsupport_conv
#print axioms continuous_conv
#print axioms card_le_at_extreme
#print axioms card_le_of_supports
#print axioms card_le_of_profiles
#print axioms card_le_of_isometry_dense
#print axioms card_le_of_lattice
#print axioms exists_sharp
#print axioms three_letters_two_sectors
#print axioms three_radii
#print axioms null_window
#print axioms compact_window
#print axioms touching_is_not_separated
#print axioms qubit_equal_diagonals_one_sector

end TDCSG.Physics.SectorBound.Controls

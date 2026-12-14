/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenCorrelationArithmetic
public import TDCSG.Walls.GoldenPairInflation
import all TDCSG.Walls.StarCode
import all TDCSG.Walls.GoldenPairBasic
import TDCSG.Walls.StarCodeLens
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# A positive window coefficient whose golden enlargement vanishes

The support calculation uses the endpoint affine classes themselves. The coefficient
uses the area of the two-window intersection and an arbitrary positive covolume.
-/

@[expose] public section

open Filter Metric Set MeasureTheory
open scoped goldenRatio Topology

namespace TDCSG.Five.GoldenCorrelation

open Label GoldenPair Cyc

/-- The label of a site in the endpoint class indexed by `i`. -/
def endpointLabel (i : Fin 5) (a : Label) : Label := basis i - basis 0 + (a + a)

/-- The full endpoint window, prior to resolving internal boundary ties. -/
def endpointWindow (W : Set ℂ) : Set ℂ :=
  {x | ∃ i : Fin 5, ∃ a : Label, weight a = 0 ∧
    proj (endpointLabel i a) = x ∧ internal (endpointLabel i a) ∈ W}

/-- Possible starting sites of an ordered pair with a prescribed displacement. -/
def pairStarts (X : Set ℂ) (h : ℂ) : Set ℂ := {x | x ∈ X ∧ x + h ∈ X}

/-- The internal overlap for the ordered displacement with internal coordinate `v`. -/
def windowOverlap (W : Set ℂ) (v : ℂ) : Set ℂ := W ∩ (fun w ↦ w + v) ⁻¹' W

/-- The covariogram weighted by the number of compatible ordered class pairs. -/
noncomputable def windowCoefficient (W : Set ℂ) (V : ℝ) (a : Label) : ℝ :=
  multiplicity (residue a) * (volume (windowOverlap W (internal a))).toReal / V

/-- The long diagonal from the zeroth to the second root. -/
def longDiagonalLabel : Label := basis 2 - basis 0
/-- A label with physical projection equal to the golden ratio. -/
def goldenFactor : Label := basis 0 + goldenStep (basis 0)
/-- The correction in the sixth golden power, after subtracting one and dividing by two. -/
def sixthCorrection : Label := (4 : ℤ) • goldenFactor + (2 : ℤ) • basis 0

/-- Multiplication by the sixth golden power, preserving binary residues. -/
def advance (a : Label) : Label :=
  a + (convolution sixthCorrection a + convolution sixthCorrection a)

/-- Multiplication of a label's physical projection by the fourth golden power. -/
def enlarge (a : Label) : Label :=
  convolution ((3 : ℤ) • goldenFactor + (2 : ℤ) • basis 0) a

/-- Labels of the long diagonal multiplied by successive even golden powers. -/
def growingDiagonal (j : ℕ) : Label := advance^[j] longDiagonalLabel

/-- Labels of the corresponding enlarged displacement. -/
def enlargedDiagonal (j : ℕ) : Label := enlarge (growingDiagonal j)

private theorem residue_double (a : Label) : residue (a + a) = 0 := by
  rw [residue_add]
  ext i
  change residue a i + residue a i = 0
  have h (k : ZMod 2) : k + k = 0 := by revert k; decide
  exact h _

private theorem convolution_add_right (a b c : Label) :
    convolution a (b + c) = convolution a b + convolution a c := by
  simp only [convolution, Pi.add_apply, ← Pi.add_def, smul_add, Finset.sum_add_distrib]

private theorem weight_advance (a : Label) (h : weight a = 0) : weight (advance a) = 0 := by
  simp [advance, weight_convolution, h]

private theorem residue_growingDiagonal (j : ℕ) :
    residue (growingDiagonal j) = rootResidue 2 - rootResidue 0 := by
  induction j with
  | zero => exact residue_sub _ _
  | succ j ih =>
    rw [growingDiagonal, Function.iterate_succ_apply', ← growingDiagonal]
    simp [advance, residue_add (growingDiagonal j), residue_double, ih]

private theorem residue_enlargedDiagonal (j : ℕ) :
    residue (enlargedDiagonal j) = rootResidue 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [enlargedDiagonal, growingDiagonal, Function.iterate_succ_apply', ← growingDiagonal]
    simp only [enlarge, advance, convolution_add_right, residue_add _ (_ + _),
      residue_double, add_zero]
    exact ih

theorem weight_growingDiagonal (j : ℕ) : weight (growingDiagonal j) = 0 := by
  induction j with
  | zero => simp [growingDiagonal, longDiagonalLabel]
  | succ j ih =>
    rw [growingDiagonal, Function.iterate_succ_apply', ← growingDiagonal]
    exact weight_advance _ ih

theorem weight_enlargedDiagonal (j : ℕ) : weight (enlargedDiagonal j) = 0 := by
  simp [enlargedDiagonal, enlarge, weight_convolution, weight_growingDiagonal]

private theorem goldenFactor_data :
    proj goldenFactor = (φ : ℂ) ∧ internal goldenFactor = 1 - (φ : ℂ) := by
  simp [goldenFactor, proj_basis, internal_basis, dir_zero, proj_goldenStep,
    internal_add, internal_goldenStep, sub_eq_add_neg]

private theorem internal_smul_int (k : ℤ) (a : Label) : internal (k • a) = (k : ℂ) * internal a :=
  show GoldenPair.second (k • a) = _ by rw [map_zsmul, zsmul_eq_mul]; rfl

private theorem proj_smul_int (k : ℤ) (a : Label) : proj (k • a) = (k : ℂ) * proj a := by
  rw [map_zsmul, zsmul_eq_mul]

private theorem golden_sq : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq

private theorem internal_advance (a : Label) :
    internal (advance a) = (1 - (φ : ℂ)) ^ 6 * internal a := by
  simp only [advance, internal_add, internal_convolution, sixthCorrection, internal_smul_int,
    goldenFactor_data.2, internal_basis, dir_zero, one_pow, Int.cast_ofNat]
  linear_combination (-(φ : ℂ) ^ 4 + 5 * (φ : ℂ) ^ 3 - 11 * (φ : ℂ) ^ 2 + 14 * φ - 12) *
    internal a * golden_sq

private theorem proj_advance (a : Label) :
    proj (advance a) = (φ : ℂ) ^ 6 * proj a := by
  simp only [advance, map_add, proj_convolution, sixthCorrection]
  rw [proj_smul_int, proj_smul_int, goldenFactor_data.1, proj_basis, dir_zero]
  simp only [Int.cast_ofNat]
  linear_combination (-(φ : ℂ) ^ 4 - (φ : ℂ) ^ 3 - 2 * (φ : ℂ) ^ 2 - 3 * φ - 5) *
    proj a * golden_sq

/-- The physical witness grows by the sixth golden power at each step. -/
theorem proj_growingDiagonal (j : ℕ) :
    proj (growingDiagonal j) = (zeta ^ 2 - 1) * (φ : ℂ) ^ (6 * j) := by
  induction j with
  | zero => simp [growingDiagonal, longDiagonalLabel, dir]
  | succ j ih =>
    rw [growingDiagonal, Function.iterate_succ_apply', ← growingDiagonal, proj_advance, ih,
      Nat.mul_succ, pow_add]
    ring

/-- Enlarging the witness multiplies its physical displacement by the fourth golden power. -/
theorem proj_enlargedDiagonal (j : ℕ) :
    proj (enlargedDiagonal j) = (φ : ℂ) ^ 4 * proj (growingDiagonal j) := by
  rw [enlargedDiagonal, enlarge, proj_convolution, map_add, proj_smul_int, proj_smul_int,
    goldenFactor_data.1, proj_basis, dir_zero]
  simp only [Int.cast_ofNat]
  linear_combination (- (φ : ℂ)^2 - φ - 2) * proj (growingDiagonal j) * golden_sq

/-- The growing physical witnesses contract to zero in the internal plane. -/
theorem tendsto_internal_growingDiagonal :
    Tendsto (fun j ↦ internal (growingDiagonal j)) atTop (𝓝 0) := by
  let c := (1 - (φ : ℂ)) ^ 6
  have he (j : ℕ) : internal (growingDiagonal j) = c ^ j * internal longDiagonalLabel := by
    induction j with
    | zero => simp [growingDiagonal]
    | succ j ih =>
      rw [growingDiagonal, Function.iterate_succ_apply', ← growingDiagonal, internal_advance, ih]
      change c * (c ^ j * internal longDiagonalLabel) = c ^ (j + 1) * internal longDiagonalLabel
      rw [pow_succ' c j, mul_assoc]
  have hc : ‖c‖ < 1 := by
    rw [show c = _ from rfl, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [Real.one_lt_goldenRatio]
        : (1 : ℝ) - φ < 0)]
    exact pow_lt_one₀ (by linarith [Real.one_lt_goldenRatio])
      (by linarith [Real.goldenRatio_lt_two]) (by decide)
  simpa only [he, zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const (internal longDiagonalLabel)

/-- No enlarged displacement occurs anywhere in the closed endpoint window. -/
theorem pairStarts_enlargedDiagonal_eq_empty (W : Set ℂ) (j : ℕ) :
    pairStarts (endpointWindow W) ((φ : ℂ) ^ 4 * proj (growingDiagonal j)) = ∅ := by
  rw [← proj_enlargedDiagonal]
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨i, a, ha, hx, -⟩, ⟨k, b, hb, hy, -⟩⟩
  have hm : rootResidue k - rootResidue i = residue (enlargedDiagonal j) := by
    apply (class_pair_iff (weight_enlargedDiagonal j) i k).mpr
    refine ⟨a - b, by simp [ha, hb], ?_⟩
    simp only [endpointLabel, map_add, map_sub, proj_basis, dir_zero] at hx hy ⊢
    linear_combination hy - hx
  rw [residue_enlargedDiagonal] at hm
  have h : ∀ i k : Fin 5, rootResidue k - rootResidue i ≠ rootResidue 1 := by decide
  exact h i k hm

/-- The closed-window support separation follows from the integral norm, including
any choices of sites on the rim. -/
theorem enlargedDiagonal_gap {W : Set ℂ} {H : ℝ} (hW : W ⊆ closedBall 0 H)
    {x y : ℂ} (hx : x ∈ endpointWindow W) (hy : y ∈ endpointWindow W) (j : ℕ) :
    1 ≤ ‖y - x - (φ : ℂ) ^ 4 * proj (growingDiagonal j)‖ *
      (2 * H + ‖internal (enlargedDiagonal j)‖) := by
  have hn : y - x ≠ (φ : ℂ) ^ 4 * proj (growingDiagonal j) := by
    intro he
    have hp : x ∈ pairStarts (endpointWindow W) ((φ : ℂ) ^ 4 * proj (growingDiagonal j)) :=
      ⟨hx, show x + (φ : ℂ) ^ 4 * proj (growingDiagonal j) ∈ endpointWindow W by
        convert hy using 1
        linear_combination -he⟩
    simp only [pairStarts_enlargedDiagonal_eq_empty, mem_empty_iff_false] at hp
  obtain ⟨i, a, -, ha, haW⟩ := hx
  obtain ⟨k, b, -, hb, hbW⟩ := hy
  let q := endpointLabel k b - endpointLabel i a - enlargedDiagonal j
  have hp : proj q = y - x - (φ : ℂ) ^ 4 * proj (growingDiagonal j) := by
    simp only [q, map_sub, ha, hb, proj_enlargedDiagonal]
  have hq : ‖internal q‖ ≤ 2 * H + ‖internal (enlargedDiagonal j)‖ := by
    simp only [q, internal_sub]
    have hA := mem_closedBall_zero_iff.mp (hW haW)
    have hB := mem_closedBall_zero_iff.mp (hW hbW)
    have h₁ := norm_sub_le (internal (endpointLabel k b)) (internal (endpointLabel i a))
    have h₂ := norm_sub_le (internal (endpointLabel k b) - internal (endpointLabel i a))
      (internal (enlargedDiagonal j))
    linarith
  rw [← hp]
  exact (norm_product (by rw [hp]; exact sub_ne_zero.mpr hn)).trans
    (mul_le_mul_of_nonneg_left hq (norm_nonneg _))

/-- With no internal cutoff the window is exactly the five original orbit classes. -/
theorem mem_endpointWindow_univ_iff {x : ℂ} :
    x ∈ endpointWindow univ ↔ ∃ i : Fin 5, ∃ v ∈ Algebra.adjoin ℤ ({zeta} : Set ℂ),
      x = dir i - 1 + 2 * embed pointE * v := by
  constructor
  · rintro ⟨i, a, ha, rfl, -⟩
    obtain ⟨v, hv, he⟩ := proj_eq_pointE_mul ha
    refine ⟨i, v, hv, ?_⟩
    simp only [endpointLabel, map_add, map_sub, proj_basis, dir_zero, he]
    ring
  · rintro ⟨i, v, hv, rfl⟩
    obtain ⟨b, hb⟩ := of_adjoin hv
    let a := convolution (basis 1 - basis 2) b
    refine ⟨i, a, by simp [a, weight_convolution], ?_, mem_univ _⟩
    have he : proj a = embed pointE * v := by
      rw [show a = _ from rfl, proj_convolution, hb, map_sub, proj_basis, proj_basis]
      simp [pointE, embed, dir, sub_eq_add_neg]
    simp only [endpointLabel, map_add, map_sub, proj_basis, dir_zero, he]
    ring

/-- Every site of the genuine signed depth image lies in the five endpoint classes. -/
theorem depthImage_subset_endpointWindow (r : ℝ) (N : ℕ) :
    depthImage r N ⊆ endpointWindow univ := by
  intro x hx
  obtain ⟨i, v, hv, he⟩ := exists_affine_of_mem_orbit_zero (depthImage_subset_orbit r N hx)
  exact mem_endpointWindow_univ_iff.mpr ⟨i, v, hv, by simpa only [dir] using he⟩

/-- The missing enlarged displacement has zero coefficient for every window and covolume. -/
theorem windowCoefficient_enlargedDiagonal (W : Set ℂ) (V : ℝ) (j : ℕ) :
    windowCoefficient W V (enlargedDiagonal j) = 0 := by
  have hn : rootResidue 1 ≠ 0 := by decide
  simp [windowCoefficient, residue_enlargedDiagonal, multiplicity_eq, hn]

/-- The original displacement has positive coefficient as soon as the two strict windows
overlap. -/
theorem windowCoefficient_growingDiagonal_pos {W : Set ℂ} (hW : IsCompact W)
    {V : ℝ} (hV : 0 < V) {j : ℕ}
    (h : (windowOverlap (interior W) (internal (growingDiagonal j))).Nonempty) :
    0 < windowCoefficient W V (growingDiagonal j) := by
  have hm : multiplicity (rootResidue 2 - rootResidue 0) = 2 := by decide
  have hU : IsOpen (windowOverlap (interior W) (internal (growingDiagonal j))) :=
    isOpen_interior.inter (isOpen_interior.preimage (continuous_id.add continuous_const))
  have hp := hU.measure_pos (volume : Measure ℂ) h
  have he : windowOverlap (interior W) (internal (growingDiagonal j)) ⊆
      windowOverlap W (internal (growingDiagonal j)) :=
    inter_subset_inter interior_subset (preimage_mono interior_subset)
  have hfin : volume (windowOverlap W (internal (growingDiagonal j))) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt hW.measure_lt_top
  rw [windowCoefficient, residue_growingDiagonal, hm]
  exact div_pos (mul_pos (by norm_num) (ENNReal.toReal_pos (hp.trans_le (measure_mono he)).ne'
    hfin.ne)) hV

/-- Whenever the strict internal overlap is nonempty, a pair occurs regardless
of the choices made at boundary sites. -/
theorem pairStarts_growingDiagonal_nonempty {X W : Set ℂ}
    (hX : endpointWindow (interior W) ⊆ X) {j : ℕ}
    (h : (windowOverlap (interior W) (internal (growingDiagonal j))).Nonempty) :
    (pairStarts X (proj (growingDiagonal j))).Nonempty := by
  let U := windowOverlap (interior W) (internal (growingDiagonal j))
  have ho : IsOpen U :=
    isOpen_interior.inter (isOpen_interior.preimage (continuous_id.add continuous_const))
  let V := (fun z : ℂ ↦ 2 * z) ⁻¹' U
  have hv : V.Nonempty := by
    obtain ⟨u, hu⟩ := h
    refine ⟨u / 2, ?_⟩
    change 2 * (u / 2) ∈ U
    convert hu using 1
    ring
  obtain ⟨-, ⟨a, ha, rfl⟩, hA⟩ := (dense_internal_weight 0).exists_mem_open
    (ho.preimage (continuous_const.mul continuous_id)) hv
  obtain ⟨m, hm, he⟩ := (class_pair_iff (weight_growingDiagonal j) 0 2).mp
    ((residue_growingDiagonal j).symm)
  let x := endpointLabel 0 a
  let y := endpointLabel 2 (a - m)
  have hp : proj y = proj x + proj (growingDiagonal j) := by
    simp only [x, y, endpointLabel, map_add, map_sub, proj_basis]
    linear_combination he
  have hi : internal y = internal x + internal (growingDiagonal j) := by
    have h₁ := (internal_eq_zero_iff_proj_eq_zero (y - (x + growingDiagonal j))).mpr
      (by simp only [map_sub, map_add, hp, sub_self])
    rwa [internal_sub, internal_add, sub_eq_zero] at h₁
  have hx : internal x = 2 * internal a := by
    simp only [x, endpointLabel, internal_add, sub_self, zero_add, two_mul]
  have hstar : internal x ∈ U := by rw [hx]; exact hA
  refine ⟨proj x, hX ⟨0, a, ha, rfl, hstar.1⟩, ?_⟩
  rw [← hp]
  exact hX ⟨2, a - m, by simp [ha, hm], rfl, hi.symm ▸ hstar.2⟩

/-- For every compact endpoint window with zero in its interior, arbitrarily large
diagonals have positive coefficients and their enlarged coefficients vanish. -/
theorem eventually_positive_missing {W : Set ℂ} (hW : IsCompact W)
    (h0 : 0 ∈ interior W) {V : ℝ} (hV : 0 < V) :
    ∀ᶠ j : ℕ in atTop, 0 < windowCoefficient W V (growingDiagonal j) ∧
      windowCoefficient W V (enlargedDiagonal j) = 0 := by
  have hnear : ∀ᶠ j : ℕ in atTop, internal (growingDiagonal j) ∈ interior W :=
    tendsto_internal_growingDiagonal.eventually (isOpen_interior.mem_nhds h0)
  filter_upwards [hnear] with j hj
  exact ⟨windowCoefficient_growingDiagonal_pos hW hV ⟨0, h0, by simpa using hj⟩,
    windowCoefficient_enlargedDiagonal W V j⟩

end TDCSG.Five.GoldenCorrelation

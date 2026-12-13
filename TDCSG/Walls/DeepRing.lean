/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PentagridDeepWalk
public import TDCSG.Walls.DeepPentagon
public import TDCSG.Walls.GoldenStep
public import TDCSG.Walls.ObserverPenrose
import all TDCSG.Walls.PenroseSlice

/-!
# A simple walk around an unexposed middle-level vertex
-/

@[expose] public section

open Complex Filter Topology
open scoped goldenRatio ComplexConjugate Pointwise

namespace TDCSG.Five.Label

/-- The weight-two endpoint of the walk. -/
def deepRingCenter : Label := ![-4, -1, 4, 4, -1]

/-- The ordered walk translated so its final label is zero. -/
def deepRingOffsets : List Label :=
  (List.finRange 4).flatMap (fun i ↦
    let k : Fin 5 := i.castLE (by decide)
    let j := k + 3
    [basis k, basis k - basis j, basis k - basis j + basis (k + 1),
      basis (k + 1) - basis j]) ++ [basis 4, 0]

/-- The 18-site walk ending at `deepRingCenter`. -/
def deepRing : List Label := deepRingOffsets.map (deepRingCenter + ·)


theorem deepRing_length : deepRing.length = 18 := by decide

theorem deepRing_endpoint : deepRing.getLast? = some deepRingCenter := by decide

theorem deepRing_neighbor_mem (i : Fin 5) : deepRingCenter + basis i ∈ deepRing.dropLast := by
  fin_cases i <;> decide

theorem deepRing_chain :
    deepRing.IsChain (fun a b ↦ ∃ i, b = a + basis i ∨ a = b + basis i) := by
  decide

theorem deepRing_append_endpoint : deepRing.dropLast ++ [deepRingCenter] = deepRing := by
  decide

theorem deepRing_nodup : deepRing.Nodup := by decide

private theorem deepRing_deep {a : Label} (ha : a ∈ deepRing) : Deep a := by
  have h : ∀ a ∈ deepRing, weight a = 2 ∨ weight a = 3 := by decide
  exact h a ha

/-- The projected centers are distinct even across the two weight levels. -/
theorem deepRing_nodup_proj : (deepRing.map proj).Nodup := by
  apply deepRing_nodup.map_on
  intro a ha b hb hp
  let c : Label := fun _ ↦ weight (a - b)
  have hc : proj c = 0 := by
    have hs : ∑ i : Fin 5, dir i = 0 := by
      rw [Fin.sum_univ_five, dir_zero, show dir 1 = zeta by simp [dir]]
      exact one_add_zeta_add
    rw [proj_apply, show (∑ i, (c i : ℂ) * dir i) =
        (weight (a - b) : ℂ) * ∑ i, dir i by rw [Finset.mul_sum], hs, mul_zero]
  have h : (5 : ℕ) • (a - b) = c := by
    apply eq_of_weight_proj
    · rw [map_nsmul, weight_apply c]
      simp [c, mul_sub]
    · rw [map_nsmul, map_sub, hp, sub_self, smul_zero, hc]
  have h0 := congrFun h 0
  change 5 * (a 0 - b 0) = weight (a - b) at h0
  have hw := deepRing_deep ha
  have hw' := deepRing_deep hb
  unfold Deep at hw hw'
  rw [map_sub] at h0
  exact eq_of_weight_proj (by omega) hp

theorem deepRing_head : deepRing.head? = some (deepRingCenter + basis 0) := by decide

private theorem phi_bounds : (161 : ℝ) / 100 < φ ∧ φ < 81 / 50 := by
  have h := Real.one_lt_goldenRatio
  constructor <;> by_contra! hn
  · nlinarith [Real.goldenRatio_sq, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ φ + 161 / 100 - 1 by linarith)]
  · nlinarith [Real.goldenRatio_sq, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ φ + 81 / 50 - 1 by linarith)]

private theorem internal_deepRingCenter : internal deepRingCenter = (5 * φ - 8 : ℝ) := by
  unfold internal TDCSG.Lattice.mode
  rw [Fin.sum_univ_five]
  simp only [← pow_mul]
  norm_num [deepRingCenter, Fin.val_ofNat]
  have hz : zeta ^ 5 = 1 := isPrimitiveRoot_zeta.pow_eq_one
  rw [show zeta ^ 6 = zeta by rw [show (6 : ℕ) = 5 + 1 by decide, pow_add, hz, one_mul, pow_one],
    show zeta ^ 8 = zeta ^ 3 by rw [show (8 : ℕ) = 5 + 3 by decide, pow_add, hz, one_mul]]
  linear_combination (norm := skip) 4 * zeta_add_zeta_pow_four - zeta_sq_add_zeta_cube
  rw [Real.goldenRatio]
  push_cast
  ring

private theorem internal_sub_basis_bound (i j : Fin 5) (h : i + i - (j + j) = 1 ∨
    i + i - (j + j) = 4) : ‖internal (basis i - basis j)‖ ≤ 59 / 50 := by
  rw [internal_sub, internal_basis, internal_basis, sq (dir i), sq (dir j), ← dir_add, ← dir_add]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 59 / 50)).mp
  rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
    norm_dir, norm_dir, dir_mul_conj_dir]
  rcases h with h | h
  · rw [h, show dir 1 = zeta by simp [dir], re_zeta]
    linarith [phi_bounds.1]
  · rw [h, show dir 4 = zeta ^ 4 by rfl, re_zeta_pow_four]
    linarith [phi_bounds.1]

private theorem internal_three_bound (i : Fin 5) :
    ‖internal (basis i - basis (i + 3) + basis (i + 1))‖ ≤ 59 / 50 := by
  rw [internal_add, internal_sub, internal_basis, internal_basis, internal_basis,
    sub_add_eq_add_sub, internal_step_one, sq (dir (i + 3)), ← dir_add,
    show i + 3 + (i + 3) = i + i + 1 by fin_cases i <;> rfl,
    ← sub_one_mul, norm_mul, norm_dir, mul_one]
  have h : (((φ : ℂ) - 1) - 1) = ((φ - 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [phi_bounds.2])]
  linarith [phi_bounds.1]

private theorem internal_offset_bound {a : Label} (ha : a ∈ deepRingOffsets) :
    ‖internal a‖ ≤ 59 / 50 := by
  simp only [deepRingOffsets, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ⟨i, rfl | rfl | rfl | rfl⟩ | rfl | rfl
  · rw [internal_basis, norm_pow, norm_dir]
    norm_num
  · apply internal_sub_basis_bound
    right
    fin_cases i <;> decide
  · exact internal_three_bound _
  · apply internal_sub_basis_bound
    left
    fin_cases i <;> decide
  · rw [internal_basis, norm_pow, norm_dir]
    norm_num
  · norm_num [internal, TDCSG.Lattice.mode]

private theorem inball_scaled_pentagon {w : ℂ} {c : ℝ} (hc : |c| = φ)
    (hw : ‖w‖ ≤ φ ^ 2 / 2) : w ∈ (c : ℂ) • convexHull ℝ (Set.range dir) := by
  have hc' : (c : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    rw [h', abs_zero] at hc
    exact Real.goldenRatio_pos.ne' hc.symm
  refine Set.mem_smul_set.mpr ⟨w / c, mem_pentagon_iff.mpr fun i ↦ ?_,
    mul_div_cancel₀ _ hc'⟩
  apply (abs_le.mp (abs_re_le_norm _ |>.trans ?_)).1
  rw [norm_mul, norm_conj, norm_dir, mul_one, norm_div, norm_real, Real.norm_eq_abs, hc,
    div_le_iff₀ Real.goldenRatio_pos]
  convert hw using 1
  ring

/-- Small shifts keep every site inside its middle-level window. -/
theorem deepRing_middle {u : ℂ} (hu : ‖u‖ ≤ 1 / 100) {a : Label} (ha : a ∈ deepRing) :
    Deep a ∧ internal a + u ∈ cubeSlice (weight a : ℝ) := by
  have hd := deepRing_deep ha
  refine ⟨hd, ?_⟩
  have hb : ‖internal a + u‖ ≤ φ ^ 2 / 2 := by
    obtain ⟨d, hm, rfl⟩ := List.mem_map.mp ha
    rw [internal_add]
    have hp : ‖internal deepRingCenter‖ ≤ 1 / 10 := by
      rw [internal_deepRingCenter, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [phi_bounds.1, phi_bounds.2]
    linarith [norm_add_le (internal deepRingCenter) (internal d),
      norm_add_le (internal deepRingCenter + internal d) u, internal_offset_bound hm,
      phi_bounds.1, Real.goldenRatio_sq]
  rcases hd with hd | hd
  · rw [hd, Int.cast_ofNat, cubeSlice_two, ← ofReal_neg]
    exact inball_scaled_pentagon (by rw [abs_neg, abs_of_pos Real.goldenRatio_pos]) hb
  · rw [hd, Int.cast_ofNat, cubeSlice_three]
    exact inball_scaled_pentagon (abs_of_pos Real.goldenRatio_pos) hb

theorem deepRing_penroseWindow {u : ℂ} (hu : ‖u‖ ≤ 1 / 100) {a : Label}
    (ha : a ∈ deepRing) : proj a ∈ penroseWindow u := by
  obtain ⟨ha' | ha', hs⟩ := deepRing_middle hu ha
  · rw [ha', Int.cast_ofNat, cubeSlice_two] at hs
    exact ⟨a, rfl, Or.inr (Or.inl ⟨ha', hs⟩)⟩
  · rw [ha', Int.cast_ofNat, cubeSlice_three] at hs
    obtain ⟨hw, hp, hi⟩ := ones_data
    refine ⟨a - (fun _ ↦ 1), ?_, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
    · rw [map_sub, hp, sub_zero]
    · rw [map_sub, ha', hw]
      norm_num
    · rwa [internal_sub, hi, sub_zero]

theorem deepRing_penroseSide (k : ℕ) {a : Label} (ha : a ∈ deepRing) :
    proj a ∈ penroseSide k := by
  change ∀ᶠ ε : ℝ in 𝓝[>] 0, proj a ∈ penroseWindow ((-1 : ℂ) ^ k * ε)
  have h : Set.Ioo (-(1 / 100) : ℝ) (1 / 100) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h] with ε hε
  apply deepRing_penroseWindow _ ha
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨hε.1.le, hε.2.le⟩

theorem deepRing_deepChain {u : ℂ} (hu : ‖u‖ ≤ 1 / 100) :
    ∃ B : ℝ, deepRing.IsChain (DeepNeighbor u B) := by
  classical
  let B := (deepRing.toFinset.sup' (by decide) fun a ↦ ‖proj a‖)
  refine ⟨B, ?_⟩
  have h (a : Label) (ha : a ∈ deepRing) : InGridBall u B a ∧ Deep a := by
    obtain ⟨hd, hs⟩ := deepRing_middle hu ha
    exact ⟨⟨(exists_gridClosed_iff u a).mpr hs, Finset.le_sup' (fun a ↦ ‖proj a‖) (List.mem_toFinset.mpr ha)⟩, hd⟩
  exact deepRing_chain.imp_of_mem_imp fun a b ha hb he ↦
    ⟨⟨(h a ha).1, (h b hb).1, he⟩, (h a ha).2, (h b hb).2⟩

private theorem exists_large_component {w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : ‖w‖ = r) :
    ∃ i : Fin 5, φ / 2 * r ≤ (w * conj (dir i)).re := by
  let v : ℂ := (φ / 2 / r : ℝ) • w
  have hf : 0 ≤ φ / 2 / r := by positivity
  have hv : ‖v‖ = φ / 2 := by
    rw [show v = (φ / 2 / r : ℝ) • w from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hf,
      hw, div_mul_cancel₀ _ hr.ne']
  have hm : v ∈ convexHull ℝ (Set.range dir) := by
    apply mem_pentagon_iff.mpr
    intro i
    have h := abs_re_le_norm (v * conj (dir i))
    rw [norm_mul, norm_conj, norm_dir, mul_one, hv] at h
    exact (abs_le.mp h).1
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 5 ↦ (dir i * conj w).re) Finset.univ_nonempty
  have hh : convexHull ℝ (Set.range dir) ⊆
      {y | (y * conj w).re ≤ (dir i * conj w).re} := by
    apply convexHull_min
    · rintro _ ⟨j, rfl⟩
      exact hi j (Finset.mem_univ _)
    · intro x hx y hy a b ha hb hab
      change (x * conj w).re ≤ _ at hx
      change (y * conj w).re ≤ _ at hy
      change ((a • x + b • y) * conj w).re ≤ _
      rw [add_mul, add_re, smul_mul_assoc, smul_mul_assoc, smul_re, smul_re]
      simp only [smul_eq_mul]
      have hx' := mul_le_mul_of_nonneg_left hx ha
      have hy' := mul_le_mul_of_nonneg_left hy hb
      simpa only [← add_mul, hab, one_mul] using add_le_add hx' hy'
  have h := hh hm
  change (v * conj w).re ≤ _ at h
  rw [show v = (φ / 2 / r : ℝ) • w from rfl, smul_mul_assoc, smul_re,
    Complex.mul_conj, ofReal_re, ← Complex.sq_norm, hw, smul_eq_mul,
    show φ / 2 / r * r ^ 2 = φ / 2 * r by
      rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hr.ne']] at h
  refine ⟨i, h.trans_eq ?_⟩
  simp only [mul_re, conj_re, conj_im]
  ring

/-- The five unit neighbors cover the final contact circle at and above the threshold. -/
theorem deepRing_covered {r : ℝ} (hr : 2 * (φ - 1) ≤ r) {z : ℂ}
    (hz : ‖z - 2 * proj deepRingCenter‖ = r) :
    ∃ a ∈ deepRing.dropLast, ‖z - 2 * proj a‖ ≤ r := by
  let w := z - 2 * proj deepRingCenter
  have hr' : 0 < r := by linarith [Real.one_lt_goldenRatio]
  obtain ⟨i, hi⟩ := exists_large_component hr' hz
  refine ⟨_, deepRing_neighbor_mem i, ?_⟩
  have hφ : 1 ≤ φ / 2 * r := by
    have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ φ / 2 by positivity)
    nlinarith [Real.goldenRatio_sq]
  rw [map_add, proj_basis, mul_add, ← sub_sub]
  apply (sq_le_sq₀ (norm_nonneg _) hr'.le).mp
  rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm w, hz, ← Complex.sq_norm,
    norm_mul, Complex.norm_two, norm_dir, mul_one, map_mul, map_ofNat,
    ← mul_left_comm, mul_re 2, re_ofNat, im_ofNat, zero_mul, sub_zero]
  linarith

end TDCSG.Five.Label

end

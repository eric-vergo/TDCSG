/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameTileConverse

/-!
# Short tile shifts with prescribed height signs

Arbitrarily short lifts of arbitrarily large positive height supply a tile in the complex
plane. Subtracting either nonzero side or adding the interior displacement has positive
height in the original subgroup. The projected shifts lie in a subgroup with a proper
integer height in the plane.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

variable {H : AddSubgroup ℂ} {E : Type*} [NormedAddCommGroup E]

/-- Parallelogram shifts with short lifts and positive height in the directions used by the
tile iteration. The second side may vanish. -/
structure ShortHeightTile (h : H →+ ℤ) (F : H →+ E) (ε : ℝ) (K : ℤ)
    (v w d : H) : Prop where
  /-- The first side has a short lift. -/
  norm_v_lt : ‖F v‖ < ε
  /-- The second side has a short lift. -/
  norm_w_lt : ‖F w‖ < ε
  /-- The interior displacement has a short lift. -/
  norm_d_lt : ‖F d‖ < ε
  /-- Subtracting the first side advances by at least the step bound. -/
  height_neg_v : K ≤ h (-v)
  /-- The second side is zero or subtracting it advances by at least the step bound. -/
  height_neg_w : w = 0 ∨ K ≤ h (-w)
  /-- Adding the interior displacement advances by at least the step bound. -/
  height_d : K ≤ h d
  /-- The displacement lies in the parallelogram. -/
  exists_smul_add_smul :
    ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ (d : ℂ) = a • (v : ℂ) + b • (w : ℂ)
  /-- The displacement has infinite order modulo the integer span of the sides. -/
  nat_smul_ne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • (d : ℂ) ≠ i • (v : ℂ) + j • (w : ℂ)
  /-- The planar shifts lie in a subgroup whose bounded subsets of bounded height are finite. -/
  exists_proper_height : ∃ (H' : AddSubgroup ℂ) (h' : H' →+ ℤ),
    (∀ (B : ℤ) (R : ℝ), {z : H' | |h' z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      (v : ℂ) ∈ H' ∧ (w : ℂ) ∈ H' ∧ (d : ℂ) ∈ H'

private theorem exists_small_coordinates {v w : ℂ} (hdet : determinant v w ≠ 0) :
    ∃ δ > 0, ∀ u : ℂ, ‖u‖ < δ → ∃ a b : ℝ, |a| < 1 / 4 ∧ |b| < 1 / 4 ∧
      u = a • v + b • w ∧ (determinant v u = 0 → b = 0) := by
  let a (z : ℂ) := determinant z w / determinant v w
  let b (z : ℂ) := determinant v z / determinant v w
  have ha : Continuous a := by unfold a determinant; fun_prop
  have hb : Continuous b := by unfold b determinant; fun_prop
  let U : Set ℂ := {z | |a z| < 1 / 4 ∧ |b z| < 1 / 4}
  have hU : IsOpen U :=
    (isOpen_lt ha.abs continuous_const).inter (isOpen_lt hb.abs continuous_const)
  have hzero : (0 : ℂ) ∈ U := by simp [U, a, b, determinant]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU 0 hzero
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have huU : u ∈ U := hball (mem_ball_zero_iff.2 hu)
  exact ⟨a u, b u, huU.1, huU.2, eq_smul_add_smul_of_determinant_ne_zero hdet,
    fun he ↦ by simp [b, he]⟩

private theorem nat_smul_ne_of_height_signs (h : H →+ ℤ) {v w d : H} {W : ℂ} {a b : ℝ}
    (hdet : determinant (v : ℂ) W ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (hv : h v < 0) (hw : h w ≤ 0) (hd : 0 < h d)
    (hW : (w : ℂ) = W ∨ w = 0 ∧ b = 0) (hcoord : (d : ℂ) = a • (v : ℂ) + b • W)
    (k : ℕ) (hk : 0 < k) (i j : ℤ) : k • (d : ℂ) ≠ i • (v : ℂ) + j • W := by
  intro he
  have he' : ((k : ℝ) * a) • (v : ℂ) + ((k : ℝ) * b) • W =
      (i : ℝ) • (v : ℂ) + (j : ℝ) • W := by
    simpa only [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hcoord,
      smul_add, smul_smul] using he
  obtain ⟨hi, hj⟩ := determinant_smul_add_smul (v : ℂ) W ((k : ℝ) * a) ((k : ℝ) * b)
  obtain ⟨hi', hj'⟩ := determinant_smul_add_smul (v : ℂ) W (i : ℝ) (j : ℝ)
  have hiEq : (k : ℝ) * a = i := mul_right_cancel₀ hdet (hi.symm.trans (he' ▸ hi'))
  have hjEq : (k : ℝ) * b = j := mul_right_cancel₀ hdet (hj.symm.trans (he' ▸ hj'))
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hiPos : 0 < i := by exact_mod_cast (hiEq ▸ mul_pos hkR ha)
  have hjNonneg : 0 ≤ j := by exact_mod_cast (hjEq ▸ mul_nonneg hkR.le hb)
  have heW : j • W = j • (w : ℂ) := by
    rcases hW with hW | ⟨_, hb0⟩
    · rw [hW]
    · have hj0 : j = 0 := by exact_mod_cast (by simpa [hb0] using hjEq.symm : (j : ℝ) = 0)
      simp [hj0]
  have heH : k • d = i • v + j • w := by
    apply Subtype.ext
    simpa only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, AddSubgroup.coe_add, heW] using he
  have hheight : (k : ℤ) * h d = i * h v + j * h w := by
    simpa only [map_nsmul, map_add, map_zsmul, nsmul_eq_mul, zsmul_eq_mul, Int.cast_id, id_eq]
      using congrArg h heH
  have hkZ : 0 < (k : ℤ) := by exact_mod_cast hk
  have hpos := mul_pos hkZ hd
  rw [hheight] at hpos
  exact hpos.not_gt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hiPos hv)
    (mul_nonpos_of_nonneg_of_nonpos hjNonneg hw))

/-- Arbitrarily short lifts of arbitrarily large positive height supply a short tile for
any positive step bound. -/
theorem exists_shortHeightTile (h : H →+ ℤ) (F : H →+ E)
    (hle : ∀ z : H, ‖(z : ℂ)‖ ≤ ‖F z‖)
    (hsmall : ∀ ε > 0, ∀ L : ℤ, ∃ g : H, L ≤ h g ∧ ‖F g‖ < ε)
    {ε : ℝ} (hε : 0 < ε) {K : ℤ} (hK : 0 < K) :
    ∃ v w d : H, ShortHeightTile h F ε K v w d := by
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨v₀, hv₀, hv₀F⟩ := hsmall (ε / 4) hε' K
  let v : H := -((2 : ℕ) • v₀)
  have hdouble (x : H) : ((-((2 : ℕ) • x) : H) : ℂ) = (-2 : ℝ) • (x : ℂ) := by
    simp only [AddSubgroup.coe_neg, AddSubgroup.coe_add, neg_smul, two_smul]
  have hhalf (x : H) : (1 / 2 : ℝ) • ((-((2 : ℕ) • x) : H) : ℂ) = -(x : ℂ) := by
    rw [hdouble, smul_smul]
    norm_num
  have hnorm (x : H) (hx : ‖F x‖ < ε / 4) : ‖F (-((2 : ℕ) • x))‖ < ε := by
    rw [map_neg, norm_neg, two_nsmul, map_add]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hneg (x : H) (hx : K ≤ h x) : K ≤ h (-(-((2 : ℕ) • x))) := by
    simp only [neg_neg, two_nsmul, map_add]
    omega
  have hvstep : K ≤ h (-v) := hneg v₀ hv₀
  have hvne : (v : ℂ) ≠ 0 := by
    intro hzero
    have hz : v = 0 := Subtype.ext (by simpa only [AddSubgroup.coe_zero] using hzero)
    simp [hz] at hvstep
    omega
  -- A quarter-turn supplies an auxiliary direction when the short lifts are collinear.
  obtain ⟨w₀, W, hw₀, hw₀F, hdet, hW⟩ :
      ∃ (w₀ : H) (W : ℂ), (w₀ = 0 ∨ K ≤ h w₀) ∧ ‖F w₀‖ < ε / 4 ∧
        determinant (v : ℂ) W ≠ 0 ∧
        (((-((2 : ℕ) • w₀) : H) : ℂ) = W ∨ w₀ = 0 ∧
          ∀ u : H, K ≤ h u → ‖F u‖ < ε / 4 → determinant (v : ℂ) (u : ℂ) = 0) := by
    by_cases hex : ∃ x : H, K ≤ h x ∧ ‖F x‖ < ε / 4 ∧ determinant (v : ℂ) (x : ℂ) ≠ 0
    · obtain ⟨w₀, hw₀, hw₀F, hdet⟩ := hex
      refine ⟨w₀, ((-((2 : ℕ) • w₀) : H) : ℂ), Or.inr hw₀, hw₀F, ?_, Or.inl rfl⟩
      rw [hdouble w₀]
      have he := (determinant_smul_add_smul (v : ℂ) (w₀ : ℂ) 0 (-2)).2
      rw [zero_smul, zero_add] at he
      rw [he]
      exact mul_ne_zero (by norm_num) hdet
    · refine ⟨0, I * (v : ℂ), Or.inl rfl, by simpa using hε', ?_, Or.inr ⟨rfl, ?_⟩⟩
      · rw [determinant_I_mul]
        exact mul_ne_zero (by norm_num) (fun he ↦ hvne (normSq_eq_zero.1 he))
      · exact fun u hu huF ↦ not_ne_iff.1 (fun hne ↦ hex ⟨u, hu, huF, hne⟩)
  let w : H := -((2 : ℕ) • w₀)
  obtain ⟨δ, hδ, hcoords⟩ := exists_small_coordinates hdet
  obtain ⟨u, hu, huF⟩ := hsmall (min δ (ε / 4)) (lt_min hδ hε') (h v₀ + h w₀ + K)
  have huε : ‖F u‖ < ε / 4 := huF.trans_le (min_le_right _ _)
  obtain ⟨a, b, ha, hb, hrep, hbzero⟩ :=
    hcoords (u : ℂ) ((hle u).trans_lt (huF.trans_le (min_le_left _ _)))
  let d : H := -v₀ - w₀ + u
  have hd : K ≤ h d := by
    simp only [d, map_add, map_sub, map_neg]
    omega
  have hdF : ‖F d‖ < ε := by
    rw [show F d = -F v₀ - F w₀ + F u by simp only [d, map_add, map_sub, map_neg]]
    have hs := norm_sub_le (-F v₀) (F w₀)
    rw [norm_neg] at hs
    linarith only [norm_add_le (-F v₀ - F w₀) (F u), hs, hv₀F, hw₀F, huε, hε]
  obtain ⟨b', hb', hwcoord, hwW⟩ :
      ∃ b' ∈ Icc (0 : ℝ) 1, -(w₀ : ℂ) + b • W = b' • W ∧
        ((w : ℂ) = W ∨ w = 0 ∧ b' = 0) := by
    rcases hW with hwW | ⟨hw₀zero, hline⟩
    · have hb' := abs_lt.1 hb
      refine ⟨1 / 2 + b, ⟨by linarith [hb'.1], by linarith [hb'.2]⟩, ?_, Or.inl hwW⟩
      rw [add_smul, ← hwW, hhalf]
    · have hw₀nonneg : 0 ≤ h w₀ := by simp [hw₀zero]
      have hb0 := hbzero (hline u (by omega) huε)
      exact ⟨0, by simp, by simp [hw₀zero, hb0], Or.inr ⟨by simp [w, hw₀zero], rfl⟩⟩
  let a' := 1 / 2 + a
  have ha' : 0 < a' ∧ a' ≤ 1 := by
    obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
    dsimp only [a']
    exact ⟨by linarith, by linarith⟩
  have hdcoord : (d : ℂ) = a' • (v : ℂ) + b' • W := by
    have hvhalf : (1 / 2 : ℝ) • (v : ℂ) = -(v₀ : ℂ) := hhalf v₀
    change ((-v₀ - w₀ + u : H) : ℂ) = (1 / 2 + a) • (v : ℂ) + b' • W
    rw [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_neg, hrep, add_smul,
      hvhalf, ← hwcoord]
    abel
  have hhw : h w ≤ 0 := by
    rcases hw₀ with hw₀zero | hw₀K
    · simp [w, hw₀zero]
    · simp only [w, map_neg, two_nsmul, map_add]
      omega
  have hvheight : h v < 0 := by
    have hv := hvstep
    rw [map_neg] at hv
    omega
  have hne := nat_smul_ne_of_height_signs h hdet ha'.1 hb'.1 hvheight hhw (hK.trans_le hd)
    hwW hdcoord
  obtain ⟨H', h', hproper, hv', hW', hd'⟩ := exists_addSubgroup_with_proper_height hdet hne
  refine ⟨v, w, d, hnorm v₀ hv₀F, hnorm w₀ hw₀F, hdF, hvstep,
    hw₀.imp (by rintro rfl; simp [w]) (hneg w₀), hd, ?_, ?_, ?_⟩
  · refine ⟨a', b', ⟨ha'.1.le, ha'.2⟩, hb', ?_⟩
    rcases hwW with hW | ⟨_, hb0⟩
    · simpa only [hW] using hdcoord
    · simpa only [hb0, zero_smul, add_zero] using hdcoord
  · intro k hk i j
    rcases hwW with hW | ⟨hwzero, _⟩
    · simpa only [hW] using hne k hk i j
    · simpa only [hwzero, AddSubgroup.coe_zero, smul_zero, zero_smul, add_zero] using hne k hk i 0
  · refine ⟨H', h', hproper, hv', ?_, hd'⟩
    rcases hwW with hW | ⟨hwzero, _⟩
    · simpa only [hW] using hW'
    · simpa only [hwzero, AddSubgroup.coe_zero] using H'.zero_mem

end TDCSG.CriticalRadius

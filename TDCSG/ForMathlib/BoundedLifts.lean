/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.Lemmas

/-!
# Uniformly bounded lifts of integer multiples

If an additive homomorphism to a finite-dimensional real normed space is bounded on elements
of arbitrarily large absolute integer height, then every multiple of some nonzero integer
has a lift in one fixed norm ball.

For a dense homomorphism with a jointly proper height, this implies that the image of any
subgroup with infinitely many elements in a fixed norm ball is dense.
-/

@[expose] public section

/-- If the elements with bounded `f`-image have unbounded absolute height under `h`, there is
a nonzero integer `n` such that every multiple of `n` has a lift with uniformly bounded
`f`-image. -/
theorem AddMonoidHom.exists_uniformly_bounded_multiples
    {A E : Type*} [AddCommGroup A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : A →+ E) (h : A →+ ℤ)
    (hunbounded : ∃ R : ℝ, ∀ L : ℤ, ∃ a : A, ‖f a‖ ≤ R ∧ L < |h a|) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ C : ℝ, ∀ m : ℤ, ∃ a : A, h a = m * n ∧ ‖f a‖ ≤ C := by
  -- These are the directions whose whole real span stays within bounded distance of `f (ker h)`.
  let W : Submodule ℝ E :=
    { carrier := {v | ∃ C : ℝ, ∀ t : ℝ, ∃ a : A, h a = 0 ∧ ‖t • v - f a‖ ≤ C}
      zero_mem' := ⟨0, fun _ ↦ ⟨0, by simp⟩⟩
      add_mem' := by
        rintro u v ⟨C, hC⟩ ⟨D, hD⟩
        refine ⟨C + D, fun t ↦ ?_⟩
        obtain ⟨a, ha, ha'⟩ := hC t
        obtain ⟨b, hb, hb'⟩ := hD t
        refine ⟨a + b, by simp [ha, hb], ?_⟩
        rw [smul_add, map_add, ← sub_add_sub_comm]
        exact (norm_add_le _ _).trans (add_le_add ha' hb')
      smul_mem' := by
        rintro r v ⟨C, hC⟩
        refine ⟨C, fun t ↦ ?_⟩
        simpa only [smul_smul] using hC (t * r) }
  have mem_W {a : A} (ha : h a = 0) : f a ∈ W := by
    refine ⟨‖f a‖, fun t ↦ ⟨⌊t⌋ • a, by simp [ha], ?_⟩⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    linarith [Int.lt_floor_add_one t]
  obtain ⟨R, hR⟩ := hunbounded
  obtain ⟨b, hbR, hb⟩ := hR 0
  have hR_nonneg : 0 ≤ R := (norm_nonneg _).trans hbR
  have hb_ne : h b ≠ 0 := abs_pos.mp hb
  have hb_mem : f b ∈ W := by
    rw [← SetLike.mem_coe, ← W.isClosed_of_finiteDimensional.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha, ha_large⟩ := hR ⌈|(h b : ℝ)| * R / ε⌉
    have ha_bound : |(h b : ℝ)| * R / ε < |(h a : ℝ)| := by
      rw [← Int.cast_abs]
      exact (Int.le_ceil _).trans_lt (by exact_mod_cast ha_large)
    have ha_pos : 0 < |(h a : ℝ)| := lt_of_le_of_lt (by positivity) ha_bound
    have ha_ne := abs_pos.mp ha_pos
    have hdiff : (h a : ℝ) • f b - (h b : ℝ) • f a ∈ W := by
      have hg : h (h a • b - h b • a) = 0 := by
        simp [mul_comm]
      simpa only [map_sub, map_zsmul, Int.cast_smul_eq_zsmul] using mem_W hg
    have hscaled :
        f b - (h a : ℝ)⁻¹ • (h b : ℝ) • f a ∈ W := by
      simpa only [smul_sub, inv_smul_smul₀ ha_ne] using W.smul_mem (h a : ℝ)⁻¹ hdiff
    refine ⟨_, hscaled, ?_⟩
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
      (abs_nonneg _)).trans_lt <| (div_lt_iff₀ ha_pos).2
        (by simpa only [mul_comm ε] using (div_lt_iff₀ hε).1 ha_bound)
  obtain ⟨C, hC⟩ := hb_mem
  refine ⟨h b, hb_ne, C, fun m ↦ ?_⟩
  obtain ⟨a, ha, ha'⟩ := hC m
  refine ⟨m • b - a, by simp [ha], ?_⟩
  simpa only [map_sub, map_zsmul, Int.cast_smul_eq_zsmul] using ha'

/-- Suppose `f` has dense range and only finitely many elements have both bounded norm under `f`
and bounded height under `h`. If infinitely many elements of `D` have bounded norm under `f`,
the image of `D` under `f` is dense. -/
theorem AddSubgroup.dense_map_of_infinite_bounded
    {A E : Type*} [AddCommGroup A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : AddSubgroup A) (f : A →+ E) (h : A →+ ℤ)
    (hf : DenseRange f)
    (hproper : ∀ (L : ℤ) (R : ℝ), {a : A | |h a| ≤ L ∧ ‖f a‖ ≤ R}.Finite)
    (hinfinite : ∃ R : ℝ, {a : A | a ∈ D ∧ ‖f a‖ ≤ R}.Infinite) :
    Dense (D.map f : Set E) := by
  obtain ⟨R, hR⟩ := hinfinite
  have hunbounded : ∀ L : ℤ, ∃ a : D, ‖f a‖ ≤ R ∧ L < |h a| := by
    intro L
    by_contra! hbounded
    exact hR ((hproper L R).subset fun a ha ↦ ⟨hbounded ⟨a, ha.1⟩ ha.2, ha.2⟩)
  obtain ⟨n, hn, C, hC⟩ := (f.comp D.subtype).exists_uniformly_bounded_multiples
    (h.comp D.subtype) ⟨R, hunbounded⟩
  let H := (D.map f).topologicalClosure
  have hH : IsClosed (H : Set E) := (D.map f).isClosed_topologicalClosure
  let S : Set A := {a | h a = 0 ∧ ‖f a‖ ≤ |(n : ℝ)| + C}
  have hS : S.Finite := (hproper 0 _).subset fun a ha ↦ ⟨by simp [ha.1], ha.2⟩
  let T (a : A) : E ≃ₜ E :=
    (Homeomorph.smulOfNeZero (n : ℝ) (Int.cast_ne_zero.mpr hn)).trans
      (Homeomorph.subRight (f a))
  let U (a : A) := T a ⁻¹' (H : Set E)
  have hclosed (a : A) : IsClosed (U a) := hH.preimage (T a).continuous
  have hcover : Metric.ball (0 : E) 1 ⊆ ⋃ a ∈ S, U a := by
    intro z hz
    by_contra hzu
    obtain ⟨x, hx, hxu⟩ := hf.exists_mem_open
      (Metric.isOpen_ball.sdiff (hS.isClosed_biUnion fun a _ ↦ hclosed a)) ⟨z, hz, hzu⟩
    obtain ⟨d, hd, hd'⟩ := hC (h x)
    change h d = h x * n at hd
    change ‖f d‖ ≤ C at hd'
    -- Subtract a bounded lift to leave a bounded element of the height kernel.
    let a := n • x - (d : A)
    have ha : a ∈ S := by
      refine ⟨by simp [a, hd, mul_comm], ?_⟩
      calc
        ‖f a‖ ≤ ‖f (n • x)‖ + ‖f d‖ := by simpa [a] using norm_sub_le (f (n • x)) (f d)
        _ ≤ |(n : ℝ)| + C := by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
            (mem_ball_zero_iff.mp hx).le) hd'
    apply hxu
    refine Set.mem_iUnion₂.2 ⟨a, ha, ?_⟩
    change T a (f x) ∈ H
    have heq : T a (f x) = f d := by
      simp [T, a, Int.cast_smul_eq_zsmul]
    rw [heq]
    exact (D.map f).le_topologicalClosure (AddSubgroup.mem_map.2 ⟨d, d.property, rfl⟩)
  have hne : (interior (H : Set E)).Nonempty := by
    by_contra hempty
    have hcompl : Dense ((⋃ a ∈ S, U a)ᶜ) := by
      rw [Set.compl_iUnion₂, ← Set.sInter_image]
      refine (hS.image _).dense_sInter ?_ ?_
      · rintro _ ⟨a, _, rfl⟩
        exact (hclosed a).isOpen_compl
      · rintro _ ⟨a, _, rfl⟩
        apply interior_eq_empty_iff_dense_compl.mp
        change interior (T a ⁻¹' (H : Set E)) = ∅
        rw [← (T a).preimage_interior, Set.not_nonempty_iff_eq_empty.mp hempty,
          Set.preimage_empty]
    obtain ⟨z, hzb, hz⟩ := hcompl.inter_open_nonempty _ Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact hz (hcover hzb)
  obtain ⟨z, hz⟩ := hne
  have hH_open : IsOpen (H : Set E) := H.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)
  exact dense_iff_closure_eq.2 (IsClopen.eq_univ ⟨hH, hH_open⟩ ⟨0, H.zero_mem⟩)

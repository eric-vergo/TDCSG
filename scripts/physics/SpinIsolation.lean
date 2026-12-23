/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
import TDCSG.Physics

/-!
# A two-site witness for the eightfold spin correction

Run with `lake env lean scripts/physics/SpinIsolation.lean`.
-/

open Equiv Metric Set TDCSG
open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.Supercritical
open TDCSG.Physics.SpinWrap

noncomputable section

private abbrev suffix : Word := sweep 8 8 15
private abbrev accessRadius : ℝ := 255 / 2
private abbrev branchAt (a : ℂ) (b : Bool) := branch 8 8 128 accessRadius suffix a b

private theorem admissibleEight : Admissible 8 8 :=
  admissible_of_seven_le (by decide) (by decide)

private theorem placements :
    ∃ a a' z : ℂ, a ∈ translations 8 8 ∧ a' ∈ translations 8 8 ∧
      a ∈ closedUnion accessRadius ∧ a' ∈ closedUnion accessRadius ∧
      z ≠ 0 ∧ (0 : ℂ) ∈ branchAt a true ∩ branchAt a' false ∧
      z ∈ branchAt a true ∩ branchAt a' true := by
  let A : ℂ := 128 * (halfPhase 8)⁻¹ - 1
  have patch : Patch 8 8 128 accessRadius (1 / 10) suffix A := by
    convert even_patch (m := 8) (n := 8) (r := 128)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) using 1
    norm_num
  have hclosure : A ∈ closure (ball leftCenter 128) := by
    rw [closure_ball _ (by norm_num)]
    exact mem_closedBall.mpr patch.2.2.1.le
  have hexterior : A ∈ closure (closedBall leftCenter 128)ᶜ := by
    apply frontier_subset_closure
    rw [frontier_compl, frontier_closedBall _ (by norm_num)]
    exact mem_sphere.mpr patch.2.2.1
  obtain ⟨Z, hZnear, hZinside⟩ := mem_closure_iff_nhds.mp hclosure _
    (ball_mem_nhds A (by norm_num : (0 : ℝ) < 1 / 10))
  let z := Z - A
  have hz : z + A = Z := sub_add_cancel Z A
  have hz_ne : z ≠ 0 := by
    intro h
    have hZA : Z = A := sub_eq_zero.mp h
    rw [hZA, mem_ball, patch.2.2.1] at hZinside
    exact lt_irrefl _ hZinside
  have hz_small : ‖z‖ < (1 : ℝ) / 10 := by simpa [z, mem_ball, dist_eq_norm] using hZnear
  -- Restrict both placements to the interior decision for the second site.
  let U : Set ℂ := ball A (2 * (1 / 10)) ∩ (fun v : ℂ ↦ z + v) ⁻¹' ball leftCenter 128
  have hU_open : IsOpen U := isOpen_ball.inter (isOpen_ball.preimage (by fun_prop))
  have hU : A ∈ U := by
    refine ⟨mem_ball_self (by norm_num), ?_⟩
    change z + A ∈ ball leftCenter 128
    rwa [hz]
  obtain ⟨a, ⟨ha, ha_inside⟩, ha_translation⟩ :=
    (dense_translations admissibleEight).inter_open_nonempty _
      (hU_open.inter isOpen_ball)
      (mem_closure_iff_nhds.mp hclosure _ (hU_open.mem_nhds hU))
  obtain ⟨a', ⟨ha', ha'_outside⟩, ha'_translation⟩ :=
    (dense_translations admissibleEight).inter_open_nonempty _
      (hU_open.inter isClosed_closedBall.isOpen_compl)
      (mem_closure_iff_nhds.mp hexterior _ (hU_open.mem_nhds hU))
  have near {v y : ℂ} (hv : ‖v‖ < (1 : ℝ) / 10) (hy : y ∈ U) :
      ‖v‖ < 128 - accessRadius ∧ v + y ∈ window 8 8 128 suffix := by
    refine ⟨hv.trans patch.2.1, patch.2.2.2.2 (mem_ball.mpr ?_)⟩
    have ht := dist_triangle (v + y) y A
    rw [dist_eq_norm (v + y) y, add_sub_cancel_right] at ht
    linarith [mem_ball.mp hy.1]
  have hzero : ‖(0 : ℂ)‖ < (1 : ℝ) / 10 := by norm_num
  refine ⟨a, a', z, ha_translation, ha'_translation,
    .inr (ball_subset_closedBall (patch.2.2.2.1 ha.1)),
    .inr (ball_subset_closedBall (patch.2.2.2.1 ha'.1)), hz_ne,
    ⟨⟨(near hzero ha).1, (near hzero ha).2, ?_⟩, ⟨(near hzero ha').1, (near hzero ha').2, ?_⟩⟩,
    ⟨⟨(near hz_small ha).1, (near hz_small ha).2, ha.2⟩,
      ⟨(near hz_small ha').1, (near hz_small ha').2, ha'.2⟩⟩⟩
  · simpa only [zero_add, ite_true] using mem_ball.mp ha_inside
  · simpa only [zero_add, Bool.false_eq_true, ite_false] using
      lt_of_not_ge (mem_closedBall.not.mp ha'_outside)

example : ∃ z : ℂ, z ≠ 0 ∧ ∃ w : Word, w.length ≥ 128 ∧
    (eval 8 8 128 w).1 0 ≠ 0 ∧ (∀ v, (eval 8 8 128 w).2 (frame z v) = frame z v) ∧
    (∃ e > 0, Clearance 8 8 128 e w 0 ∧ Clearance 8 8 128 e w z) ∧
    ∃ p u' : Word, (∀ v, (eval 8 8 128 (correctionWord true suffix u' p)).2
      (frame 0 v) = frame 0 v) ∧
      (eval 8 8 128 (correctionWord false suffix u' p)).1 0 ≠ 0 := by
  obtain ⟨a, a', z, ha, ha', hac, ha'c, hz, h0, hzb⟩ := placements
  -- Keep all placement decisions valid at the shifted sites as well.
  let U : Set ℂ :=
    (fun d : ℂ ↦ 0 + gain 8 true * d) ⁻¹' (branchAt a true ∩ branchAt a' false) ∩
    ((fun d : ℂ ↦ 0 + gain 8 true * d - d) ⁻¹' branchAt a' false ∩
      ((fun d : ℂ ↦ z + gain 8 true * d) ⁻¹' (branchAt a true ∩ branchAt a' true) ∩
        (ball 0 1 ∩ (id ⁻¹' branchAt a' false ∩ (fun d : ℂ ↦ -d) ⁻¹' branchAt a' false))))
  have hU_open : IsOpen U :=
    (((branch_open true).inter (branch_open false)).preimage (by fun_prop)).inter
      (((branch_open false).preimage (by fun_prop)).inter
        ((((branch_open true).inter (branch_open true)).preimage (by fun_prop)).inter
          (isOpen_ball.inter (((branch_open false).preimage continuous_id).inter
            ((branch_open false).preimage (by fun_prop))))))
  have hU : (0 : ℂ) ∈ U := by
    simpa [U] using And.intro h0 (And.intro h0.2 (And.intro hzb (And.intro h0.2 h0.2)))
  have hdense_compl := (Set.finite_singleton (0 : ℂ)).countable.dense_compl ℝ
  obtain ⟨y, hy, hy'⟩ := hdense_compl.inter_open_nonempty U hU_open ⟨0, hU⟩
  obtain ⟨d, ⟨hd, hd0⟩, hdt⟩ := (dense_translations admissibleEight).inter_open_nonempty _
    (hU_open.inter isClosed_singleton.isOpen_compl) ⟨y, hy, hy'⟩
  have hd_small : ‖d‖ < 1 := by simpa [mem_ball, dist_zero_right] using hd.2.2.2.1
  have hdc : d ∈ closedUnion 25 := Or.inl (mem_closedBall.mpr (by
    have he := dist_triangle d (0 : ℂ) leftCenter
    norm_num [dist_zero_right, dist_eq_norm, leftCenter] at he ⊢
    linarith))
  obtain ⟨u, hu⟩ := translationSpelling_exists (by decide) (by decide) (by norm_num) ha hac
  obtain ⟨u', hu'⟩ := translationSpelling_exists (by decide) (by decide) (by norm_num) ha' ha'c
  obtain ⟨p, hp⟩ := translationSpelling_exists (t := 25) (by decide) (by decide) le_rfl hdt hdc
  obtain ⟨w, hw, hclear, hrun, hfix⟩ := isolate_eight hd_small.le hu hu' hp h0.1 hd.1 hd.2.1
    (F := {z}) (by
      intro y hy
      have hyz : y = z := mem_singleton_iff.mp hy
      subst y
      exact ⟨true, hzb, hd.2.2.1⟩)
  have hfixz := hfix z (mem_singleton z)
  obtain ⟨e, he, hce⟩ := strictClear_finite (F := ({0, z} : Set ℂ))
    ((finite_singleton z).insert 0) (by
      rintro y (rfl | hy)
      · exact hclear
      · have hyz : y = z := mem_singleton_iff.mp hy
        simpa [hyz] using hfixz.1)
  have hs : slope 8 8 suffix = -1 :=
    sweep_slope (by decide) (by decide) (by decide) (by decide) 15
  refine ⟨z, hz, w, by omega, ?_, hfixz.2,
    ⟨e, he, hce 0 (mem_insert _ _), hce z (mem_insert_of_mem _ (mem_singleton _))⟩,
    p, u', ?_, ?_⟩
  · intro heq
    have hf := congrArg Prod.fst (hrun 0)
    rw [eval_fst] at hf
    change (eval 8 8 128 w).1 0 = 0 + gain 8 true * d - d at hf
    rw [heq] at hf
    have hproduct : (gain 8 true - 1) * d = 0 := by linear_combination -hf
    have hgain := (mul_eq_zero.mp hproduct).resolve_right (show d ≠ 0 from hd0)
    have hinv : (root 8)⁻¹ = 1 := sub_eq_zero.mp (by simpa [gain] using hgain)
    exact root_ne_one (m := 8) (by decide) (inv_eq_one.mp hinv)
  · have hy : (0 : ℂ) + gain 8 false * (if true then d else -d) ∈ branchAt a' false := by
      simpa [gain] using (show d ∈ branchAt a' false from hd.2.2.2.2.1)
    have hf : ‖(0 : ℂ) + gain 8 false * (if true then d else -d) - d‖ < 128 - 25 := by
      norm_num [gain]
    simpa [gain] using (correctionWord_run (c := true) (by norm_num) hs hu' hp h0.2 hy hf).2
  · have hy : (0 : ℂ) - d ∈ branchAt a' false := by
      simpa using (show -d ∈ branchAt a' false from hd.2.2.2.2.2)
    have hf : ‖(0 : ℂ) - 2 * d‖ < 128 - 25 := by
      rw [zero_sub, norm_neg, norm_mul]
      norm_num
      linarith
    have hg := congrArg Prod.fst
      ((correctionWord_idle_drift (by norm_num) hs hu' hp h0.2 hy hf).2 0)
    rw [eval_fst] at hg
    change (eval 8 8 128 (correctionWord false suffix u' p)).1 0 = 0 - 2 * d at hg
    intro h
    rw [h] at hg
    apply (show d ≠ 0 from hd0)
    linear_combination (1 / 2 : ℂ) * hg

#print axioms translationSpelling_exists
#print axioms correctionWord_run
#print axioms correctionWord_idle_drift
#print axioms isolateWord_run
#print axioms isolate_eight
#print axioms strictClear_finite
#print axioms correction_margin_bound

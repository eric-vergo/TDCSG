/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SigmoidSweep

import Mathlib.Topology.Perfect

/-!
# From a coordinate circle to a full fibre

A circle in one coordinate allows rotations about the other center in that
coordinate alone. Repeating across the two centers fills the coordinate plane.
-/

public section

open Complex Filter Metric Set
open scoped Topology

namespace TDCSG.Smoothing.SigmoidSweep

variable {ι : Type*} {K : Set (ι → ℂ)} {z : ι → ℂ} {f g : ℝ → ℝ}

private theorem arc_turn_varies {c d p : ℂ} (hcd : c ≠ d) (hp : p ≠ c)
    (hif : InjOn f (Ioi 0)) (u : Circle) :
    ¬∀ᶠ v in 𝓝 u, f ‖rotation c v p - d‖ = f ‖rotation c u p - d‖ := by
  let : Nontrivial Circle := ⟨⟨1, -1, fun h ↦ by
    have he := congrArg (fun u : Circle ↦ (u : ℂ)) h
    norm_num at he⟩⟩
  let F (v : Circle) := rotation c v p
  have hF : Function.Injective F := by
    intro v w he
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hp) (add_left_cancel he))
  intro he
  let T := {v | f ‖F v - d‖ = f ‖F u - d‖}
  have hT : T.Infinite := infinite_of_mem_nhds u he
  obtain ⟨v, hv, hnv⟩ := hT.exists_notMem_finite ((finite_singleton d).preimage hF.injOn)
  apply hT
  have hfin := (finite_singleton d).union (sphere_inter_sphere_finite hcd ‖p - c‖ ‖F v - d‖)
  refine hfin.of_injOn ?_ hF.injOn
  intro w hw
  by_cases hw' : F w = d
  · exact .inl hw'
  · exact .inr ⟨by simp [F], by
      rw [mem_sphere, dist_eq_norm]
      exact hif (norm_pos_iff.mpr (sub_ne_zero.mpr hw'))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hnv)) (hw.trans hv.symm)⟩

variable [Finite ι] [DecidableEq ι]

private theorem circle_transfer (hK : IsClosed K) {c d : ℂ} (hcd : c ≠ d)
    (hT : MapsTo (fun y j ↦ twist d f (y j)) K K) (hcf : Continuous f) (hif : InjOn f (Ioi 0))
    {i : ι} {p : ℂ} (hp : p ≠ c)
    (hC : ∀ u : Circle, Function.update z i (rotation c u p) ∈ K) (v : Circle) :
    Function.update z i (rotation d v p) ∈ K := by
  let := Fintype.ofFinite ι
  let y (u : Circle) := Function.update z i (rotation c u p)
  have hcy : Continuous y := continuous_const.update i (continuous_rotation_left c p)
  let w (j : ι) : ℝ := if j = i then 1 else 0
  obtain ⟨t, ht⟩ := exists_phase_eq v
  have he := SigmoidPoles.displace_of_local hK hT hcf hcy hC w ?_ 1 t
  · convert he using 1
    funext j
    by_cases hj : j = i <;> simp [hj, y, w, ht, rotation]
  · intro u k m hm
    simp only [w, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_contra hn
    apply arc_turn_varies hcd hp hif u
    filter_upwards [hm] with v hv
    have he := hv.trans hm.self_of_nhds.symm
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj ↦ by simp [y, hj])] at he
    dsimp only [y] at he
    rw [Function.update_self, Function.update_self, ← mul_sub] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)

/-- A positive right circle in one coordinate of a closed invariant set
fills its entire coordinate plane. The other coordinates stay fixed. -/
theorem fibre_of_right_circle (hK : IsClosed K)
    (hL : MapsTo (fun y j ↦ twist 0 f (y j)) K K)
    (hT : MapsTo (fun y j ↦ twist 1 g (y j)) K K)
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    {i : ι} {p : ℂ} (hp : p ≠ 1)
    (hC : ∀ u : Circle, Function.update z i (rotation 1 u p) ∈ K) (q : ℂ) :
    Function.update z i q ∈ K := by
  let A := {p | Function.update z i p ∈ K}
  have hA : IsClosed A := hK.preimage (continuous_const.update i continuous_id)
  let C (c : ℂ) := {p | ∀ u : Circle, rotation c u p ∈ A}
  have hCclosed (c : ℂ) : IsClosed (C c) := by
    rw [show C c = ⋂ u : Circle, (rotation c u) ⁻¹' A by ext p; simp [C]]
    exact isClosed_iInter fun u ↦ hA.preimage (continuous_rotation c u)
  have hsame (c : ℂ) (u : Circle) : MapsTo (rotation c u) (C c) (C c) := by
    intro q hq v
    exact (rotation_mul c v u q) ▸ hq (v * u)
  have hcross (c d : ℂ) (hcd : c ≠ d) {p : ℂ} (hp : p ≠ c) (hP : p ∈ C c)
      {f : ℝ → ℝ} (hF : MapsTo (fun y j ↦ twist d f (y j)) K K)
      (hf : Continuous f) (hif : InjOn f (Ioi 0)) : p ∈ C d :=
    circle_transfer hK hcd hF hf hif hp hP
  let B := C 0 ∩ C 1
  have hB : IsClosed B := (hCclosed 0).inter (hCclosed 1)
  have hpB : p ∈ B := ⟨hcross 1 0 one_ne_zero hp hC hL hcf hif, hC⟩
  have hrotL (u : Circle) : MapsTo (rotation 0 u) B B := by
    intro q hq
    have hq₀ := hsame 0 u hq.1
    refine ⟨hq₀, ?_⟩
    by_cases hq' : rotation 0 u q = 0
    · have h := norm_rotation_sub 0 u q
      rw [hq', sub_self, norm_zero, eq_comm, sub_zero, norm_eq_zero] at h
      rw [hq']
      exact h ▸ hq.2
    · exact hcross 0 1 zero_ne_one hq' hq₀ hT hcg hig
  have hrotR (u : Circle) : MapsTo (rotation 1 u) B B := by
    intro q hq
    have hq₁ := hsame 1 u hq.2
    refine ⟨?_, hq₁⟩
    by_cases hq' : rotation 1 u q = 1
    · have h := norm_rotation_sub 1 u q
      rw [hq', sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h
      rw [hq']
      exact h ▸ hq.1
    · exact hcross 1 0 one_ne_zero hq' hq₁ hL hcf hif
  have hF : Forward id id B := ⟨fun w hw ↦ hrotL (Circle.exp (2 * Real.pi * ‖w - 0‖)) hw,
    fun w hw ↦ hrotR (Circle.exp (2 * Real.pi * ‖w - 1‖)) hw⟩
  have hball : sphere (1 : ℂ) ‖p - 1‖ ⊆ B := by
    intro w hw
    obtain ⟨u, hu⟩ := exists_rotation_eq_of_norm_sub_eq (c := 1) (z := p) (w := w)
      (by simpa only [mem_sphere, dist_eq_norm] using hw)
    exact hu ▸ hrotR u hpB
  have hfull := eq_univ_of_sphere_subset (injOn_id _) (injOn_id _) hB hF
    (norm_pos_iff.mpr (sub_ne_zero.mpr hp)) hball
  have hq : q ∈ C 1 := (show q ∈ B by rw [hfull]; exact mem_univ _).2
  change q ∈ A
  simpa only [rotation_one] using hq 1

/-- One irrational left turn at a positive radius permits arbitrary values
in that coordinate at a configuration in the same closed invariant set. -/
theorem exists_fibre_of_left_irrational (hK : IsClosed K)
    (hL : MapsTo (fun y j ↦ twist 0 f (y j)) K K)
    {s R h : ℝ} {n : ℕ}
    (hT : MapsTo (fun y j ↦ twist 1 (logisticTurns (· ^ 2) s n R h) (y j)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hz : z ∈ K) (hd : Function.Injective z) {i : ι} (hi : z i ≠ 0)
    (hirr : Irrational (f ‖z i‖)) :
    ∃ y : ι → ℂ, Function.Injective y ∧ ∀ p : ℂ, Function.update y i p ∈ K := by
  let g := logisticTurns (· ^ 2) s n R h
  have hcg : Continuous g := continuous_logisticTurns (continuous_id.pow 2) hn _ _ _
  have hig : InjOn g (Ioi 0) := injOn_logisticTurns
    (fun _ ha _ hb he ↦ (sq_eq_sq₀ ha.le hb.le).mp he) hs hn hh
  obtain ⟨y, _, hdy, hy, hC⟩ := exists_right_circle_of_irrational hK hL hT hcf hif hs hn hh
    hz hd (norm_pos_iff.mpr hi) hirr
  exact ⟨y, hdy, fibre_of_right_circle hK hL hT hcf hcg hif hig
    (fun he ↦ by rw [he, sub_self, norm_zero] at hy; exact (not_lt_of_ge zero_le_one) hy) hC⟩

omit [DecidableEq ι] in
/-- An irrational right turn at a noncentral point yields a configuration
with an irrational left turn at that coordinate and preserves distinctness. -/
theorem exists_left_irrational_of_right (hK : IsClosed K)
    (hT : MapsTo (fun y j ↦ twist 1 g (y j)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (hz : z ∈ K) (hd : Function.Injective z)
    {i : ι} (hi : z i ≠ 1) (hirr : Irrational (g ‖z i - 1‖)) :
    ∃ y ∈ K, Function.Injective y ∧ y i ≠ 0 ∧ Irrational (f ‖y i‖) := by
  obtain ⟨w, _, _, hw, hwi⟩ := exists_twist_orbit_curve_of_irrational_turn 1 g z i hirr
  have hsub : closure (range (fun (n : ℕ) j ↦ (twist 1 g)^[n] (z j))) ⊆ K := by
    refine closure_minimal (range_subset_iff.mpr fun m ↦ ?_) hK
    induction m with
    | zero => exact hz
    | succ m ih => simpa only [Function.iterate_succ_apply'] using hT ih
  have hhold (F : (ι → ℂ) → ℝ) (hF : Continuous F)
      (h : ∀ n : ℕ, F (fun j ↦ (twist 1 g)^[n] (z j)) = F z) (t : ℝ) : F (w t) = F z :=
    closure_minimal (t := F ⁻¹' {F z}) (range_subset_iff.mpr h)
      (isClosed_singleton.preimage hF) (hw t)
  have hn (t : ℝ) (j : ι) : ‖w t j - 1‖ = ‖z j - 1‖ :=
    hhold (fun y ↦ ‖y j - 1‖) (by fun_prop) (fun m ↦ by
      simp only [iterate_twist, add_sub_cancel_left, norm_mul, norm_phase, one_mul]) t
  have hd' (t : ℝ) : Function.Injective (w t) := by
    intro j l he
    have heq : ‖z j - 1‖ = ‖z l - 1‖ := by rw [← hn t j, ← hn t l, he]
    have hv := hhold (fun y ↦ ‖y j - y l‖) (by fun_prop) (fun m ↦ by
      simp only [iterate_twist, heq, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_phase,
        one_mul, sub_sub_sub_cancel_right]) t
    exact hd (sub_eq_zero.mp (norm_eq_zero.mp (by rwa [he, sub_self, norm_zero, eq_comm] at hv)))
  let F (_ : Unit) (u : Circle) := f ‖rotation 1 u (z i)‖
  let b (q : Option ℚ) : ℝ := q.elim (f 0) Rat.cast
  have hdense := SigmoidPoles.dense_of_local_relations F b (fun _ ↦ False)
    (fun _ ↦ hcf.comp (continuous_rotation_left 1 (z i)).norm) (fun u _ q hm ↦ by
      apply arc_turn_varies (c := 1) (d := 0) one_ne_zero hi hif u
      filter_upwards [hm] with v hv
      simpa only [F, sub_zero] using hv.trans hm.self_of_nhds.symm)
  obtain ⟨u, hu⟩ := hdense.nonempty
  obtain ⟨t, ht⟩ := exists_phase_eq u
  have he : w t i = rotation 1 u (z i) := by rw [hwi, ht, rotation]
  refine ⟨w t, hsub (hw t), hd' t, ?_, ?_⟩
  · intro he'
    exact hu () none (by simp [F, b, ← he, he'])
  · rintro ⟨q, hq⟩
    exact hu () (some q) (by simpa only [F, b, Option.elim, ← he] using hq.symm)

end TDCSG.Smoothing.SigmoidSweep

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SliceRelation

/-!
# Separate inward tests at the two ends of a slice

Translate the origin of every interval by the same amount before applying a rational-linear
velocity. An endpoint with slack may stay fixed. On an infinite critical walk it is impossible
to move all recurrent endpoints strictly inward, even in a translated coordinate system.
-/

public section

namespace TDCSG.CriticalRadius

open Complex Filter Set
open scoped Real Topology

/-- The walk visits height `y` arbitrarily late and arbitrarily close to the indicated
endpoint of its slice. The right endpoint is the one in the direction of `V`. -/
@[expose] def RecurrentSliceEndpoint (r : ℝ) (p V : ℂ) (a : ℕ → ℂ) (y : ℝ)
    (right : Bool) : Prop :=
  ∀ ε > 0, ∃ᶠ i in atTop, ((a i - p) / V).im = y ∧
    √(r ^ 2 - y ^ 2) - ε < if right then ((a i - p) / V).re else -((a i - p) / V).re

namespace IntervalSystem

variable {ι κ : Type*} (G : IntervalSystem ι κ)

private theorem infinite_comp_move {E F : Set (κ × ℝ)} {u : ι × ℝ}
    (hu : (G.comp E u).Infinite) {s : ℝ} (h : ∀ p ∈ E, move s p ∈ F) :
    (G.comp F (move s u)).Infinite := by
  refine (hu.image (move_injective s).injOn).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  exact Reach.move hv h

/-- Translate the windows by `γ` and apply a weakly inward velocity. If each endpoint
touching its outer bound moves strictly, an infinite component survives a uniform erosion
of the outer windows. -/
theorem exists_erosion_of_translated_inward [Finite ι] [Finite κ]
    (b : ι → ℝ) (γ : ℝ) (D : ℝ →ₗ[ℚ] ℝ) (hD : ∀ x, IsAlgebraic ℚ x → D x = 0)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hl : ∀ i, -b i ≤ G.lo i ∧ 0 ≤ D (G.lo i + γ) ∧
      (-b i = G.lo i → 0 < D (G.lo i + γ)))
    (hu : ∀ i, G.hi i ≤ b i ∧ D (G.hi i + γ) ≤ 0 ∧
      (G.hi i = b i → D (G.hi i + γ) < 0))
    (hinf : ∃ v, (G.comp (G.edges 0) v).Infinite) :
    let H := { G with lo := fun i ↦ -b i, hi := b }
    ∃ t > 0, ∃ v, (H.comp (H.edges t) v).Infinite := by
  intro H
  let F := { G with lo := fun i ↦ G.lo i + γ, hi := fun i ↦ G.hi i + γ }
  have hmove (v : ι × ℝ) (hv : G.Active 0 v) : F.Active 0 (move γ v) := by
    simp only [F, Active, move, add_zero, sub_zero] at hv ⊢
    exact ⟨add_le_add_left hv.1 _, add_le_add_left hv.2 _⟩
  have hF : F.WeakInward D := ⟨hD, fun i ↦ (hl i).2.1, fun i ↦ (hu i).2.1⟩
  obtain ⟨v, hv⟩ := hinf
  have hinf' : (F.comp (F.edges 0) (move γ v)).Infinite := by
    refine G.infinite_comp_move hv (F := F.edges 0) ?_
    intro p hp
    change G.Active 0 (G.left p) ∧ G.Active 0 (G.right p) at hp
    change F.Active 0 (G.left (move γ p)) ∧ F.Active 0 (G.right (move γ p))
    rw [left_move, right_move]
    exact ⟨hmove _ hp.1, hmove _ hp.2⟩
  obtain ⟨s, hs, u, hu'⟩ :=
    F.exists_pos_infinite_component_of_weakInward hF ha ⟨_, hinf'⟩
  let A := F.deform D s
  have hlo (i : ι) : -b i < A.lo i - γ := by
    change -b i < G.lo i + γ + s * D (G.lo i + γ) - γ
    rcases (hl i).1.lt_or_eq with h | h
    · linarith only [h, mul_nonneg hs.le (hl i).2.1]
    · linarith only [h, mul_pos hs ((hl i).2.2 h)]
  have hhi (i : ι) : A.hi i - γ < b i := by
    change G.hi i + γ + s * D (G.hi i + γ) - γ < b i
    rcases (hu i).1.lt_or_eq with h | h
    · linarith only [h, mul_nonpos_of_nonneg_of_nonpos hs.le (hu i).2.1]
    · linarith only [h, mul_neg_of_pos_of_neg hs ((hu i).2.2 h)]
  have hgap : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, t < A.lo i - γ - -b i ∧ t < b i - (A.hi i - γ) :=
    eventually_all.mpr fun i ↦ (eventually_lt_nhds (sub_pos.mpr (hlo i))).and
      (eventually_lt_nhds (sub_pos.mpr (hhi i)))
  obtain ⟨t, ht, ht'⟩ := ((hgap.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  have hback (w : ι × ℝ) (hw : A.Active 0 w) : H.Active t (move (-γ) w) := by
    simp only [Active, add_zero, sub_zero] at hw
    change -b w.1 + t ≤ w.2 + -γ ∧ w.2 + -γ ≤ b w.1 - t
    exact ⟨by linarith only [(ht w.1).1, hw.1], by linarith only [(ht w.1).2, hw.2]⟩
  refine ⟨t, ht', move (-γ) u, A.infinite_comp_move hu' (F := H.edges t) ?_⟩
  intro p hp
  change H.Active t (A.left (move (-γ) p)) ∧ H.Active t (A.right (move (-γ) p))
  rw [left_move, right_move]
  exact ⟨hback _ hp.1, hback _ hp.2⟩

end IntervalSystem


-- At an endpoint with slack choose a nearby bound which is rational in the translated
-- coordinates. This endpoint stays fixed throughout the deformation.
private theorem exists_endpoint_bound {x y : ℕ → ℝ} {w : ℝ → ℝ}
    (hf : (range y).Finite) (hb : ∀ i, x i ≤ w (y i))
    (γ : ℝ) (D : ℝ →ₗ[ℚ] ℝ) (hD : ∀ t, IsAlgebraic ℚ t → D t = 0)
    (hvel : ∀ z ∈ range y, 0 < w z →
      (∀ ε > 0, ∃ᶠ i in atTop, y i = z ∧ w z - ε < x i) → D (w z + γ) < 0) :
    ∃ b : ℝ → ℝ, (∀ᶠ i in atTop, x i ≤ b (y i)) ∧
      ∀ z ∈ range y, 0 < w z → b z ≤ w z ∧ D (b z + γ) ≤ 0 ∧
        (b z = w z → D (b z + γ) < 0) := by
  have h (z : ℝ) : ∃ b : ℝ, (∀ᶠ i in atTop, y i = z → x i ≤ b) ∧
      (z ∈ range y → 0 < w z → b ≤ w z ∧ D (b + γ) ≤ 0 ∧ (b = w z → D (b + γ) < 0)) := by
    by_cases hz : ∀ ε > 0, ∃ᶠ i in atTop, y i = z ∧ w z - ε < x i
    · refine ⟨w z, Eventually.of_forall fun i hi ↦ hi ▸ hb i, fun hy hw ↦ ?_⟩
      exact ⟨le_rfl, (hvel z hy hw hz).le, fun _ ↦ hvel z hy hw hz⟩
    push Not at hz
    obtain ⟨ε, hε, hev⟩ := hz
    obtain ⟨q, hl, hu⟩ := exists_rat_btwn (sub_lt_self (w z + γ) hε)
    have hq : (q : ℝ) - γ < w z := sub_lt_iff_lt_add.mpr hu
    refine ⟨q - γ, hev.mono fun i hi hy ↦ ?_, fun _ _ ↦ ⟨hq.le, ?_, fun he ↦ (hq.ne he).elim⟩⟩
    · linarith only [hl, hi hy]
    · rw [sub_add_cancel, hD _ (isAlgebraic_ratCast ℚ q)]
  choose b hev hspec using h
  exact ⟨b, (hf.eventually_all.mpr fun z _ ↦ hev z).mono fun i hi ↦
    hi _ (mem_range_self i) rfl, fun z ↦ hspec z⟩

/-- Even after a common longitudinal translation, some recurrent endpoint of positive
half-width cannot move strictly inward under a rational-linear velocity fixing algebraic
numbers. -/
theorem exists_nonneg_velocity_recurrent_slice_endpoint {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (γ : ℝ) (D : ℝ →ₗ[ℚ] ℝ) (hD : ∀ t, IsAlgebraic ℚ t → D t = 0) :
    ∃ z : ℝ, z ^ 2 < criticalRadius n ^ 2 ∧ ∃ right : Bool,
      RecurrentSliceEndpoint (criticalRadius n) p V a z right ∧
        0 ≤ D (√(criticalRadius n ^ 2 - z ^ 2) + if right then γ else -γ) := by
  by_contra! hneg
  let r := criticalRadius n
  let w (z : ℝ) := √(r ^ 2 - z ^ 2)
  let x (i : ℕ) := ((a i - p) / V).re
  let y (i : ℕ) := ((a i - p) / V).im
  have hw (i : ℕ) : |x i| ≤ w (y i) := abs_re_div_le_slice_halfWidth hV (hactive i)
  have hlt (z : ℝ) (hz : 0 < w z) : z ^ 2 < r ^ 2 := sub_pos.mp (Real.sqrt_pos.mp hz)
  obtain ⟨l, hel, hl⟩ := exists_endpoint_bound (x := fun i ↦ -x i) (w := w) hf
    (fun i ↦ (neg_le_abs _).trans (hw i)) (-γ) D hD
    (fun z _ hz he ↦ hneg z (hlt z hz) false he)
  obtain ⟨u, heu, hu⟩ := exists_endpoint_bound (x := x) (w := w) hf
    (fun i ↦ (le_abs_self _).trans (hw i)) γ D hD
    (fun z _ hz he ↦ hneg z (hlt z hz) true he)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hel.and heu)
  obtain ⟨b, d, hray, hb, hstrict, hsub⟩ :=
    exists_strict_switch_ray_in_tail hn hinf hcenter hactive hstep N
  have hf' : (range fun i ↦ ((b i - p) / V).im) ⊆ range y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, -, hj, -⟩ := hsub i
    exact ⟨j, congrArg (fun z ↦ ((z - p) / V).im) hj⟩
  have hbounds (i : ℕ) :
      ((b i - p) / V).re ∈ Icc (-l ((b i - p) / V).im) (u ((b i - p) / V).im) := by
    obtain ⟨j, hj, he, -⟩ := hsub i
    rw [← he]
    exact ⟨neg_le.mpr (hN j hj).1, (hN j hj).2⟩
  obtain ⟨ι, κ, hι, hκ, G, height, center, hheight, -, hc, hlo, hhi, ha, hswitch,
      v, hv, -⟩ := exists_slice_interval_system_of_bounds hn hV hb hray.center hray.active
        hray.step (hf.subset hf') (fun z ↦ -l z) u hbounds
  have hm (i : ι) : height i ∈ range y := by
    obtain ⟨j, hj⟩ := hheight i
    exact hf' ⟨j, hj.symm⟩
  have hs (i : ι) : height i ^ 2 < r ^ 2 := by
    obtain ⟨j, hj⟩ := hheight i
    rw [hj]
    exact slice_height_sq_lt hV (hstrict j)
  have hp (i : ι) : 0 < w (height i) := Real.sqrt_pos.mpr (sub_pos.mpr (hs i))
  have hleft (i : ι) : -w (height i) ≤ G.lo i ∧ 0 ≤ D (G.lo i + γ) ∧
      (-w (height i) = G.lo i → 0 < D (G.lo i + γ)) := by
    obtain ⟨hle, hle', hlt'⟩ := hl _ (hm i) (hp i)
    rw [hlo, show -l (height i) + γ = -(l (height i) + -γ) by abel, map_neg]
    exact ⟨neg_le_neg hle, neg_nonneg.mpr hle', fun he ↦ neg_pos.mpr (hlt' (neg_inj.mp he).symm)⟩
  have hright (i : ι) : G.hi i ≤ w (height i) ∧ D (G.hi i + γ) ≤ 0 ∧
      (G.hi i = w (height i) → D (G.hi i + γ) < 0) := by
    rw [hhi]
    exact hu _ (hm i) (hp i)
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  obtain ⟨t, ht, v', hv'⟩ := G.exists_erosion_of_translated_inward (fun i ↦ w (height i)) γ D
    hD (ha hVa) hleft hright ⟨v, hv⟩
  let H := { G with lo := fun i ↦ -w (height i), hi := fun i ↦ w (height i) }
  exact (lt_irrefl r) (H.criticalRadius_lt_of_eroded_slices (dist_nonneg.trans (hactive 0))
    hV height center w hs hc (fun _ ↦ le_rfl) rfl rfl hswitch ht hv')

end TDCSG.CriticalRadius

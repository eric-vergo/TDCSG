/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameEndpoints
import TDCSG.CriticalRadius.ParallelSlices
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.FrameSet

/-!
# Translation endpoints dense in a segment

If the small frame shifts at an infinite orbit lie on one line, a normalized switch walk
visits finitely many parallel slices. Each vertex in its interval component gives a reachable
translation. Restricting a dense slice to an open interval before taking its closure keeps
the approximating endpoints on the resulting closed segment.
-/

public section

open Complex Metric Relation Set TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Family

/-- When small shifts fail to span the plane, the sufficiently short ones all lie
along a common unit direction. -/
theorem exists_direction_of_not_hasSmallFrameBasis {n : ℕ} {R : ℝ} {x : ℂ}
    (hn : n ≠ 0) (hx : (orbit n n R R x).Infinite) (hb : ¬ HasSmallFrameBasis n R x) :
    ∃ (V : ℂ) (δ : ℝ), ‖V‖ = 1 ∧ 0 < δ ∧
      ∀ v : ℂ, FrameShift n R x v → ‖v‖ < δ → (v / V).im = 0 := by
  unfold HasSmallFrameBasis at hb
  push Not at hb
  obtain ⟨ε, hε, hε'⟩ := hb
  obtain ⟨u, hu, hu₀, huε⟩ := exists_nonzero_frameShift_norm_lt hn hx (half_pos hε)
  refine ⟨u / (‖u‖ : ℂ), ε / 2, ?_, half_pos hε, fun v hv hvε ↦ ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hu₀)]
  · have hdet := hε' u v hu hv (by linarith)
    have h : (v / u).im = 0 := by
      rw [div_im, ← sub_div, show v.im * u.re - v.re * u.im = 0 by
        unfold determinant at hdet
        linarith, zero_div]
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_im, h, ofReal_im]
    ring

/-- If small shifts are parallel to a fixed direction, the bounded positions of
a switch walk with reachable translation frames have only finitely many heights. -/
theorem finite_switch_heights {n : ℕ} {R δ : ℝ} {x V : ℂ} {a c : ℕ → ℂ}
    (hδ : 0 < δ) (hdir : ∀ v : ℂ, FrameShift n R x v → ‖v‖ < δ → (v / V).im = 0)
    (hc : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (ha : ∀ i, dist x (a i) ≤ R) (hf : ∀ i, ReachableFrame n R x (1, c i - a i)) :
    (range fun i ↦ ((a i - x) / V).im).Finite := by
  obtain ⟨B, -, hB, hcover⟩ := (isCompact_closedBall x R).finite_cover_balls (half_pos hδ)
  have hball (i : ℕ) : ∃ z ∈ B, a i ∈ ball z (δ / 2) := by
    obtain ⟨z, hz, hmem⟩ :=
      mem_iUnion₂.mp (hcover (mem_closedBall.mpr ((dist_comm _ _).trans_le (ha i))))
    exact ⟨z, hz, hmem⟩
  choose z hz haz using hball
  let label (i : ℕ) := (z i, c i)
  have hlabel : (range label).Finite := by
    refine (hB.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨hz i, hc i⟩
  let : Finite (range label) := hlabel.to_subtype
  let height (i : ℕ) := ((a i - x) / V).im
  apply (finite_range fun b : range label ↦ height (rangeSplitting label b)).subset
  rintro _ ⟨j, rfl⟩
  let i := rangeSplitting label (rangeFactorization label j)
  have heq : label i = label j := apply_rangeSplitting label _
  have hzc : z i = z j := congrArg Prod.fst heq
  have hcc : c i = c j := congrArg Prod.snd heq
  have hsmall : ‖a i - a j‖ < δ := by
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (a i) (z i) + dist (z i) (a j) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (mem_ball.mp (haz i))
        (by rw [hzc, dist_comm]; exact mem_ball.mp (haz j))
      _ = δ := add_halves _
  have hshift : FrameShift n R x (a i - a j) := by
    refine ⟨1, c i - a i, hf i, ?_⟩
    rw [hcc, one_mul, sub_add_sub_cancel]
    exact hf j
  refine ⟨rangeFactorization label j, ?_⟩
  change ((a i - x) / V).im = ((a j - x) / V).im
  rw [← sub_eq_zero, ← sub_im, ← sub_div, sub_sub_sub_cancel_right]
  exact hdir _ hshift hsmall

private theorem exists_segment_of_dense_interval {E : Set ℂ} {A : Set ℝ}
    (f : ℝ →ᵃ[ℝ] ℂ) (hcont : Continuous f) (hinj : Function.Injective f)
    (hmap : MapsTo f A E) {l u : ℝ} (hlu : l < u) (hd : Ioo l u ⊆ closure A) :
    ∃ p q : ℂ, p ≠ q ∧ segment ℝ p q ⊆ closure (E ∩ segment ℝ p q) := by
  have hI : Icc l u ⊆ closure (Ioo l u ∩ A) := by
    rw [← closure_Ioo hlu.ne]
    exact closure_minimal (fun _ hx ↦ isOpen_Ioo.inter_closure ⟨hx, hd hx⟩) isClosed_closure
  refine ⟨f l, f u, hinj.ne hlu.ne, ?_⟩
  rw [← image_segment, segment_eq_Icc hlu.le]
  refine (image_mono hI).trans ((image_closure_subset_closure_image hcont).trans
    (closure_mono ?_))
  rintro _ ⟨t, ⟨ht, hA⟩, rfl⟩
  exact ⟨hmap hA, mem_image_of_mem _ (Ioo_subset_Icc_self ht)⟩

/-- If the arbitrarily small shifts at an infinite orbit fail to span the plane, then the
endpoints of valid words with a common rotation factor are dense on a nontrivial segment. -/
theorem exists_segment_frameEndpoints_of_not_hasSmallFrameBasis {n : ℕ} {R : ℝ} {x : ℂ}
    (hn : n ≠ 0) (hx : (orbit n n R R x).Infinite) (hb : ¬ HasSmallFrameBasis n R x) :
    ∃ p q α : ℂ, p ≠ q ∧ ‖α‖ = 1 ∧
      segment ℝ p q ⊆ closure (frameEndpoints n R x α ∩ segment ℝ p q) := by
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hx hb
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn hx
  have hfin := finite_switch_heights hδ hdir hc hactive
    (reachableFrame_of_normalized_switch_walk hn hzero hc hactive hstep)
  obtain ⟨ι, κ, hι, hκ, G, height, center, -, hle, hcent, hlo, hhi, -, hswitch, v, hv, hv₀⟩ :=
    exists_slice_interval_system hn hV ha hc hactive hstep hfin
  let geom := sliceGeometry V height
  let pos (w : ι × ℝ) := x + geom w
  have hnorm (w : ι × ℝ) (hw : G.Active 0 w) : dist x (pos w) ≤ R := by
    rw [IntervalSystem.Active, hlo, hhi, add_zero, sub_zero] at hw
    rw [show pos w = x + geom w from rfl, dist_self_add_right]
    exact (dist_zero_left _).symm.trans_le
      (sliceGeometry_dist_zero_le hV (dist_nonneg.trans (hactive 0)) (hle w.1) (abs_le.mpr hw))
  have hreach (w : ι × ℝ) (hw : w ∈ G.comp (G.edges 0) v) :
      ReachableFrame n R x (1, center w.1 - pos w) := by
    change G.Reach (G.edges 0) v w at hw
    induction hw with
    | refl =>
      have he : center v.1 - pos v = 0 := by
        change center v.1 - (x + sliceGeometry V height v) = 0
        rw [hzero] at hv₀
        linear_combination hv₀
      rw [he]
      exact .one
    | tail _ hs ih =>
      obtain ⟨e, he, heq⟩ := hs
      obtain ⟨k, hk⟩ := hswitch e.1
      have hswitch' : exp (-(2 * π * I / n)) ^ k * (pos (G.right e) - pos (G.left e)) =
          center (G.right e).1 - center (G.left e).1 := by
        dsimp only [pos]
        rw [add_sub_add_left_eq_sub]
        exact hk e.2
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.switch hn (hcent _) (hcent _) (hnorm _ he.1) (hnorm _ he.2) ⟨k, hswitch'⟩
      · refine ih.switch hn (hcent _) (hcent _) (hnorm _ he.2) (hnorm _ he.1) ⟨k, ?_⟩
        linear_combination -hswitch'
  obtain ⟨i, l, u, hlu, hd⟩ := G.exists_Ioo_subset_closure_component_slice hv
  let P := center i - geom (i, 0)
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap P (P - V)
  have heval (t : ℝ) : f t = center i - geom (i, t) := by
    simp only [f, AffineMap.lineMap_apply_module', P, geom, sliceGeometry, linePoint,
      real_smul, ofReal_zero]
    ring
  have hcont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hinj : Function.Injective f := by
    have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
    intro s t h
    simp only [f, AffineMap.lineMap_apply_module', add_left_inj, show P - V - P = -V by abel] at h
    exact smul_left_injective ℝ (neg_ne_zero.mpr hV₀) h
  have hmap : MapsTo f (G.componentSlice 0 v i) (frameEndpoints n R x 1) := by
    intro t ht
    obtain ⟨w, hw, hg, -⟩ := exists_word_of_reachableFrame (hreach (i, t) ht)
    refine ⟨w, hw, fun z ↦ ?_⟩
    rw [hg, heval]
    change 1 * z + (center i - (x + geom (i, t))) = _
    ring
  obtain ⟨p, q, hpq, hs⟩ := exists_segment_of_dense_interval f hcont hinj hmap hlu hd
  exact ⟨p, q, 1, hpq, norm_one, hs⟩

end TDCSG.Family

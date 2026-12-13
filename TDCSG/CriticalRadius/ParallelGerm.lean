/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalGermReturns
public import TDCSG.CriticalRadius.ParallelSlices
import TDCSG.CriticalRadius.ReturnGerm
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord

/-!
# One-sided returns in parallel slice systems

One-sided paths in a parallel slice system lift to words valid on the corresponding germ of
the phase line. At a transcendental critical radius, a dense slice interval of a component
whose vertices avoid the endpoints has an infinite germ with bounded additive values. Its
slice closures agree with the original component on every label.
-/

@[expose] public section

namespace TDCSG.CriticalRadius

open Complex Family Filter IntervalSystem Metric Relation Set
open scoped Real Topology

private theorem globalWord_replicate_turn (n : ℕ) (l : Letter) (k : ℕ) (z : ℂ) :
    globalWord n (List.replicate k l) z = l.center + l.factor n ^ k * (z - l.center) := by
  induction k generalizing z with
  | zero => simp [globalWord]
  | succ k ih =>
    rw [List.replicate_succ, globalWord, ih, Letter.glob, add_sub_cancel_left, pow_succ, mul_assoc]

private theorem wordValid_replicate_turn {n : ℕ} {r : ℝ} {l : Letter} {z : ℂ}
    (k : ℕ) (hz : z ∈ closedBall l.center r) : WordValid n r (List.replicate k l) z z := by
  induction k generalizing z with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ]
    have hnext : l.glob n z ∈ closedBall l.center r := by
      rwa [mem_closedBall, l.dist_glob n, ← mem_closedBall]
    exact ⟨hz, hz, ih hnext⟩

/-- A finite path in a parallel slice germ is represented by a single physical word. The
global word sends the translated start to the translated endpoint at every phase shift, and
the disk tests hold for all sufficiently small shifts in the direction of the germ. -/
theorem exists_word_of_parallel_germ_reach {ι κ : Type*} {n : ℕ} {r : ℝ} {V : ℂ}
    (G : IntervalSystem ι κ) (height : ι → ℝ) (center : ι → ℂ)
    (hcent : ∀ i, center i ∈ CosetWalk.DiskCenter)
    (hnorm : ∀ w, G.Active 0 w → dist 0 (sliceGeometry V height w) ≤ r)
    (hswitch : ∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
      (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
        center (G.dst e) - center (G.src e))
    {positive : Bool} {u v : ι × ℝ} (huv : G.Reach (G.germEdges positive 0) u v) :
    let eval := fun w : ι × ℝ ↦ center w.1 - sliceGeometry V height w
    ∃ w : List Letter, (∀ s, globalWord n w (eval (move s u)) = eval (move s v)) ∧
      ∀ᶠ s in germFilter positive,
        WordValid n r w (eval (move s u)) (eval (move s u)) := by
  classical
  let eval := fun w : ι × ℝ ↦ center w.1 - sliceGeometry V height w
  change ∃ w : List Letter, (∀ s, globalWord n w (eval (move s u)) = eval (move s v)) ∧
    ∀ᶠ s in germFilter positive, WordValid n r w (eval (move s u)) (eval (move s u))
  have hdist (w : ι × ℝ) : dist (eval w) (center w.1) = dist 0 (sliceGeometry V height w) := by
    rw [dist_eq_norm, dist_zero_left,
      show eval w - center w.1 = -sliceGeometry V height w by dsimp [eval]; ring, norm_neg]
  have hletter (i : ι) : ∃ l : Letter, l.center = center i ∧
      l.factor n = exp (-(2 * π * I / n)) := by
    have hc : center i = leftCenter ∨ center i = rightCenter := by
      simpa only [CosetWalk.DiskCenter, mem_insert_iff, mem_singleton_iff] using hcent i
    rcases hc with hc | hc
    · exact ⟨.a, hc.symm, rfl⟩
    · exact ⟨.b, hc.symm, rfl⟩
  choose letter hcenter hfactor using hletter
  have hword {u v : ι × ℝ} (hstep : G.Step (G.germEdges positive 0) u v) :
      ∃ w : List Letter, (∀ s, globalWord n w (eval (move s u)) = eval (move s v)) ∧
      ∀ᶠ s in germFilter positive, WordValid n r w (eval (move s u)) (eval (move s u)) := by
    obtain ⟨⟨e, z⟩, hz, hends⟩ := hstep
    obtain ⟨k, hk⟩ := hswitch e
    let f := List.replicate k (letter (G.src e))
    let g := List.replicate k (letter (G.dst e))
    have hrot (s : ℝ) : globalWord n f (eval (move s (G.left (e, z)))) =
        globalWord n g (eval (move s (G.right (e, z)))) := by
      rw [← left_move, ← right_move]
      simp only [f, g, globalWord_replicate_turn, hcenter, hfactor, eval]
      change center (G.src e) + _ * (center (G.src e) -
        sliceGeometry V height (G.left (e, z + s)) - center (G.src e)) =
          center (G.dst e) + _ * (center (G.dst e) -
            sliceGeometry V height (G.right (e, z + s)) - center (G.dst e))
      linear_combination hk (z + s)
    have htests : ∀ᶠ s in germFilter positive,
        WordValid n r f (eval (move s (G.left (e, z)))) (eval (move s (G.left (e, z)))) ∧
        WordValid n r g (eval (move s (G.right (e, z)))) (eval (move s (G.right (e, z)))) := by
      filter_upwards [G.eventually_mem_edges_move_of_mem_germEdges positive 0 hz] with s hs
      have hL : G.Active 0 (move s (G.left (e, z))) := by
        simpa only [left_move, mem_ofPred_eq] using hs.1
      have hR : G.Active 0 (move s (G.right (e, z))) := by
        simpa only [right_move, mem_ofPred_eq] using hs.2
      refine ⟨wordValid_replicate_turn k ?_, wordValid_replicate_turn k ?_⟩
      · rw [mem_closedBall, hcenter, ← show (move s (G.left (e, z))).1 = G.src e from rfl, hdist]
        exact hnorm _ hL
      · rw [mem_closedBall, hcenter, ← show (move s (G.right (e, z))).1 = G.dst e from rfl, hdist]
        exact hnorm _ hR
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨f ++ g.reverse.map inverseLetter, fun s ↦ ?_, ?_⟩
      · rw [globalWord_append, hrot, globalWord_reverse_inverse]
      · exact htests.mono fun s hs ↦ (wordValid_append_iff _ _ _).mpr
          ⟨hs.1, hrot s ▸ wordValid_reverse_inverse hs.2⟩
    · refine ⟨g ++ f.reverse.map inverseLetter, fun s ↦ ?_, ?_⟩
      · rw [globalWord_append, ← hrot, globalWord_reverse_inverse]
      · exact htests.mono fun s hs ↦ (wordValid_append_iff _ _ _).mpr
          ⟨hs.2, (hrot s).symm ▸ wordValid_reverse_inverse hs.1⟩
  induction huv with
  | refl => exact ⟨[], fun _ ↦ rfl, Eventually.of_forall fun _ ↦ trivial⟩
  | @tail v w _ hstep ih =>
    obtain ⟨f, hf, hfvalid⟩ := ih
    obtain ⟨g, hg, hgvalid⟩ := hword hstep
    refine ⟨f ++ g, fun s ↦ ?_, ?_⟩
    · rw [globalWord_append, hf, hg]
    · filter_upwards [hfvalid, hgvalid] with s hfs hgs
      exact (wordValid_append_iff _ _ _).mpr ⟨hfs, (hf s).symm ▸ hgs⟩

/-- At a transcendental critical radius, an interval in the closure of an infinite switch
component has an infinite one-sided germ whose returns to a prescribed interior interval
have additive values bounded above by the initial value. -/
theorem exists_infinite_germ_with_no_increasing_return_of_parallel_system
    {ι κ : Type*} [Finite κ] {n : ℕ} (hn : n ≠ 0)
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) (hr₀ : 0 ≤ criticalRadius n)
    {V : ℂ} (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) (G : IntervalSystem ι κ)
    {height : ι → ℝ} {center : ι → ℂ}
    (hle : ∀ i, height i ^ 2 ≤ criticalRadius n ^ 2)
    (hcent : ∀ i, center i ∈ CosetWalk.DiskCenter)
    (hlo : G.lo = (fun i ↦ -√(criticalRadius n ^ 2 - height i ^ 2)))
    (hhi : G.hi = (fun i ↦ √(criticalRadius n ^ 2 - height i ^ 2)))
    (hswitch : ∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
      (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
        center (G.dst e) - center (G.src e))
    {u : ι × ℝ} (hinf : (G.comp (G.edges 0) u).Infinite) {i : ι} {A a b B : ℝ}
    (hsub : Ioo A B ⊆ closure (G.componentSlice 0 u i))
    (hAa : A < a) (hab : a < b) (hbB : b < B) (h : ℝ →+ ℝ) :
    ∃ x ∈ Ioo A B, ∃ positive : Bool,
      (G.comp (G.germEdges positive 0) (i, x)).Infinite ∧
      ∀ z ∈ Ioo a b, (i, z) ∈ G.comp (G.germEdges positive 0) (i, x) → h z ≤ h x := by
  classical
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hnorm (w : ι × ℝ) (hw : G.Active 0 w) : dist 0 (sliceGeometry V height w) ≤
      criticalRadius n := by
    change G.lo w.1 + 0 ≤ w.2 ∧ w.2 ≤ G.hi w.1 - 0 at hw
    rw [hlo, hhi, add_zero, sub_zero] at hw
    exact sliceGeometry_dist_zero_le hV hr₀ (hle w.1) (abs_le.mpr hw)
  by_contra! hfail
  let q := center i / (-V)
  let δ := q.re
  let y := height i + q.im
  have hchart (x : ℝ) : -V * linePoint (x + δ) y = center i - sliceGeometry V height (i, x) := by
    have hq : -V * q = center i := by
      dsimp only [q]
      rw [mul_comm, div_mul_cancel₀ _ (neg_ne_zero.mpr hV₀)]
    have hphase : linePoint (x + δ) y = linePoint x (height i) + q := by
      conv_rhs => rw [← Complex.re_add_im q]
      simp only [δ, y, linePoint, ofReal_add]
      ring
    rw [hphase, mul_add, hq, sliceGeometry]
    ring
  apply hr
  refine IntervalWalk.isAlgebraic_criticalRadius_of_positive_word_return_germs hn
    (neg_ne_zero.mpr hV₀) hVa.neg h (y := y) (A := A + δ) (a := a + δ) (b := b + δ)
    (B := B + δ) (add_lt_add_left hAa _) (add_le_add_left hab.le _) (add_lt_add_left hbB _) ?_
  intro x hx positive
  let x₀ := x - δ
  have hx₀ : x₀ ∈ Ioo A B := ⟨lt_sub_iff_add_lt.mpr hx.1, sub_lt_iff_lt_add.mpr hx.2⟩
  have heq : x₀ + δ = x := sub_add_cancel _ _
  obtain ⟨z, hz, hreach, hlt⟩ := hfail x₀ hx₀ positive
    (G.germ_comp_infinite_of_Ioo_subset_closure_componentSlice hinf hsub hx₀ positive)
  obtain ⟨w, hw, hvalid⟩ := exists_word_of_parallel_germ_reach G height center hcent hnorm hswitch
    (show G.Reach (G.germEdges positive 0) (i, x₀) (i, z) from hreach)
  have hw' (s : ℝ) : globalWord n w (-V * linePoint (s + (x₀ + δ)) y) =
      -V * linePoint (s + (z + δ)) y := by
    rw [show s + (x₀ + δ) = x₀ + s + δ by ring, show s + (z + δ) = z + s + δ by ring,
      hchart, hchart]
    exact hw s
  obtain ⟨_, hglob⟩ := IntervalWalk.globalWord_translation_of_endpoints hn (neg_ne_zero.mpr hV₀)
    (show (0 : ℝ) ≠ 1 from zero_ne_one) (hw' 0) (hw' 1)
  have hfilter : germFilter positive ≤ 𝓝 (0 : ℝ) := by
    cases positive <;> exact nhdsWithin_le_nhds
  have hnear : ∀ᶠ s in germFilter positive, z + s ∈ Ioo a b := by
    have hcont : Continuous (fun s : ℝ ↦ z + s) := continuous_const.add continuous_id
    have htendsto : Tendsto (fun s : ℝ ↦ z + s) (germFilter positive) (𝓝 z) := by
      simpa only [add_zero] using hcont.continuousAt.tendsto.mono_left hfilter
    exact htendsto.eventually (isOpen_Ioo.mem_nhds hz)
  refine ⟨w, z - x₀, by rwa [map_sub, sub_pos], ?_, ?_⟩
  · simpa only [show z + δ - (x₀ + δ) = z - x₀ by ring] using hglob
  · change ∀ᶠ s in germFilter positive, _
    filter_upwards [hvalid, hnear] with s hv hs
    have he : x + s = x₀ + s + δ := by rw [← heq]; ring
    refine ⟨?_, ?_⟩
    · rwa [he, hchart]
    · rw [show x + s + (z - x₀) = z + s + δ by rw [← heq]; ring]
      exact ⟨add_le_add_left hs.1.le _, add_le_add_left hs.2.le _⟩

/-- An infinite parallel slice walk at a transcendental critical radius yields an infinite
component avoiding the window endpoints. The one-sided germs on an open interval of its slice
closure share all its slice closures. For each additive function and interior return interval,
one of these germs has bounded additive values and visits the return interval infinitely often,
with additive values there at most the initial value. After adding a fixed constant for each
label, a germ with the same slice closures attains a global maximum at its root. -/
theorem exists_parallel_system_with_bounded_germ
    {n : ℕ} (hn : n ≠ 0) (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) {p V : ℂ}
    (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ CosetWalk.DiskCenter) (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (G : IntervalSystem ι κ)
      (height : ι → ℝ) (center : ι → ℂ),
      (∀ i, ∃ j, height i = ((a j - p) / V).im) ∧
      (∀ i, height i ^ 2 ≤ criticalRadius n ^ 2) ∧ (∀ i, center i ∈ CosetWalk.DiskCenter) ∧
      G.lo = (fun i ↦ -√(criticalRadius n ^ 2 - height i ^ 2)) ∧
      G.hi = (fun i ↦ √(criticalRadius n ^ 2 - height i ^ 2)) ∧
      (∀ e, IsAlgebraic ℚ (G.shift e)) ∧
      (∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
        (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
          center (G.dst e) - center (G.src e)) ∧
      ∃ (u v : ι × ℝ) (i : ι) (A B : ℝ), A < B ∧ (G.comp (G.edges 0) u).Infinite ∧
        center u.1 - sliceGeometry V height u = c 0 + (p - a 0) ∧
        (G.comp (G.edges 0) v).Infinite ∧
        (∀ w ∈ G.comp (G.edges 0) v, G.lo w.1 < w.2 ∧ w.2 < G.hi w.1) ∧
        Ioo A B ⊆ closure (G.componentSlice 0 v i) ∧
        (∀ x ∈ Ioo A B, ∀ positive : Bool, ∀ j,
          closure (G.componentSliceOf (G.germEdges positive 0) (i, x) j) =
            closure (G.componentSlice 0 v j)) ∧
        ∀ (h : ℝ →+ ℝ) {l r : ℝ}, A < l → l < r → r < B →
          ∃ x ∈ Ioo A B, ∃ positive : Bool,
            (G.comp (G.germEdges positive 0) (i, x)).Infinite ∧
            (G.componentSliceOf (G.germEdges positive 0) (i, x) i ∩ Ioo l r).Infinite ∧
            (∀ z ∈ Ioo l r, (i, z) ∈ G.comp (G.germEdges positive 0) (i, x) → h z ≤ h x) ∧
            ∃ M, (∀ w ∈ G.comp (G.germEdges positive 0) (i, x), h w.2 ≤ M) ∧
              ∀ offset : ι → ℝ, ∃ w : ι × ℝ, ∃ direction : Bool,
                (G.comp (G.germEdges direction 0) w).Infinite ∧
                (∀ j, closure (G.componentSliceOf (G.germEdges direction 0) w j) =
                  closure (G.componentSlice 0 v j)) ∧
                ∀ z ∈ G.comp (G.germEdges direction 0) w,
                  h z.2 + offset z.1 ≤ h w.2 + offset w.1 := by
  obtain ⟨ι, κ, hι, hκ, G, height, center, hheight, hle, hcent, hlo, hhi, hshift, hswitch,
    u, hu, hinit⟩ := exists_slice_interval_system hn hV hinf hcenter hactive hstep hf
  obtain ⟨v, hv, hstrict⟩ := G.exists_infinite_component_strict hu
  obtain ⟨i, A, B, hAB, hsub⟩ := G.exists_Ioo_subset_closure_component_slice hv
  have hcl (x : ℝ) (hx : x ∈ Ioo A B) (positive : Bool) (j : ι) :=
    G.closure_germ_component_slice_eq hv hstrict hsub hx positive j
  refine ⟨ι, κ, hι, hκ, G, height, center, hheight, hle, hcent, hlo, hhi, hshift hVa, hswitch,
    u, v, i, A, B, hAB, hu, hinit, hv, ?_, hsub, hcl, fun h _ _ hAl hlr hrB ↦ ?_⟩
  · simpa only [add_zero, sub_zero] using hstrict
  · obtain ⟨x, hx, positive, hginf, hupper⟩ :=
      exists_infinite_germ_with_no_increasing_return_of_parallel_system hn hr
        (dist_nonneg.trans (hactive 0)) hV hVa G hle hcent hlo hhi hswitch hv hsub hAl hlr hrB h
    have hpatch := Ioo_subset_Ioo hAl.le hrB.le
    obtain ⟨M, hM⟩ := G.exists_upper_bound_of_germ_return_patch hv hstrict (hcl x hx positive)
      hlr (hpatch.trans hsub) h hupper
    refine ⟨x, hx, positive, hginf,
      G.germ_component_slice_infinite_inter hv hstrict hsub hx hlr hpatch positive, hupper,
      M, hM, fun offset ↦ ?_⟩
    obtain ⟨N, hN⟩ := (finite_range offset).bddAbove
    refine G.exists_maximizing_germ_of_bddAbove hv hstrict hginf (hcl x hx positive) h offset
      ⟨M + N, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact add_le_add (hM w hw) (hN (mem_range_self w.1))

end TDCSG.CriticalRadius

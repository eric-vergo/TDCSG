/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SwitchWalk
public import TDCSG.ForMathlib.RadicalVelocity
import TDCSG.CriticalRadius.EnclosingDisk
import TDCSG.CriticalRadius.IntervalPersistence
import TDCSG.CriticalRadius.LineContacts
import Mathlib.Data.Finset.Max

/-!
# Switch walks on parallel slices

An infinite switch walk supported on finitely many parallel slices gives an infinite
component in a labelled interval graph. At a transcendental radius, the square root
endpoints of those intervals admit a rational-linear velocity that moves every window
inward. Persistence then gives an infinite physical orbit at a smaller radius.
-/

public section

namespace TDCSG.CriticalRadius

open Complex IntermediateField Relation Set
open scoped Real

/-- Moving the endpoints inward by positive `t` places all active slices in a smaller disk. -/
private theorem exists_lt_radius_of_shrunken_slices {ι : Type*} [Finite ι] [Nonempty ι]
    (y : ι → ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (hy : ∀ i, y i ^ 2 < r ^ 2) :
    ∃ s < r, ∀ i x, |x| ≤ √(r ^ 2 - y i ^ 2) - t → ‖linePoint x (y i)‖ ≤ s := by
  classical
  let := Fintype.ofFinite ι
  let b (i : ι) := √(r ^ 2 - y i ^ 2)
  let w (i : ι) := max 0 (b i - t)
  let radius (i : ι) := √(w i ^ 2 + y i ^ 2)
  have hw (i : ι) : 0 ≤ w i := le_max_left _ _
  have hb (i : ι) : 0 < b i := Real.sqrt_pos.2 (sub_pos.2 (hy i))
  have hsq (i : ι) : b i ^ 2 = r ^ 2 - y i ^ 2 := Real.sq_sqrt (sub_nonneg.2 (hy i).le)
  have hradius (i : ι) : 0 ≤ radius i := Real.sqrt_nonneg _
  have hradius_sq (i : ι) : radius i ^ 2 = w i ^ 2 + y i ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset ι) radius Finset.univ_nonempty
  refine ⟨radius j, ?_, fun i x hx ↦ ?_⟩
  · have hlt := (sq_lt_sq₀ (hw j) (hb j).le).2
      (max_lt (hb j) (sub_lt_self _ ht) : w j < b j)
    apply (sq_lt_sq₀ (hradius j) hr).1
    rw [hradius_sq]
    linarith [hsq j]
  · refine le_trans ?_ (hj i (Finset.mem_univ _))
    have hx' := (sq_le_sq₀ (abs_nonneg x) (hw i)).2 (hx.trans (le_max_right _ _))
    rw [sq_abs] at hx'
    apply (sq_le_sq₀ (norm_nonneg _) (hradius i)).1
    rw [← dist_zero_right, dist_linePoint_sq, zero_re, zero_im, sub_zero, sub_zero, hradius_sq]
    exact add_le_add_left hx' _

/-- A slice-wise injective evaluation that respects the edges sends an infinite component
into an infinite physical orbit. -/
private theorem infinite_GG_of_infinite_slice_component {ι κ : Type*} [Finite ι]
    (G : IntervalSystem ι κ) {n : ℕ} {s t : ℝ} {u : ι × ℝ}
    (hinf : (G.comp (G.edges t) u).Infinite) (eval : ι × ℝ → ℂ)
    (heval : ∀ i, Function.Injective (fun x ↦ eval (i, x)))
    (hedge : ∀ e ∈ G.edges t, eval (G.right e) ∈ orbit n n s s (eval (G.left e))) :
    Infinite (GG n n s s) := by
  have horbit (w : ι × ℝ) (hw : w ∈ G.comp (G.edges t) u) :
      eval w ∈ orbit n n s s (eval u) := by
    change G.Reach (G.edges t) u w at hw
    induction hw with
    | refl => exact mem_orbit_self _ _ _ _ _
    | tail _ hstep ih =>
      rw [← orbit_eq_of_mem ih]
      obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
      · exact hedge e he
      · rw [orbit_eq_of_mem (hedge e he)]
        exact mem_orbit_self _ _ _ _ _
  apply infinite_GG_of_infinite_orbit (p := eval u)
  intro hfin
  let f (w : ι × ℝ) : ι × ℂ := (w.1, eval w)
  have hfinj : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := congrArg Prod.fst h
    subst j
    exact Prod.ext rfl (heval i (congrArg Prod.snd h))
  exact hinf (((toFinite (univ : Set ι)).prod hfin).preimage hfinj.injOn |>.subset
    fun w hw ↦ ⟨mem_univ _, horbit w hw⟩)

/-- An infinite switch walk at the critical radius on finitely many parallel slices with
algebraic unit direction forces algebraicity over any field `K` containing the real
algebraic numbers and the squared slice heights. -/
theorem isAlgebraic_criticalRadius_over_of_parallel_slices (K : IntermediateField ℚ ℝ)
    (hK : ∀ x : ℝ, IsAlgebraic ℚ x → x ∈ K) {n : ℕ} (hn : n ≠ 0) {p V : ℂ}
    (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (hsq : ∀ i, ((a i - p) / V).im ^ 2 ∈ K) : IsAlgebraic K (criticalRadius n) := by
  classical
  by_contra hr
  have hr₀ : 0 ≤ criticalRadius n := dist_nonneg.trans (hactive 0)
  have hr₂ : Transcendental K (criticalRadius n ^ 2) :=
    fun h ↦ hr (IsAlgebraic.of_pow (n := 2) (by decide) h)
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  let x (i : ℕ) := ((a i - p) / V).re
  let y (i : ℕ) := ((a i - p) / V).im
  have hcoord (i : ℕ) : V * linePoint (x i) (y i) = a i - p := by
    rw [show linePoint (x i) (y i) = (a i - p) / V from re_add_im _, mul_comm,
      div_mul_cancel₀ _ hV₀]
  have hchart (i : ℕ) : x i ^ 2 + y i ^ 2 ≤ criticalRadius n ^ 2 := by
    have hdist : dist (linePoint (x i) (y i)) 0 ≤ criticalRadius n := by
      have h := hactive i
      rw [dist_comm, dist_eq_norm, ← hcoord, norm_mul, hV, one_mul, ← dist_zero_right] at h
      exact h
    simpa only [dist_linePoint_sq, zero_re, zero_im, sub_zero] using
      (sq_le_sq₀ dist_nonneg hr₀).2 hdist
  -- Keep the centres in the labels and the physical displacements in the edge types.
  let ι := ↥(range fun i ↦ (y i, c i))
  let label (i : ℕ) : ι := ⟨(y i, c i), mem_range_self i⟩
  let δ (i : ℕ) := a (i + 1) - a i
  let edge (i : ℕ) : ι × ι × ℂ := (label i, label (i + 1), δ i)
  let κ := ↥(range edge)
  have hlabels : (range fun i ↦ (y i, c i)).Finite :=
    (hf.prod ((finite_singleton rightCenter).insert leftCenter)).subset (by
      rintro _ ⟨i, rfl⟩
      exact ⟨mem_range_self i, hcenter i⟩)
  let : Finite ι := hlabels.to_subtype
  let : Nonempty ι := ⟨label 0⟩
  have hedges : (range edge).Finite :=
    ((toFinite (univ : Set ι)).prod ((toFinite (univ : Set ι)).prod
      (finite_range_switch_displacement hn hcenter hstep))).subset (by
      rintro _ ⟨i, rfl⟩
      exact ⟨mem_univ _, mem_univ _, mem_range_self i⟩)
  let : Finite κ := hedges.to_subtype
  let height (i : ι) := (i : ℝ × ℂ).1
  let center (i : ι) := (i : ℝ × ℂ).2
  have hsq' (i : ι) : height i ^ 2 ∈ K := by
    obtain ⟨_, j, rfl⟩ := i
    exact hsq j
  have hlt (i : ι) : height i ^ 2 < criticalRadius n ^ 2 := by
    have hle : height i ^ 2 ≤ criticalRadius n ^ 2 := by
      obtain ⟨_, j, rfl⟩ := i
      exact (le_add_of_nonneg_left (sq_nonneg (x j))).trans (hchart j)
    refine hle.lt_of_ne fun h ↦ hr₂ ?_
    rw [← h]
    exact isAlgebraic_algebraMap (⟨height i ^ 2, hsq' i⟩ : K)
  let b (i : ι) := √(criticalRadius n ^ 2 - height i ^ 2)
  let G : IntervalSystem ι κ :=
    { lo := fun i ↦ -b i
      hi := b
      src := fun e ↦ e.1.1
      dst := fun e ↦ e.1.2.1
      shift := fun e ↦ (e.1.2.2 / V).re }
  obtain ⟨D, hD₀, hD⟩ := exists_radical_velocity_over K hr₂
    (finite_range fun i ↦ height i ^ 2)
    (fun _ ⟨i, hi⟩ ↦ hi ▸ hsq' i) (fun _ ⟨i, hi⟩ ↦ hi ▸ hlt i)
  have hvel : G.Velocity D := by
    refine ⟨fun z hz ↦ hD₀ z (hK z hz), ?_, fun i ↦ hD _ (mem_range_self i)⟩
    intro i
    change D (-b i) = 1
    rw [map_neg, hD _ (mem_range_self i), neg_neg]
  -- The longitudinal shifts are projections of algebraic physical displacements.
  have hδ (i : ℕ) : IsAlgebraic ℚ (δ i) := by
    obtain ⟨k, hk⟩ := hstep i
    let q := exp (-(2 * π * I / n))
    have hq : IsAlgebraic ℚ q := isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
    have hq₀ : q ^ k ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    have heq : δ i = (c (i + 1) - c i) / q ^ k :=
      (eq_div_iff hq₀).2 ((mul_comm _ _).trans hk)
    rw [heq, div_eq_mul_inv]
    exact ((isAlgebraic_of_mem_centers (hcenter (i + 1))).sub
      (isAlgebraic_of_mem_centers (hcenter i))).mul (hq.pow k).inv
  have halg (e : κ) : IsAlgebraic ℚ (G.shift e) := by
    obtain ⟨_, i, rfl⟩ := e
    change IsAlgebraic ℚ (δ i / V).re
    rw [div_eq_mul_inv]
    exact isAlgebraic_re ((hδ i).mul hVa.inv)
  have hshift (i : ℕ) : (δ i / V).re = x (i + 1) - x i := by
    dsimp only [δ, x]
    rw [← sub_re, ← sub_div]
    congr 2
    ring
  let v (i : ℕ) : ι × ℝ := (label i, x i)
  have hv (i : ℕ) : G.Active 0 (v i) := by
    change -b (label i) + 0 ≤ x i ∧ x i ≤ b (label i) - 0
    rw [add_zero, sub_zero, ← abs_le]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
    rw [sq_abs, Real.sq_sqrt (sub_nonneg.2 (hlt _).le)]
    change x i ^ 2 ≤ criticalRadius n ^ 2 - y i ^ 2
    linarith [hchart i]
  have hvstep (i : ℕ) : G.Step (G.edges 0) (v i) (v (i + 1)) := by
    let e : κ × ℝ := (⟨edge i, mem_range_self i⟩, x i)
    have he : G.right e = v (i + 1) := by
      refine Prod.ext rfl ?_
      change x i + (δ i / V).re = x (i + 1)
      rw [hshift, add_sub_cancel]
    exact ⟨e, ⟨hv i, he ▸ hv (i + 1)⟩, Or.inl ⟨rfl, he⟩⟩
  have hreach (i : ℕ) : v i ∈ G.comp (G.edges 0) (v 0) := by
    induction i with
    | zero => exact IntervalSystem.mem_comp_self
    | succ i ih => exact ReflTransGen.tail ih (hvstep i)
  let geom (u : ι × ℝ) := V * linePoint u.2 (height u.1)
  have hcomponent : (G.comp (G.edges 0) (v 0)).Infinite := by
    intro hfin
    refine hinf ((hfin.image fun u ↦ p + geom u).subset ?_)
    rintro _ ⟨i, rfl⟩
    refine ⟨v i, hreach i, ?_⟩
    change p + V * linePoint (x i) (y i) = a i
    rw [hcoord, add_sub_cancel]
  obtain ⟨t, ht, u, hcomp⟩ := G.exists_pos_infinite_component hvel halg ⟨v 0, hcomponent⟩
  -- At positive time the windows fit in one strictly smaller disk.
  obtain ⟨s, hs, hnorm⟩ := exists_lt_radius_of_shrunken_slices height hr₀ ht hlt
  have hsmall (w : ι × ℝ) (hw : G.Active t w) : dist 0 (geom w) ≤ s := by
    rw [dist_zero_left, norm_mul, hV, one_mul]
    apply hnorm
    exact abs_le.mpr ⟨by linarith only [hw.1], hw.2⟩
  have hdisp (e : κ) (z : ℝ) : geom (G.right (e, z)) - geom (G.left (e, z)) = e.1.2.2 := by
    obtain ⟨_, i, rfl⟩ := e
    change V * linePoint (z + (δ i / V).re) (y (i + 1)) - V * linePoint z (y i) = δ i
    rw [hshift]
    calc
      _ = V * linePoint (x (i + 1)) (y (i + 1)) - V * linePoint (x i) (y i) := by
        simp only [linePoint, ofReal_add, ofReal_sub]
        ring
      _ = _ := by
        simp only [hcoord, δ]
        ring
  have hcent (i : ι) : center i ∈ CosetWalk.DiskCenter := by
    obtain ⟨_, j, rfl⟩ := i
    exact hcenter j
  let eval (w : ι × ℝ) := center w.1 - geom w
  refine hs.not_ge (criticalRadius_le (infinite_GG_of_infinite_slice_component G hcomp eval ?_ ?_))
  · intro i x y h
    have he : center i - V * linePoint x (height i) = center i - V * linePoint y (height i) := h
    simpa only [linePoint_re] using
      congrArg Complex.re (mul_left_cancel₀ hV₀ (sub_right_inj.mp he))
  · rintro ⟨e, z⟩ hw
    have he : ∃ k : ℕ,
        exp (-(2 * π * I / n)) ^ k * (geom (G.right (e, z)) - geom (G.left (e, z))) =
          center (G.dst e) - center (G.src e) := by
      rw [hdisp]
      obtain ⟨_, i, rfl⟩ := e
      exact hstep i
    obtain ⟨k, hk⟩ := he
    simpa only [eval, IntervalSystem.left, IntervalSystem.right, zero_sub, sub_eq_add_neg, zero_add]
      using CosetWalk.switch_eval_mem_orbit (p := 0) (hcent (G.src e)) (hcent (G.dst e))
        (hsmall _ hw.1) (hsmall _ hw.2) hk

/-- An infinite switch walk at the critical radius on finitely many parallel slices with
algebraic unit direction and algebraic signed heights forces the critical radius to be
algebraic over the rationals. -/
theorem isAlgebraic_criticalRadius_of_parallel_slices {n : ℕ} (hn : n ≠ 0) {p V : ℂ}
    (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (halg : ∀ i, IsAlgebraic ℚ ((a i - p) / V).im) : IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  exact Transcendental.algebraicClosure hr
    (isAlgebraic_criticalRadius_over_of_parallel_slices (algebraicClosure ℚ ℝ)
      (fun _ h ↦ mem_algebraicClosure_iff.mpr h) hn hV hVa hinf hcenter hactive hstep hf
      (fun i ↦ mem_algebraicClosure_iff.mpr ((halg i).pow 2)))

end TDCSG.CriticalRadius

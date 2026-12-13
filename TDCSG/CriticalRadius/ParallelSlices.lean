/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ChordReach
public import TDCSG.CriticalRadius.IntervalClosure
public import TDCSG.CriticalRadius.IntervalInwardPersistence
public import TDCSG.CriticalRadius.LineContacts
public import TDCSG.CriticalRadius.SwitchWalk
public import TDCSG.ForMathlib.RadicalVelocity
import TDCSG.CriticalRadius.EnclosingDisk
import TDCSG.CriticalRadius.IntervalPersistence
import TDCSG.CriticalRadius.IntervalReturns
import TDCSG.CriticalRadius.StrictOrbit
import Mathlib.Data.Finset.Max

/-!
# Switch walks on parallel slices

An infinite switch walk supported on finitely many parallel slices gives an infinite
component in a labelled interval graph. At a transcendental radius, the square root
endpoints of those intervals admit a rational-linear velocity that moves every window
inward. Persistence then gives an infinite physical orbit at a smaller radius.

At any radius, bounded returns to one label yield a finite list of physical return
words for an open interval of seeds on an algebraic chord. The closure of the orbit
of the initial seed of any infinite parallel slice walk contains a closed segment.
-/

public section

namespace TDCSG.CriticalRadius

open Complex Equiv IntermediateField Relation Set
open scoped Real

/-- Finitely many windows whose closed endpoints lie strictly inside a disk fit in a
smaller disk. Negative half-widths give empty windows. -/
private theorem exists_lt_radius_of_small_slices {ι : Type*} [Finite ι] [Nonempty ι]
    (y w : ι → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hsmall : ∀ i, (max 0 (w i)) ^ 2 + y i ^ 2 < r ^ 2) :
    ∃ s < r, ∀ i x, |x| ≤ w i → ‖linePoint x (y i)‖ ≤ s := by
  classical
  let := Fintype.ofFinite ι
  let radius (i : ι) := √((max 0 (w i)) ^ 2 + y i ^ 2)
  have hradius (i : ι) : 0 ≤ radius i := Real.sqrt_nonneg _
  have hradius_sq (i : ι) : radius i ^ 2 = (max 0 (w i)) ^ 2 + y i ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset ι) radius Finset.univ_nonempty
  refine ⟨radius j, ?_, fun i x hx ↦ ?_⟩
  · exact (sq_lt_sq₀ (hradius j) hr).mp ((hradius_sq j).trans_lt (hsmall j))
  · refine le_trans ?_ (hj i (Finset.mem_univ _))
    have hx' := (sq_le_sq₀ (abs_nonneg x) (le_max_left 0 (w i))).2 (hx.trans (le_max_right _ _))
    rw [sq_abs] at hx'
    apply (sq_le_sq₀ (norm_nonneg _) (hradius i)).1
    rw [← dist_zero_right, dist_linePoint_sq, zero_re, zero_im, sub_zero, sub_zero, hradius_sq]
    exact add_le_add_left hx' _

private theorem eval_mem_orbit_of_mem_slice_component {ι κ : Type*}
    (G : IntervalSystem ι κ) {n : ℕ} {s t : ℝ} {u w : ι × ℝ} (eval : ι × ℝ → ℂ)
    (hedge : ∀ e ∈ G.edges t, eval (G.right e) ∈ orbit n n s s (eval (G.left e)))
    (hw : w ∈ G.comp (G.edges t) u) : eval w ∈ orbit n n s s (eval u) := by
  change G.Reach (G.edges t) u w at hw
  induction hw with
  | refl => exact mem_orbit_self _ _ _ _ _
  | tail _ hstep ih =>
    rw [← orbit_eq_of_mem ih]
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
    · exact hedge e he
    · rw [orbit_eq_of_mem (hedge e he)]
      exact mem_orbit_self _ _ _ _ _

/-- A slice-wise injective evaluation that respects the edges sends an infinite component
into an infinite physical orbit. -/
private theorem infinite_GG_of_infinite_slice_component {ι κ : Type*} [Finite ι]
    (G : IntervalSystem ι κ) {n : ℕ} {s t : ℝ} {u : ι × ℝ}
    (hinf : (G.comp (G.edges t) u).Infinite) (eval : ι × ℝ → ℂ)
    (heval : ∀ i, Function.Injective (fun x ↦ eval (i, x)))
    (hedge : ∀ e ∈ G.edges t, eval (G.right e) ∈ orbit n n s s (eval (G.left e))) :
    Infinite (GG n n s s) := by
  apply infinite_GG_of_infinite_orbit (p := eval u)
  intro hfin
  let f (w : ι × ℝ) : ι × ℂ := (w.1, eval w)
  have hfinj : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := congrArg Prod.fst h
    subst j
    exact Prod.ext rfl (heval i (congrArg Prod.snd h))
  exact hinf (((toFinite (univ : Set ι)).prod hfin).preimage hfinj.injOn |>.subset
    fun _ hw ↦ ⟨mem_univ _, eval_mem_orbit_of_mem_slice_component G eval hedge hw⟩)

/-- Complex displacement from the phase of a vertex in the slice coordinates. -/
@[expose] noncomputable def sliceGeometry {ι : Type*} (V : ℂ) (height : ι → ℝ)
    (w : ι × ℝ) : ℂ :=
  V * linePoint w.2 (height w.1)

/-- A phase in the horizontal window at its slice height has displacement at most the radius. -/
theorem sliceGeometry_dist_zero_le {ι : Type*} {V : ℂ} {height : ι → ℝ} {r : ℝ}
    {w : ι × ℝ} (hV : ‖V‖ = 1) (hr : 0 ≤ r) (hy : height w.1 ^ 2 ≤ r ^ 2)
    (hx : |w.2| ≤ √(r ^ 2 - height w.1 ^ 2)) : dist 0 (sliceGeometry V height w) ≤ r := by
  rw [dist_zero_left, sliceGeometry, norm_mul, hV, one_mul]
  have hx' := (sq_le_sq₀ (abs_nonneg w.2) (Real.sqrt_nonneg (r ^ 2 - height w.1 ^ 2))).2 hx
  rw [sq_abs, Real.sq_sqrt (sub_nonneg.2 hy)] at hx'
  apply (sq_le_sq₀ (norm_nonneg _) hr).1
  rw [← dist_zero_right, dist_linePoint_sq, zero_re, zero_im, sub_zero, sub_zero]
  linarith only [hx']

/-- A switch displacement between the matching disk centres is algebraic. -/
theorem isAlgebraic_switch_displacement {n : ℕ} (hn : n ≠ 0) {a b c d : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) {k : ℕ}
    (h : exp (-(2 * π * I / n)) ^ k * (b - a) = d - c) : IsAlgebraic ℚ (b - a) := by
  let q := exp (-(2 * π * I / n))
  have hq : IsAlgebraic ℚ q := isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
  have hq₀ : q ^ k ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have heq : b - a = (d - c) / q ^ k := (eq_div_iff hq₀).2 ((mul_comm _ _).trans h)
  rw [heq, div_eq_mul_inv]
  exact ((isAlgebraic_of_mem_centers hd).sub (isAlgebraic_of_mem_centers hc)).mul (hq.pow k).inv

/-- The displacement between any two positions of a switch walk is algebraic. -/
theorem isAlgebraic_switch_displacement_between {n : ℕ} (hn : n ≠ 0) {a c : ℕ → ℂ}
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (i j : ℕ) : IsAlgebraic ℚ (a i - a j) := by
  have hbase (l : ℕ) : IsAlgebraic ℚ (a l - a 0) := by
    induction l with
    | zero => simpa only [sub_self] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
    | succ l ih =>
      obtain ⟨k, hk⟩ := hstep l
      have hδ := isAlgebraic_switch_displacement hn (hcenter l) (hcenter (l + 1)) hk
      simpa only [sub_add_sub_cancel] using hδ.add ih
  convert (hbase i).sub (hbase j) using 1
  ring

/-- In a unit chart, the sum of squared coordinates is at most the squared disk radius. -/
theorem sq_re_add_sq_im_div_le_of_dist_le {p V z : ℂ} (hV : ‖V‖ = 1) {r : ℝ}
    (hz : dist p z ≤ r) : ((z - p) / V).re ^ 2 + ((z - p) / V).im ^ 2 ≤ r ^ 2 := by
  have hn : ‖(z - p) / V‖ ≤ r := by
    rw [norm_div, hV, div_one, ← dist_eq_norm, dist_comm]
    exact hz
  have hs := (sq_le_sq₀ (norm_nonneg _) (dist_nonneg.trans hz)).2 hn
  rwa [Complex.sq_norm, normSq_apply, ← pow_two, ← pow_two] at hs

/-- In a unit chart, a point in the disk lies within its slice's physical half-width. -/
theorem abs_re_div_le_slice_halfWidth {p V z : ℂ} (hV : ‖V‖ = 1) {r : ℝ}
    (hz : dist p z ≤ r) : |((z - p) / V).re| ≤ √(r ^ 2 - ((z - p) / V).im ^ 2) := by
  have hs := sq_re_add_sq_im_div_le_of_dist_le hV hz
  have hrad : 0 ≤ r ^ 2 - ((z - p) / V).im ^ 2 :=
    sub_nonneg.mpr ((le_add_of_nonneg_left (sq_nonneg _)).trans hs)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt hrad]
  linarith only [hs]

/-- A parallel slice walk with prescribed longitudinal bounds gives an infinite interval
component, with a switch equation valid at every longitudinal coordinate. -/
theorem exists_slice_interval_system_of_bounds {n : ℕ} {r : ℝ} (hn : n ≠ 0) {p V : ℂ}
    (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) (lo hi : ℝ → ℝ)
    (hb : ∀ i, ((a i - p) / V).re ∈ Icc (lo ((a i - p) / V).im) (hi ((a i - p) / V).im)) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (G : IntervalSystem ι κ)
      (height : ι → ℝ) (center : ι → ℂ),
      (∀ i, ∃ j, height i = ((a j - p) / V).im) ∧
      (∀ i, height i ^ 2 ≤ r ^ 2) ∧ (∀ i, center i ∈ CosetWalk.DiskCenter) ∧
      G.lo = (fun i ↦ lo (height i)) ∧
      G.hi = (fun i ↦ hi (height i)) ∧
      (IsAlgebraic ℚ V → ∀ e, IsAlgebraic ℚ (G.shift e)) ∧
      (∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
        (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
          center (G.dst e) - center (G.src e)) ∧
      ∃ u, (G.comp (G.edges 0) u).Infinite ∧
        center u.1 - sliceGeometry V height u = c 0 + (p - a 0) := by
  classical
  have hr₀ : 0 ≤ r := dist_nonneg.trans (hactive 0)
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  let x (i : ℕ) := ((a i - p) / V).re
  let y (i : ℕ) := ((a i - p) / V).im
  have hcoord (i : ℕ) : V * linePoint (x i) (y i) = a i - p := by
    rw [show linePoint (x i) (y i) = (a i - p) / V from re_add_im _, mul_comm,
      div_mul_cancel₀ _ hV₀]
  have hchart (i : ℕ) : x i ^ 2 + y i ^ 2 ≤ r ^ 2 :=
    sq_re_add_sq_im_div_le_of_dist_le hV (hactive i)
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
  have hheight (i : ι) : ∃ j, height i = ((a j - p) / V).im := by
    obtain ⟨_, j, rfl⟩ := i
    exact ⟨j, rfl⟩
  have hle (i : ι) : height i ^ 2 ≤ r ^ 2 := by
    obtain ⟨_, j, rfl⟩ := i
    exact (le_add_of_nonneg_left (sq_nonneg (x j))).trans (hchart j)
  let G : IntervalSystem ι κ :=
    { lo := fun i ↦ lo (height i)
      hi := fun i ↦ hi (height i)
      src := fun e ↦ e.1.1
      dst := fun e ↦ e.1.2.1
      shift := fun e ↦ (e.1.2.2 / V).re }
  -- The longitudinal shifts are projections of algebraic physical displacements.
  have hδ (i : ℕ) : IsAlgebraic ℚ (δ i) := by
    obtain ⟨k, hk⟩ := hstep i
    exact isAlgebraic_switch_displacement hn (hcenter i) (hcenter (i + 1)) hk
  have halg (hVa : IsAlgebraic ℚ V) (e : κ) : IsAlgebraic ℚ (G.shift e) := by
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
    rw [IntervalSystem.Active, add_zero, sub_zero]
    exact hb i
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
  let geom := sliceGeometry V height
  have hcomponent : (G.comp (G.edges 0) (v 0)).Infinite := by
    intro hfin
    refine hinf ((hfin.image fun u ↦ p + geom u).subset ?_)
    rintro _ ⟨i, rfl⟩
    refine ⟨v i, hreach i, ?_⟩
    change p + V * linePoint (x i) (y i) = a i
    rw [hcoord, add_sub_cancel]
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
  refine ⟨ι, κ, inferInstance, inferInstance, G, height, center, hheight, hle, hcent, rfl, rfl,
    halg, ?_, v 0, hcomponent, ?_⟩
  · intro e
    obtain ⟨_, j, rfl⟩ := e
    obtain ⟨k, hk⟩ := hstep j
    refine ⟨k, fun z ↦ ?_⟩
    rw [show geom _ - geom _ = δ j from hdisp ⟨edge j, mem_range_self j⟩ z]
    exact hk
  · change c 0 - V * linePoint (x 0) (y 0) = c 0 + (p - a 0)
    rw [hcoord 0]
    abel

/-- A parallel slice walk with symmetric longitudinal bounds gives an infinite interval
component, with a switch equation valid at every longitudinal coordinate. -/
theorem exists_slice_interval_system_of_le_width {n : ℕ} {r : ℝ} (hn : n ≠ 0) {p V : ℂ}
    (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) (width : ℝ → ℝ)
    (hwidth : ∀ i, |((a i - p) / V).re| ≤ width ((a i - p) / V).im) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (G : IntervalSystem ι κ)
      (height : ι → ℝ) (center : ι → ℂ),
      (∀ i, ∃ j, height i = ((a j - p) / V).im) ∧
      (∀ i, height i ^ 2 ≤ r ^ 2) ∧ (∀ i, center i ∈ CosetWalk.DiskCenter) ∧
      G.lo = (fun i ↦ -width (height i)) ∧
      G.hi = (fun i ↦ width (height i)) ∧
      (IsAlgebraic ℚ V → ∀ e, IsAlgebraic ℚ (G.shift e)) ∧
      (∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
        (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
          center (G.dst e) - center (G.src e)) ∧
      ∃ u, (G.comp (G.edges 0) u).Infinite ∧
        center u.1 - sliceGeometry V height u = c 0 + (p - a 0) := by
  exact exists_slice_interval_system_of_bounds hn hV hinf hcenter hactive hstep hf
    (fun z ↦ -width z) width (fun i ↦ abs_le.mp (hwidth i))

/-- A parallel slice walk gives an interval system with an infinite component. For each edge
type one rotation exponent gives its switch equation at every longitudinal coordinate. -/
theorem exists_slice_interval_system {n : ℕ} {r : ℝ} (hn : n ≠ 0) {p V : ℂ}
    (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (G : IntervalSystem ι κ)
      (height : ι → ℝ) (center : ι → ℂ),
      (∀ i, ∃ j, height i = ((a j - p) / V).im) ∧
      (∀ i, height i ^ 2 ≤ r ^ 2) ∧ (∀ i, center i ∈ CosetWalk.DiskCenter) ∧
      G.lo = (fun i ↦ -√(r ^ 2 - height i ^ 2)) ∧
      G.hi = (fun i ↦ √(r ^ 2 - height i ^ 2)) ∧
      (IsAlgebraic ℚ V → ∀ e, IsAlgebraic ℚ (G.shift e)) ∧
      (∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
        (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
          center (G.dst e) - center (G.src e)) ∧
      ∃ u, (G.comp (G.edges 0) u).Infinite ∧
        center u.1 - sliceGeometry V height u = c 0 + (p - a 0) := by
  exact exists_slice_interval_system_of_le_width hn hV hinf hcenter hactive hstep hf
    (fun y ↦ √(r ^ 2 - y ^ 2)) (fun i ↦ abs_re_div_le_slice_halfWidth hV (hactive i))

/-- An infinite switch walk on finitely many parallel slices puts a nontrivial closed segment
in the closure of the physical orbit of its initial point. -/
theorem exists_segment_subset_closure_orbit_of_parallel_slices {n : ℕ} {r : ℝ}
    (hn : n ≠ 0) {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (P : ℂ) (l u : ℝ), l < u ∧
      ∀ x ∈ Icc l u, P - (x : ℂ) * V ∈ closure (orbit n n r r (c 0 + (p - a 0))) := by
  obtain ⟨ι, κ, hι, hκ, G, height, center, -, hle, hcent, hlo, hhi, -, hswitch, v, hv, hv₀⟩ :=
    exists_slice_interval_system hn hV hinf hcenter hactive hstep hf
  let geom := sliceGeometry V height
  let eval (w : ι × ℝ) := center w.1 - geom w
  have hr : 0 ≤ r := dist_nonneg.trans (hactive 0)
  have hnorm (w : ι × ℝ) (hw : G.Active 0 w) : dist 0 (geom w) ≤ r := by
    rw [IntervalSystem.Active, hlo, hhi, add_zero, sub_zero] at hw
    exact sliceGeometry_dist_zero_le hV hr (hle w.1) (abs_le.mpr hw)
  have hedge : ∀ e ∈ G.edges 0, eval (G.right e) ∈ orbit n n r r (eval (G.left e)) := by
    intro e he
    obtain ⟨k, hk⟩ := hswitch e.1
    simpa only [eval, IntervalSystem.left, IntervalSystem.right, zero_sub, sub_eq_add_neg, zero_add]
      using CosetWalk.switch_eval_mem_orbit (p := 0)
        (hcent (G.src e.1)) (hcent (G.dst e.1)) (hnorm _ he.1) (hnorm _ he.2) (hk e.2)
  obtain ⟨i, l, u, hlu, hIoo⟩ := G.exists_Ioo_subset_closure_component_slice hv
  have hIcc : Icc l u ⊆ closure (G.componentSlice 0 v i) := by
    rw [← closure_Ioo hlu.ne]
    exact closure_minimal hIoo isClosed_closure
  have hlinePoint : Continuous (fun x : ℝ ↦ linePoint x (height i)) :=
    continuous_linePoint.comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous (fun x : ℝ ↦ eval (i, x)) := by
    change Continuous (fun x : ℝ ↦ center i - V * linePoint x (height i))
    exact continuous_const.sub (continuous_const.mul hlinePoint)
  have hline : closure (G.componentSlice 0 v i) ⊆
      (fun x : ℝ ↦ eval (i, x)) ⁻¹' closure (orbit n n r r (eval v)) :=
    closure_minimal (fun x hx ↦ subset_closure
      (eval_mem_orbit_of_mem_slice_component G eval hedge (show (i, x) ∈ _ from hx)))
      (isClosed_closure.preimage hcont)
  refine ⟨eval (i, 0), l, u, hlu, fun x hx ↦ ?_⟩
  have heval : eval (i, 0) - (x : ℂ) * V = eval (i, x) := by
    simp only [eval, geom, sliceGeometry, linePoint, ofReal_zero, zero_add]
    ring
  rw [heval, ← show eval v = c 0 + (p - a 0) from hv₀]
  exact hline (hIcc hx)

/-- An infinite slice component with all its windows inside a smaller disk gives an
infinite physical orbit there. -/
theorem IntervalSystem.criticalRadius_lt_of_small_slices {ι κ : Type*} [Finite ι]
    (G : IntervalSystem ι κ) {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {V : ℂ}
    (hV : ‖V‖ = 1) (height : ι → ℝ) (center : ι → ℂ) (w : ι → ℝ)
    (hcent : ∀ i, center i ∈ CosetWalk.DiskCenter)
    (hsmall : ∀ i, (max 0 (w i)) ^ 2 + height i ^ 2 < r ^ 2)
    (hswitch : ∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
      (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
        center (G.dst e) - center (G.src e))
    {t : ℝ} (hbound : ∀ v, G.Active t v → |v.2| ≤ w v.1)
    {u : ι × ℝ} (hcomp : (G.comp (G.edges t) u).Infinite) : criticalRadius n < r := by
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  let : Nonempty ι := ⟨u.1⟩
  obtain ⟨s, hs, hnorm⟩ := exists_lt_radius_of_small_slices height w hr hsmall
  let geom := sliceGeometry V height
  have hdist (v : ι × ℝ) (hv : G.Active t v) : dist 0 (geom v) ≤ s := by
    rw [dist_zero_left, show geom v = V * linePoint v.2 (height v.1) from rfl,
      norm_mul, hV, one_mul]
    exact hnorm _ _ (hbound v hv)
  let eval (v : ι × ℝ) := center v.1 - geom v
  refine (criticalRadius_le
    (infinite_GG_of_infinite_slice_component G hcomp eval ?_ ?_)).trans_lt hs
  · intro i x y h
    have he : center i - V * linePoint x (height i) = center i - V * linePoint y (height i) := h
    simpa only [linePoint_re] using
      congrArg Complex.re (mul_left_cancel₀ hV₀ (sub_right_inj.mp he))
  · rintro ⟨e, z⟩ hw
    obtain ⟨k, hk⟩ := hswitch e
    simpa only [eval, IntervalSystem.left, IntervalSystem.right, zero_sub, sub_eq_add_neg, zero_add]
      using CosetWalk.switch_eval_mem_orbit (p := 0) (hcent (G.src e)) (hcent (G.dst e))
        (hdist _ hw.1) (hdist _ hw.2) (hk z)

/-- An infinite component in the positively eroded slice windows gives an infinite orbit
at a smaller radius. -/
theorem IntervalSystem.criticalRadius_lt_of_eroded_slices {ι κ : Type*} [Finite ι]
    (G : IntervalSystem ι κ) {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {V : ℂ}
    (hV : ‖V‖ = 1) (height : ι → ℝ) (center : ι → ℂ) (width : ℝ → ℝ)
    (hlt : ∀ i, height i ^ 2 < r ^ 2) (hcent : ∀ i, center i ∈ CosetWalk.DiskCenter)
    (hwidth : ∀ i, width (height i) ≤ √(r ^ 2 - height i ^ 2))
    (hlo : G.lo = fun i ↦ -width (height i)) (hhi : G.hi = fun i ↦ width (height i))
    (hswitch : ∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
      (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
        center (G.dst e) - center (G.src e))
    {t : ℝ} (ht : 0 < t) {u : ι × ℝ} (hcomp : (G.comp (G.edges t) u).Infinite) :
    criticalRadius n < r := by
  refine G.criticalRadius_lt_of_small_slices hr hV height center
    (fun i ↦ √(r ^ 2 - height i ^ 2) - t) hcent ?_ hswitch ?_ hcomp
  · intro i
    have hb := Real.sqrt_pos.mpr (sub_pos.mpr (hlt i))
    have hsq := (sq_lt_sq₀ (le_max_left 0 _) hb.le).mpr (max_lt hb (sub_lt_self _ ht))
    rw [Real.sq_sqrt (sub_nonneg.mpr (hlt i).le)] at hsq
    exact lt_sub_iff_add_lt.mp hsq
  · intro v hv
    rw [IntervalSystem.Active, hlo, hhi] at hv
    exact (abs_le.mpr ⟨by linarith only [hv.1], hv.2⟩).trans
      (sub_le_sub_right (hwidth v.1) _)

open Filter Topology in
/-- A small transverse shift moves a window strictly inside the disk if it already has
slack, or if the shift points inward at a saturated endpoint. -/
private theorem eventually_shifted_slice_lt {w y r σ : ℝ} (hy : y ^ 2 < r ^ 2)
    (hw : w ≤ √(r ^ 2 - y ^ 2)) (hsign : w = √(r ^ 2 - y ^ 2) → σ * y < 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (max 0 w) ^ 2 + (y + δ * σ) ^ 2 < r ^ 2 := by
  have hb := Real.sqrt_pos.mpr (sub_pos.mpr hy)
  rcases hw.lt_or_eq with hlt | heq
  · have hs := (sq_lt_sq₀ (le_max_left 0 w) hb.le).mpr (max_lt hb hlt)
    rw [Real.sq_sqrt (sub_nonneg.mpr hy.le)] at hs
    have hc : ContinuousAt (fun δ ↦ (max 0 w) ^ 2 + (y + δ * σ) ^ 2) (0 : ℝ) := by fun_prop
    exact (hc.eventually_lt continuousAt_const
      (by simpa using lt_sub_iff_add_lt.mp hs)).filter_mono nhdsWithin_le_nhds
  · have hc : ContinuousAt (fun δ ↦ 2 * (σ * y) + δ * σ ^ 2) (0 : ℝ) := by fun_prop
    have hneg : ∀ᶠ δ in 𝓝 (0 : ℝ), 2 * (σ * y) + δ * σ ^ 2 < 0 :=
      hc.eventually_lt continuousAt_const
        (by simpa using mul_neg_of_pos_of_neg zero_lt_two (hsign heq))
    filter_upwards [hneg.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with δ hδ hpos
    rw [heq, max_eq_right hb.le, Real.sq_sqrt (sub_nonneg.mpr hy.le)]
    linear_combination mul_neg_of_pos_of_neg (show 0 < δ from hpos) hδ

open Filter Topology in
/-- Weakly inward motion suffices if a single transverse shift points inward on every
stationary slice whose endpoints already reach the circle. -/
theorem IntervalSystem.criticalRadius_lt_of_weakInward_slices {ι κ : Type*} [Finite ι] [Finite κ]
    (G : IntervalSystem ι κ) {D : ℝ →ₗ[ℚ] ℝ} (hD : G.WeakInward D)
    (halg : ∀ e, IsAlgebraic ℚ (G.shift e))
    {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {V : ℂ}
    (hV : ‖V‖ = 1) (height : ι → ℝ) (center : ι → ℂ) (width : ℝ → ℝ)
    (hlt : ∀ i, height i ^ 2 < r ^ 2) (hcent : ∀ i, center i ∈ CosetWalk.DiskCenter)
    (hwidth : ∀ i, width (height i) ≤ √(r ^ 2 - height i ^ 2))
    (hlo : G.lo = fun i ↦ -width (height i)) (hhi : G.hi = fun i ↦ width (height i))
    (hswitch : ∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
      (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
        center (G.dst e) - center (G.src e))
    {σ : ℝ} (hsign : ∀ i, D (width (height i)) = 0 → width (height i) = √(r ^ 2 - height i ^ 2) →
      σ * height i < 0)
    (hinf : ∃ u, (G.comp (G.edges 0) u).Infinite) : criticalRadius n < r := by
  obtain ⟨t, ht, u, hu⟩ := G.exists_pos_infinite_component_of_weakInward hD halg hinf
  let w (i : ι) := width (height i) + t * D (width (height i))
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, (max 0 (w i)) ^ 2 + (height i + δ * σ) ^ 2 < r ^ 2 := by
    refine eventually_all.mpr fun i ↦ ?_
    have hle : w i ≤ width (height i) := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos ht.le (by simpa only [hhi] using hD.hi i))
    refine eventually_shifted_slice_lt (hlt i) (hle.trans (hwidth i)) fun heq ↦ ?_
    have he : w i = width (height i) := hle.antisymm (heq ▸ hwidth i)
    exact hsign i ((mul_eq_zero.mp (add_eq_left.mp he)).resolve_left ht.ne') (he.symm.trans heq)
  obtain ⟨δ, hδ⟩ := hsmall.exists
  let y (i : ι) := height i + δ * σ
  refine (G.deform D t).criticalRadius_lt_of_small_slices hr hV y center w hcent hδ ?_ ?_ hu
  · -- The same shift on both sides of a switch cancels.
    have hgeom (v : ι × ℝ) :
        sliceGeometry V y v = sliceGeometry V height v + V * (δ * σ : ℝ) * I := by
      simp only [sliceGeometry, y, linePoint, ofReal_add]
      ring
    intro e
    obtain ⟨k, hk⟩ := hswitch e
    refine ⟨k, fun x ↦ ?_⟩
    rw [hgeom, hgeom, add_sub_add_right_eq_sub]
    exact hk x
  · intro v hv
    simp only [IntervalSystem.Active, IntervalSystem.deform, hlo, hhi, map_neg, mul_neg,
      ← neg_add, add_zero, sub_zero] at hv
    exact abs_le.mpr hv

/-- If every slice of an infinite interval component can move inward at unit speed by a
rational-linear velocity, the switch equations give an infinite orbit at a smaller radius. -/
theorem IntervalSystem.criticalRadius_lt_of_slice_velocity {ι κ : Type*} [Finite ι] [Finite κ]
    (G : IntervalSystem ι κ) {D : ℝ →ₗ[ℚ] ℝ}
    (hD₀ : ∀ x, IsAlgebraic ℚ x → D x = 0) (halg : ∀ e, IsAlgebraic ℚ (G.shift e))
    {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {V : ℂ}
    (hV : ‖V‖ = 1) (height : ι → ℝ) (center : ι → ℂ) (width : ℝ → ℝ)
    (hlt : ∀ i, height i ^ 2 < r ^ 2) (hcent : ∀ i, center i ∈ CosetWalk.DiskCenter)
    (hwidth : ∀ i, width (height i) ≤ √(r ^ 2 - height i ^ 2))
    (hlo : G.lo = fun i ↦ -width (height i)) (hhi : G.hi = fun i ↦ width (height i))
    (hD : ∀ i, D (width (height i)) = -1)
    (hswitch : ∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
      (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
        center (G.dst e) - center (G.src e))
    (hinf : ∃ u, (G.comp (G.edges 0) u).Infinite) : criticalRadius n < r := by
  have hvel : G.Velocity D := by
    refine ⟨hD₀, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hlo, map_neg, hD i, neg_neg]
    · rw [hhi, hD i]
  obtain ⟨t, ht, u, hcomp⟩ := G.exists_pos_infinite_component hvel halg hinf
  exact G.criticalRadius_lt_of_eroded_slices hr hV height center width hlt hcent hwidth hlo hhi
    hswitch ht hcomp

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
  obtain ⟨ι, κ, hι, hκ, G, height, center, hheight, hle, hcent, hlo, hhi, halg, hswitch,
      u, hu, -⟩ :=
    exists_slice_interval_system hn hV hinf hcenter hactive hstep hf
  have hsq' (i : ι) : height i ^ 2 ∈ K := by
    obtain ⟨j, hj⟩ := hheight i
    rw [hj]
    exact hsq j
  have hlt (i : ι) : height i ^ 2 < criticalRadius n ^ 2 := by
    refine (hle i).lt_of_ne fun h ↦ hr₂ ?_
    rw [← h]
    exact isAlgebraic_algebraMap (⟨height i ^ 2, hsq' i⟩ : K)
  obtain ⟨D, hD₀, hD⟩ := exists_radical_velocity_over K hr₂
    (finite_range fun i ↦ height i ^ 2)
    (fun _ ⟨i, hi⟩ ↦ hi ▸ hsq' i) (fun _ ⟨i, hi⟩ ↦ hi ▸ hlt i)
  exact (lt_irrefl _) (G.criticalRadius_lt_of_slice_velocity (fun z hz ↦ hD₀ z (hK z hz))
    (halg hVa) hr₀ hV height center (fun y ↦ √(criticalRadius n ^ 2 - y ^ 2))
    hlt hcent (fun _ ↦ le_rfl) hlo hhi (fun i ↦ hD _ (mem_range_self i)) hswitch ⟨u, hu⟩)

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

/-- The concatenations of at most `m` words from `L`. -/
private def boundedWords (L : List (List Letter)) : ℕ → List (List Letter)
  | 0 => [[]]
  | m + 1 => boundedWords L m ++ (boundedWords L m).flatMap fun w ↦ L.map (w ++ ·)

/-- A bounded segment of a walk with steps from `L` is realized by a word from `boundedWords`. -/
private theorem exists_applyWord_of_bounded_steps {n : ℕ} {r : ℝ} {L : List (List Letter)}
    {f : ℕ → ℂ} (hf : ∀ j, ∃ w ∈ L, applyWord n r w (f j) = f (j + 1))
    (j m k : ℕ) (hk : k ≤ m) :
    ∃ w ∈ boundedWords L m, applyWord n r w (f j) = f (j + k) := by
  induction m generalizing k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact ⟨[], by simp [boundedWords], by rw [add_zero]; rfl⟩
  | succ m ih =>
    rcases lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨w, hw, heq⟩ := ih k (Nat.lt_succ_iff.mp hlt)
      exact ⟨w, List.mem_append_left _ hw, heq⟩
    · obtain ⟨w, hw, heq⟩ := ih m le_rfl
      obtain ⟨v, hv, hstep⟩ := hf (j + m)
      refine ⟨w ++ v, List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, ?_⟩), ?_⟩
      · exact List.mem_map_of_mem hv
      · rw [applyWord_append, heq, hstep, Nat.add_assoc]

/-- An infinite switch walk on finitely many algebraic parallel slices yields an open interval
of chord seeds with infinitely many returns using a common finite list of words. -/
theorem exists_chordReach_interval_of_parallel_slices {n : ℕ} {r : ℝ} (hn : n ≠ 0) {p V : ℂ}
    (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (halg : ∀ i, IsAlgebraic ℚ ((a i - p) / V).im) :
    ∃ (P U : ℂ) (W : List (List Letter)) (l u : ℝ),
      U ≠ 0 ∧ IsAlgebraic ℚ P ∧ IsAlgebraic ℚ U ∧ l < 0 ∧ 0 < u ∧
        ∀ x ∈ Ioo l u, {s | ChordReach n r P U W x s}.Infinite := by
  classical
  obtain ⟨ι, κ, hι, hκ, G, height, center, hheight, hle, hcent, hlo, hhi, hshift, hswitch,
      v, hv, -⟩ :=
    exists_slice_interval_system hn hV hinf hcenter hactive hstep hf
  let := Fintype.ofFinite κ
  let geom := sliceGeometry V height
  let eval (w : ι × ℝ) := center w.1 - geom w
  have hr₀ : 0 ≤ r := dist_nonneg.trans (hactive 0)
  have hnorm (w : ι × ℝ) (hw : G.Active 0 w) : dist 0 (geom w) ≤ r := by
    rw [IntervalSystem.Active, hlo, hhi, add_zero, sub_zero] at hw
    exact sliceGeometry_dist_zero_le hV hr₀ (hle w.1) (abs_le.mpr hw)
  -- A fixed word in each direction realizes every active occurrence of an edge type.
  choose turn hturn using hswitch
  let g (e : κ) : Perm ℂ :=
    (diskPerm n (center (G.dst e)) r ^ turn e)⁻¹ * diskPerm n (center (G.src e)) r ^ turn e
  have hg (e : κ) : g e ∈ GG n n r r :=
    mul_mem (inv_mem (pow_mem (diskPerm_mem_GG_of_mem_centers (hcent (G.dst e))) _))
      (pow_mem (diskPerm_mem_GG_of_mem_centers (hcent (G.src e))) _)
  have heval (e : κ) (z : ℝ) (hz : (e, z) ∈ G.edges 0) :
      g e (eval (G.left (e, z))) = eval (G.right (e, z)) := by
    dsimp only [g]
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
    simpa only [eval, IntervalSystem.left, IntervalSystem.right, zero_sub, sub_eq_add_neg, zero_add]
      using CosetWalk.diskPerm_pow_switch_eq (p := 0)
        (hnorm _ hz.1) (hnorm _ hz.2) (hturn e z)
  choose fw hfw using fun e ↦ exists_applyWord_eq (hg e)
  choose bw hbw using fun e ↦ exists_applyWord_eq (inv_mem (hg e))
  let L := Finset.univ.toList.flatMap fun e ↦ [fw e, bw e]
  have hword {u w : ι × ℝ} (h : G.Step (G.edges 0) u w) :
      ∃ v ∈ L, applyWord n r v (eval u) = eval w := by
    obtain ⟨⟨e, z⟩, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact ⟨fw e, List.mem_flatMap.2 ⟨e, by simp, by simp⟩, (hfw e _).trans (heval e z hz)⟩
    · refine ⟨bw e, List.mem_flatMap.2 ⟨e, by simp, by simp⟩, (hbw e _).trans ?_⟩
      exact Perm.inv_eq_iff_eq.mpr (heval e z hz).symm
  obtain ⟨i, B, l, u, hlu, hwalk⟩ := G.exists_interval_injective_walk_bounded_returns
    (hshift hVa) ⟨v, hv⟩
  obtain ⟨q, hlq, hqu⟩ := exists_rat_btwn hlu
  let P := eval (i, (q : ℝ))
  have hP : IsAlgebraic ℚ P := by
    obtain ⟨j, hj⟩ := hheight i
    have hy : IsAlgebraic ℚ (height i : ℂ) :=
      (isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).2 (hj ▸ halg j)
    have hI : IsAlgebraic ℚ I :=
      IsAlgebraic.of_pow (n := 2) (by decide) (I_sq ▸ isAlgebraic_one.neg)
    change IsAlgebraic ℚ (center i - V * ((↑(q : ℝ) : ℂ) + (height i : ℂ) * I))
    rw [ofReal_ratCast]
    exact (isAlgebraic_of_mem_centers (hcent i)).sub
      (hVa.mul ((isAlgebraic_ratCast ℚ q).add (hy.mul hI)))
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  let W := boundedWords L (B + 1)
  refine ⟨P, -V, W, l - q, u - q, neg_ne_zero.mpr hV₀, hP, hVa.neg,
    sub_neg.mpr hlq, sub_pos.mpr hqu, fun x hx ↦ ?_⟩
  have hx' : x + (q : ℝ) ∈ Ioo l u := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨f, hf₀, hfinj, hfstep, hreturn⟩ := hwalk _ hx'
  choose skip hskip hhit using hreturn
  -- Select successive returns, beginning at the root and advancing by at most `B + 1` steps.
  let idx (j : ℕ) : ℕ := Nat.rec 0 (fun _ k ↦ k + 1 + skip (k + 1)) j
  have hidx : StrictMono idx := strictMono_nat_of_lt_succ fun j ↦ by
    change idx j < idx j + 1 + skip (idx j + 1)
    omega
  have hlabel (j : ℕ) : (f (idx j)).1 = i := by
    cases j with
    | zero => exact congrArg Prod.fst hf₀
    | succ j => exact hhit (idx j + 1)
  let s (j : ℕ) : ℝ := (f (idx j)).2 - q
  have hs₀ : s 0 = x := by
    change (f 0).2 - q = x
    rw [hf₀, add_sub_cancel_right]
  have heq (j : ℕ) : eval (f (idx j)) = P + (s j : ℂ) * -V := by
    change center (f (idx j)).1 - V * linePoint (f (idx j)).2 (height (f (idx j)).1) =
      center i - V * linePoint q (height i) + (s j : ℂ) * -V
    rw [hlabel j]
    simp only [s, linePoint, ofReal_sub]
    ring
  have hs (j : ℕ) : ChordReach n r P (-V) W x (s j) := by
    induction j with
    | zero => rw [hs₀]; exact .refl
    | succ j ih =>
      have hb : 1 + skip (idx j + 1) ≤ B + 1 := by
        simpa only [add_comm 1] using Nat.add_le_add_right (hskip (idx j + 1)) 1
      obtain ⟨w, hw, he⟩ := exists_applyWord_of_bounded_steps (fun j ↦ hword (hfstep j))
        (idx j) (B + 1) (1 + skip (idx j + 1)) hb
      rw [← Nat.add_assoc] at he
      change applyWord n r w (eval (f (idx j))) = eval (f (idx (j + 1))) at he
      exact .tail ih ⟨w, hw, by simpa only [heq] using he⟩
  refine infinite_of_injective_forall_mem (f := s) (fun j k h ↦ ?_) hs
  exact hidx.injective (hfinj (Prod.ext ((hlabel j).trans (hlabel k).symm) (sub_left_inj.mp h)))

end TDCSG.CriticalRadius

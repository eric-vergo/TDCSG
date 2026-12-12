/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Strip
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Algebraicity from a normalized walk in finitely many cosets

A normalized switch walk visits pulled-back disk centres within the critical radius of a
common phase. If infinitely many centres occur in a finite union of algebraic cosets of a
dense subgroup with a proper integer height, the critical radius is algebraic.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped Real

namespace TDCSG.CriticalRadius

namespace CosetWalk

/-- The centre of a physical disk in the matching two-disk model. -/
abbrev DiskCenter := ({leftCenter, rightCenter} : Set ℂ)

/-- A coset representative, an offset in the subgroup, and a physical disk centre. -/
abbrev Vertex (A : Finset ℂ) (H : AddSubgroup ℂ) :=
  ↥A × H × DiskCenter

/-- The pulled-back centre given by the coset representative and subgroup offset. -/
def center {A : Finset ℂ} {H : AddSubgroup ℂ} (v : Vertex A H) : ℂ :=
  (v.1 : ℂ) + (v.2.1 : ℂ)

/-- The edge equation makes the two evaluations agree after the same number of turns about
their respective physical disk centres. -/
def Adj (n : ℕ) {A : Finset ℂ} {H : AddSubgroup ℂ}
    (u v : Vertex A H) : Prop :=
  ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (center v - center u) =
    (v.2.2 : ℂ) - (u.2.2 : ℂ)

/-- The finite set of possible offset changes bounds the height increase of every edge. -/
theorem exists_step {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) {H : AddSubgroup ℂ}
    (h : H →+ ℤ) :
    ∃ M : ℤ, 0 < M ∧ ∀ ⦃u v : Vertex A H⦄, Adj n u v →
      h v.2.1 ≤ h u.2.1 + M := by
  let U := ↥(nthRootsFinset n (1 : ℂ))
  let f : ↥A × ↥A × DiskCenter × DiskCenter × U → ℂ :=
    fun (a, b, c, d, q) ↦ (q : ℂ)⁻¹ * ((d : ℂ) - (c : ℂ)) - (b : ℂ) + (a : ℂ)
  let S : Set H := {z | ∃ u v : Vertex A H, Adj n u v ∧ v.2.1 - u.2.1 = z}
  have hf : (range f).Finite := finite_range f
  have hS : S.Finite := by
    refine Finite.of_finite_image (f := fun z : H ↦ (z : ℂ)) (hf.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨_, ⟨u, v, ⟨k, hk⟩, rfl⟩, rfl⟩
    let q := exp (-(2 * π * I / n)) ^ k
    have hq : q ∈ nthRootsFinset n (1 : ℂ) :=
      (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (by
        rw [show q = _ ^ k from rfl, pow_right_comm, exp_rotationAngle_pow_self hn, one_pow])
    have hq0 := ne_zero_of_mem_nthRootsFinset one_ne_zero hq
    refine ⟨⟨u.1, v.1, u.2.2, v.2.2, ⟨q, hq⟩⟩, ?_⟩
    have heq : center v - center u =
        q⁻¹ * ((v.2.2 : ℂ) - (u.2.2 : ℂ)) := by
      rw [← hk, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
    change q⁻¹ * ((v.2.2 : ℂ) - (u.2.2 : ℂ)) - (v.1 : ℂ) + (u.1 : ℂ) =
      (v.2.1 : ℂ) - (u.2.1 : ℂ)
    rw [← heq, center, center]
    ring
  obtain ⟨M, hM⟩ := (hS.image h).bddAbove
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun u v huv ↦ ?_⟩
  have hb := (hM ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩).trans (le_max_right 1 M)
  rw [map_sub] at hb
  linarith

/-- Properness of the subgroup height gives finiteness in any bounded height and phase window. -/
theorem finite_vertices (A : Finset ℂ) {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (l L : ℤ) (x : ℂ) (r : ℝ) :
    {v : Vertex A H | l ≤ h v.2.1 ∧ h v.2.1 ≤ L ∧ dist x (center v) ≤ r}.Finite := by
  obtain ⟨M, hM⟩ := ((A.finite_toSet).image fun b ↦ ‖b‖).bddAbove
  refine (finite_univ.prod ((hproper (max (-l) L) (r + ‖x‖ + M)).prod finite_univ)).subset ?_
  rintro v ⟨hl, hL, hv⟩
  refine ⟨mem_univ _, ⟨abs_le.2 ⟨?_, hL.trans (le_max_right ..)⟩, ?_⟩, mem_univ _⟩
  · exact (neg_le_neg (le_max_left (-l) L)).trans (by simpa using hl)
  have hrb : ‖(v.1 : ℂ)‖ ≤ M := hM ⟨_, v.1.2, rfl⟩
  have hdist : ‖center v - x‖ ≤ r := by simpa [dist_comm x, dist_eq_norm] using hv
  calc
    ‖(v.2.1 : ℂ)‖ = ‖(center v - x) + x - (v.1 : ℂ)‖ := by
      rw [sub_add_cancel, center, add_sub_cancel_left]
    _ ≤ ‖(center v - x) + x‖ + ‖(v.1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ (r + ‖x‖) + M := add_le_add ((norm_add_le _ _).trans (add_le_add_left hdist _)) hrb

private theorem exists_large_height_near {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (x : ℂ) {ε : ℝ} (hε : 0 < ε) (m : ℤ) :
    ∃ w : H, dist (w : ℂ) x < ε ∧ m ≤ h w := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨z, hz, hzx⟩ := hdense.exists_dist_lt x hε₂
  let v : H := ⟨z, hz⟩
  let S : Set H := {w | |h w| ≤ m - h v ∧ ‖(w : ℂ)‖ ≤ ε / 2}
  let T : Set ℂ := (fun w : H ↦ (w : ℂ)) '' S
  have hT : T.Finite := (hproper _ _).image _
  have hb : (ball (0 : ℂ) (ε / 2)).Infinite :=
    infinite_of_mem_nhds _ (ball_mem_nhds _ hε₂)
  have hNT : (ball (0 : ℂ) (ε / 2) \ T).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h ↦ hb (hT.subset ?_)
    exact sdiff_eq_empty.1 h
  obtain ⟨w, hwH, hw, hwT⟩ := hdense.exists_mem_open (isOpen_ball.sdiff hT.isClosed) hNT
  let w' : H := ⟨w, hwH⟩
  have hwn : ‖w‖ < ε / 2 := by simpa [mem_ball, dist_zero_right] using hw
  have hh : m - h v < |h w'| :=
    lt_of_not_ge fun hh ↦ hwT ⟨w', ⟨hh, hwn.le⟩, rfl⟩
  let u : H := if 0 ≤ h w' then w' else -w'
  have hu : h u = |h w'| := by
    by_cases hh' : 0 ≤ h w'
    · simp [u, hh', abs_of_nonneg hh']
    · simp [u, hh', abs_of_neg (lt_of_not_ge hh')]
  have hun : ‖(u : ℂ)‖ = ‖w‖ := by
    by_cases hh' : 0 ≤ h w' <;> simp [u, hh', w']
  refine ⟨v + u, ?_, ?_⟩
  · rw [AddSubgroup.coe_add]
    calc
      dist ((v : ℂ) + (u : ℂ)) x ≤ dist ((v : ℂ) + (u : ℂ)) v + dist (v : ℂ) x :=
        dist_triangle _ _ _
      _ = ‖w‖ + dist z x := by rw [dist_eq_norm, add_sub_cancel_left, hun]
      _ < ε := by linarith [dist_comm z x ▸ hzx]
  · rw [map_add, hu]
    linarith

/-- The strip graph of pulled-back centres in the given cosets, measured by `h`. -/
noncomputable def stripGraph {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) {H : AddSubgroup ℂ}
    (h : H →+ ℤ) (hA : ∀ b ∈ A, IsAlgebraic ℚ b) (hH : ∀ z : H, IsAlgebraic ℚ (z : ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    StripGraph (Vertex A H) where
  center := center
  height v := h v.2.1
  Adj := Adj n
  step := (exists_step hn A h).choose
  step_pos := (exists_step hn A h).choose_spec.1
  height_le := (exists_step hn A h).choose_spec.2
  finite_vertices := finite_vertices A h hproper
  isAlgebraic_center v := (hA _ v.1.2).add (hH v.2.1)

/-- Adding a subgroup element translates the pulled-back centres and their heights. -/
noncomputable def translation {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hA : ∀ b ∈ A, IsAlgebraic ℚ b)
    (hH : ∀ z : H, IsAlgebraic ℚ (z : ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (w : H) : (stripGraph hn A h hA hH hproper).Translation where
  equiv := {
    toFun := fun v ↦ (v.1, v.2.1 + w, v.2.2)
    invFun := fun v ↦ (v.1, v.2.1 - w, v.2.2)
    left_inv := fun v ↦ by simp
    right_inv := fun v ↦ by simp }
  shift := w
  rise := h w
  center_apply := fun v ↦ by simp [stripGraph, center, add_assoc]
  height_apply := fun v ↦ map_add h v.2.1 w
  adj_iff := by
    intro u v
    change Adj n (u.1, u.2.1 + w, u.2.2) (v.1, v.2.1 + w, v.2.2) ↔ Adj n u v
    have hadd (a : Vertex A H) : center (a.1, a.2.1 + w, a.2.2) = center a + (w : ℂ) := by
      simp [center, add_assoc]
    simp only [hadd, add_sub_add_right_eq_sub, Adj]

/-- For a dense subgroup with proper integer height, shifts of arbitrarily large height
approximate every complex displacement. -/
theorem hasTranslations {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hA : ∀ b ∈ A, IsAlgebraic ℚ b)
    (hH : ∀ z : H, IsAlgebraic ℚ (z : ℂ)) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    (stripGraph hn A h hA hH hproper).HasTranslations := by
  intro x ε hε m
  obtain ⟨w, hw, hm⟩ := exists_large_height_near h hdense hproper x hε m
  exact ⟨translation hn A h hA hH hproper w, hw, hm⟩

/-- Evaluate a normalized vertex at a phase, before choosing a cumulative rotation. -/
def eval {A : Finset ℂ} {H : AddSubgroup ℂ}
    (x : ℂ) (v : Vertex A H) : ℂ :=
  (v.2.2 : ℂ) + (x - center v)

/-- The phase, the physical point, and the two finite labels determine the subgroup offset. -/
theorem finite_eval_fiber (A : Finset ℂ) (H : AddSubgroup ℂ) (x y : ℂ) :
    {v : Vertex A H | eval x v = y}.Finite := by
  let f (v : Vertex A H) : ↥A × DiskCenter := (v.1, v.2.2)
  refine Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  rintro ⟨a, z, c⟩ hu ⟨b, w, d⟩ hv h
  change (a, c) = (b, d) at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have hz : (z : ℂ) = (w : ℂ) := by
    change (c : ℂ) + (x - ((a : ℂ) + (z : ℂ))) = y at hu
    change (c : ℂ) + (x - ((a : ℂ) + (w : ℂ))) = y at hv
    linear_combination hv - hu
  rw [Subtype.ext hz]

/-- An edge between active vertices preserves the physical orbit at the same phase and radius. -/
theorem eval_mem_orbit {n : ℕ} {A : Finset ℂ} {H : AddSubgroup ℂ}
    (x : ℂ) (s : ℝ) {u v : Vertex A H} (hu : dist x (center u) ≤ s)
    (hv : dist x (center v) ≤ s) (huv : Adj n u v) :
    eval x v ∈ orbit n n s s (eval x u) := by
  obtain ⟨k, hk⟩ := huv
  have hturn (w : Vertex A H) (hw : dist x (center w) ≤ s) :
      (diskPerm n w.2.2 s ^ k) (eval x w) =
        (w.2.2 : ℂ) + exp (-(2 * π * I / n)) ^ k * (x - center w) := by
    have hw' : eval x w ∈ closedBall (w.2.2 : ℂ) s := by
      simpa [eval, mem_closedBall, dist_eq_norm] using hw
    rw [Equiv.Perm.coe_pow, show (diskPerm n w.2.2 s : ℂ → ℂ) = diskRotation n w.2.2 s from rfl,
      iterate_diskRotation_of_mem hw', iterate_rotation, eval, add_sub_cancel_left]
  have hmem (w : Vertex A H) :
      (diskPerm n w.2.2 s ^ k) (eval x w) ∈ orbit n n s s (eval x w) :=
    ⟨_, pow_mem (diskPerm_mem_GG_of_mem_centers w.2.2.2) _, rfl⟩
  have heq : (diskPerm n u.2.2 s ^ k) (eval x u) =
      (diskPerm n v.2.2 s ^ k) (eval x v) := by
    rw [hturn u hu, hturn v hv]
    linear_combination hk
  rw [← orbit_eq_of_mem (hmem u), heq, orbit_eq_of_mem (hmem v)]
  exact mem_orbit_self _ _ _ _ _

/-- A walk in active vertices with heights unbounded above gives unbounded active reach from
its first vertex. -/
theorem reachesUnbounded_of_walk {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hA : ∀ b ∈ A, IsAlgebraic ℚ b)
    (hH : ∀ z : H, IsAlgebraic ℚ (z : ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {r : ℝ} (v : ℕ → Vertex A H) (hv : ∀ i, dist p (center (v i)) ≤ r)
    (hstep : ∀ i, Adj n (v i) (v (i + 1)))
    (hunbounded : ¬ BddAbove (range fun i ↦ h (v i).2.1)) :
    (stripGraph hn A h hA hH hproper).ReachesUnbounded p r (v 0) := by
  let G := stripGraph hn A h hA hH hproper
  have hpath (i : ℕ) : G.Path (G.Active p r) (v 0) (v i) := by
    induction i with
    | zero => exact .nil (hv 0)
    | succ i ih => exact ih.trans (.cons (hv i) (hstep i) (.nil (hv (i + 1))))
  intro L
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.1 hunbounded L
  exact ⟨v i, hi.le, hpath i⟩

private theorem isAlgebraic_of_unbounded {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hA : ∀ b ∈ A, IsAlgebraic ℚ b)
    (hH : ∀ z : H, IsAlgebraic ℚ (z : ℂ)) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} (v : ℕ → Vertex A H) (hv : ∀ i, dist p (center (v i)) ≤ criticalRadius n)
    (hstep : ∀ i, Adj n (v i) (v (i + 1)))
    (hunbounded : ¬ BddAbove (range fun i ↦ h (v i).2.1)) :
    IsAlgebraic ℚ (criticalRadius n) :=
  (stripGraph hn A h hA hH hproper).isAlgebraic_criticalRadius
    (hasTranslations hn A h hA hH hdense hproper) n eval (finite_eval_fiber A H) eval_mem_orbit
    ⟨p, v 0, reachesUnbounded_of_walk hn A h hA hH hproper v hv hstep hunbounded⟩

end CosetWalk

open CosetWalk in
/-- An infinite normalized switch walk at the critical radius forces that radius to be
algebraic when its pulled-back centres belong to finitely many algebraic translates of a dense
additive subgroup of algebraic numbers with a proper integer height. -/
theorem isAlgebraic_criticalRadius_of_coset_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hA : ∀ b ∈ A, IsAlgebraic ℚ b) (hH : ∀ z : H, IsAlgebraic ℚ (z : ℂ))
    (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    IsAlgebraic ℚ (criticalRadius n) := by
  choose b hb z hz using hcoset
  let v (i : ℕ) : Vertex A H := (⟨b i, hb i⟩, z i, ⟨c i, hcenter i⟩)
  have hv (i : ℕ) : center (v i) = a i := (hz i).symm
  have hactive' (i : ℕ) : dist p (center (v i)) ≤ criticalRadius n := by
    simpa only [hv] using hactive i
  have hstep' (i : ℕ) : Adj n (v i) (v (i + 1)) := by
    simpa only [Adj, hv] using hstep i
  by_cases hhigh : BddAbove (range fun i ↦ h (z i))
  · refine isAlgebraic_of_unbounded hn A (-h) hA hH hdense
      (fun B R ↦ by simpa using hproper B R) v hactive' hstep' ?_
    rintro ⟨L, hL⟩
    obtain ⟨M, hM⟩ := hhigh
    have hfin := finite_vertices A h hproper (-L) M p (criticalRadius n)
    refine hinf ((hfin.image center).subset ?_)
    rintro _ ⟨i, rfl⟩
    have hlo : -L ≤ h (z i) := by
      simpa [v, neg_le] using hL (mem_range_self i)
    exact ⟨v i, ⟨hlo, hM (mem_range_self i), hactive' i⟩, hv i⟩
  · exact isAlgebraic_of_unbounded hn A h hA hH hdense hproper v hactive' hstep' hhigh

end TDCSG.CriticalRadius

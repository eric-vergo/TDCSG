/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalShape
public import TDCSG.CriticalRadius.IntervalInward
import Mathlib.Tactic.Linarith

/-!
# Moving integrals for interval component weights

The reciprocal of component size, truncated to bounded components, is determined by
finitely many moving activity tests. When all positive-parameter components are finite, the
kept-edge count gives another family of weights with moving integrals.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Set
open scoped BigOperators

variable {ι κ : Type*} (G : IntervalSystem ι κ) {D : ℝ →ₗ[ℚ] ℝ}

/-- An endpoint velocity sends algebraic numbers to zero and moves each window inward. -/
structure Velocity (D : ℝ →ₗ[ℚ] ℝ) : Prop where
  /-- Algebraic shifts have velocity zero. -/
  alg (a : ℝ) : IsAlgebraic ℚ a → D a = 0
  /-- Lower endpoints move to the right at unit speed. -/
  lo (i : ι) : D (G.lo i) = 1
  /-- Upper endpoints move to the left at unit speed. -/
  hi (i : ι) : D (G.hi i) = -1

open scoped Classical in
/-- The reciprocal of component size on the active vertices, zero elsewhere. -/
noncomputable def weight (t : ℝ) (v : ι × ℝ) : ℝ :=
  if G.Active t v then ((G.comp (G.edges t) v).ncard : ℝ)⁻¹ else 0

open scoped Classical in
/-- The reciprocal weight on finite components with at most `M` vertices. -/
noncomputable def truncated (M : ℕ) (t : ℝ) (v : ι × ℝ) : ℝ :=
  if G.Small t v M then G.weight t v else 0

variable {G}

/-- Unit-speed endpoint velocities point inward. -/
theorem Velocity.inward (hD : G.Velocity D) : G.Inward D :=
  ⟨hD.alg, fun i ↦ by simp [hD.lo], fun i ↦ by simp [hD.hi]⟩

/-- Unit-speed deformation agrees with uniform erosion on vertices. -/
theorem Velocity.active_deform (hD : G.Velocity D) (t : ℝ) (v : ι × ℝ) :
    (G.deform D t).Active 0 v ↔ G.Active t v := by
  simp [Active, deform, hD.lo, hD.hi, sub_eq_add_neg]

/-- Unit-speed deformation agrees with uniform erosion on edges. -/
theorem Velocity.edges_deform (hD : G.Velocity D) (t : ℝ) :
    (G.deform D t).edges 0 = G.edges t := by
  ext p
  exact and_congr (hD.active_deform t (G.left p)) (hD.active_deform t (G.right p))

/-- Unit-speed deformation recovers the uniform reciprocal weight. -/
theorem Velocity.weight_deform (hD : G.Velocity D) (t : ℝ) :
    (G.deform D t).weight 0 = G.weight t := by
  classical
  funext v
  simp only [weight, hD.active_deform, hD.edges_deform]
  rfl

/-- Unit-speed deformation recovers the uniform truncated weight. -/
theorem Velocity.truncated_deform (hD : G.Velocity D) (M : ℕ) (t : ℝ) :
    (G.deform D t).truncated M 0 = G.truncated M t := by
  classical
  funext v
  have hs : (G.deform D t).Small 0 v M ↔ G.Small t v M := by
    rw [Small, hD.edges_deform]
    rfl
  simp only [truncated, hs, hD.weight_deform]

variable (G)

/-- A single finite set of label and offset tests covers all deformed windows. -/
theorem exists_finite_shape_test_deform [Finite κ] (D : ℝ →ₗ[ℚ] ℝ)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (i : ι) (M : ℕ) :
    ∃ F : Set (ι × ℝ), F.Finite ∧ (i, 0) ∈ F ∧ (∀ p ∈ F, IsAlgebraic ℚ p.2) ∧
      (∀ t x, (G.deform D t).Small 0 (i, x) M → (G.deform D t).shape 0 (i, x) ⊆ F) ∧
      ∀ t x s y, (∀ p ∈ F, (G.deform D t).Active 0 (move x p) ↔
          (G.deform D s).Active 0 (move y p)) →
        (G.deform D t).Small 0 (i, x) M →
          (G.deform D t).shape 0 (i, x) = (G.deform D s).shape 0 (i, y) :=
  G.exists_finite_shape_test_windows ha i M (fun t ↦ (G.deform D t).lo)
    (fun t ↦ (G.deform D t).hi) (fun _ ↦ 0)

private theorem active_deform_iff_mem_movingIcc (D : ℝ →ₗ[ℚ] ℝ) (t : ℝ) (i : ι) (x : ℝ) :
    (G.deform D t).Active 0 (i, x) ↔ x ∈ movingIcc D t (G.lo i) (G.hi i) := by
  simp [Active, deform, movingIcc]

/-- Under inward deformation, the truncated reciprocal weight has a moving integral. -/
theorem WeakInward.hasMovingIntegral_truncated_deform {G : IntervalSystem ι κ} [Finite κ]
    (hD : G.WeakInward D) (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (i : ι) (M : ℕ) :
    HasMovingIntegral D (fun t x ↦ (G.deform D t).truncated M 0 (i, x)) := by
  classical
  obtain ⟨F, hF, hroot, halg, _, hshape⟩ := G.exists_finite_shape_test_deform D ha i M
  let endpoints (p : ι × ℝ) := (G.lo p.1 - p.2, G.hi p.1 - p.2)
  refine hasMovingIntegral_of_interval_tests (l := G.lo i) (u := G.hi i)
    (hF.image endpoints) ?_ ?_ ?_
  · intro t x hx
    have h := mt (G.active_deform_iff_mem_movingIcc D t i x).1 hx
    simp [truncated, weight, h]
  · intro t x
    by_cases hs : (G.deform D t).Small 0 (i, x) M <;> by_cases hv : (G.deform D t).Active 0 (i, x)
    · exact ⟨(((G.deform D t).comp ((G.deform D t).edges 0) (i, x)).ncard : ℚ)⁻¹,
        by simp [truncated, weight, hs, hv]⟩
    all_goals exact ⟨0, by simp [truncated, weight, hs, hv]⟩
  · intro t x s y htests
    have hactive (p : ι × ℝ) (hp : p ∈ F) :
        (G.deform D t).Active 0 (move x p) ↔ (G.deform D s).Active 0 (move y p) := by
      rw [hD.active_deform_move_iff_mem_movingIcc t x p (halg p hp),
        hD.active_deform_move_iff_mem_movingIcc s y p (halg p hp)]
      exact htests (endpoints p) (mem_image_of_mem endpoints hp)
    have hroot' : (G.deform D t).Active 0 (i, x) ↔ (G.deform D s).Active 0 (i, y) := by
      simpa only [move, zero_add] using hactive (i, 0) hroot
    by_cases hs : (G.deform D t).Small 0 (i, x) M
    · have heq := hshape t x s y hactive hs
      have hs' := ((G.deform D t).small_iff_of_shape_eq heq).1 hs
      simp only [truncated, weight, ite_eq_left hs, ite_eq_left hs', hroot',
        (G.deform D t).ncard_comp_eq_of_shape_eq heq]
    · have hs' : ¬ (G.deform D s).Small 0 (i, y) M := fun h ↦
        hs (((G.deform D s).small_iff_of_shape_eq
          (hshape s y t x (fun p hp ↦ (hactive p hp).symm) h)).1 h)
      simp [truncated, hs, hs']

/-- The truncated integral for strictly inward velocities. -/
theorem hasMovingIntegral_truncated_deform [Finite κ] (hD : G.Inward D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (i : ι) (M : ℕ) :
    HasMovingIntegral D (fun t x ↦ (G.deform D t).truncated M 0 (i, x)) :=
  hD.weak.hasMovingIntegral_truncated_deform ha i M

/-- The truncated reciprocal weight has a moving integral for each label. -/
theorem hasMovingIntegral_truncated [Finite κ] (hD : G.Velocity D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (i : ι) (M : ℕ) :
    HasMovingIntegral D (fun t x ↦ G.truncated M t (i, x)) := by
  simpa only [hD.truncated_deform] using G.hasMovingIntegral_truncated_deform hD.inward ha i M

private theorem ncard_outgoing_eq_ncard_types (F : Set (κ × ℝ)) (i : ι) (x : ℝ) :
    (G.outgoing F (i, x)).ncard = {e : κ | G.src e = i ∧ (e, x) ∈ F}.ncard := by
  have himage :
      G.outgoing F (i, x) = (fun e : κ ↦ (e, x)) '' {e : κ | G.src e = i ∧ (e, x) ∈ F} := by
    ext p
    constructor
    · rcases p with ⟨e, y⟩
      rintro ⟨hp, hleft⟩
      have hy : y = x := congrArg Prod.snd hleft
      subst y
      exact ⟨e, ⟨congrArg Prod.fst hleft, hp⟩, rfl⟩
    · rintro ⟨e, ⟨hsrc, he⟩, rfl⟩
      exact ⟨he, Prod.ext hsrc rfl⟩
  rw [himage, ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]

open scoped Classical in
/-- At an active vertex, one minus the number of kept occurrences sourced there. -/
noncomputable def tallyWith (r : κ × ℝ → κ × ℝ → Prop) (t : ℝ) (v : ι × ℝ) : ℝ :=
  if G.Active t v then 1 - ((G.outgoing (G.kept (G.edges t) r) v).ncard : ℝ) else 0

open scoped Classical in
/-- The tally sums to one on a finite active component and to zero on an inactive one. -/
theorem sum_tallyWith [Finite κ] (r : κ × ℝ → κ × ℝ → Prop) [IsStrictTotalOrder (κ × ℝ) r]
    {t : ℝ} {u : ι × ℝ} (hfin : (G.comp (G.edges t) u).Finite) :
    (∑ v ∈ hfin.toFinset, G.tallyWith r t v) = if G.Active t u then 1 else 0 := by
  have active_of_reach {v w : ι × ℝ} (h : G.Reach (G.edges t) v w) (hv : G.Active t v) :
      G.Active t w := by
    cases h with
    | refl => exact hv
    | tail _ hs => exact hs.mem_of_edgesOn.2
  have hactive (v : ι × ℝ) (hv : v ∈ hfin.toFinset) : G.Active t v ↔ G.Active t u :=
    let h : G.Reach (G.edges t) u v := hfin.mem_toFinset.mp hv
    ⟨active_of_reach h.symm, active_of_reach h⟩
  calc
    (∑ v ∈ hfin.toFinset, G.tallyWith r t v) = ∑ v ∈ hfin.toFinset,
        if G.Active t u then 1 - ((G.outgoing (G.kept (G.edges t) r) v).ncard : ℝ)
        else 0 := by
          exact Finset.sum_congr rfl fun v hv ↦ by simp only [tallyWith, hactive v hv]
    _ = if G.Active t u then 1 else 0 := by
      split_ifs with hu
      · have hcount : (∑ v ∈ hfin.toFinset,
            ((G.outgoing (G.kept (G.edges t) r) v).ncard : ℝ)) + 1 =
            ((G.comp (G.edges t) u).ncard : ℝ) := by
          exact_mod_cast G.sum_ncard_outgoing_kept_add_one (G.edges t) r hfin
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← ncard_eq_toFinset_card _ hfin]
        linarith
      · exact Finset.sum_const_zero

variable [LinearOrder κ]

open scoped Classical in
/-- At an active vertex, one minus the number of kept occurrences sourced there. -/
noncomputable def tally (t : ℝ) (v : ι × ℝ) : ℝ :=
  G.tallyWith G.prior t v

open scoped Classical in
/-- The tally sums to one on a finite active component and to zero on an inactive one. -/
theorem sum_tally [Finite κ] {t : ℝ} {u : ι × ℝ} (hfin : (G.comp (G.edges t) u).Finite) :
    (∑ v ∈ hfin.toFinset, G.tally t v) = if G.Active t u then 1 else 0 := by
  exact G.sum_tallyWith G.prior hfin

private theorem exists_kept_cutoff_test [Finite κ] (hD : G.Velocity D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hfin : ∀ t > 0, ∀ v, (G.comp (G.edges t) v).Finite) (e : κ) :
    ∃ p : ℝ × ℝ, ∀ t > 0, ∀ x, (e, x) ∈ G.kept (G.edges t) G.prior ↔
      x ∈ movingIcc D t (G.lower e) (G.upper e) \ movingIcc D t p.1 p.2 := by
  have hlo : D (G.lower e) = 1 := by
    simp [lower, max_def, apply_ite, map_sub, hD.lo, hD.alg _ (ha e)]
  have hhi : D (G.upper e) = -1 := by
    simp [upper, min_def, apply_ite, map_sub, hD.hi, hD.alg _ (ha e)]
  have hwindow (t x : ℝ) :
      (e, x) ∈ G.edges t ↔ x ∈ movingIcc D t (G.lower e) (G.upper e) := by
    simp [G.mem_edges_iff, movingIcc, hlo, hhi, sub_eq_add_neg]
  rcases G.kept_cutoff ha hfin e with h | ⟨c, ⟨i, hc⟩, h⟩
  -- A type without a cutoff excludes the same empty interval at every parameter.
  · refine ⟨(1, 0), fun t ht x ↦ ?_⟩
    have hempty : movingIcc D t 1 0 = ∅ := by simp [movingIcc, hD.alg 1 isAlgebraic_one]
    rw [h t ht, hwindow, hempty, sdiff_empty]
  · refine ⟨(c, G.upper e), fun t ht x ↦ ?_⟩
    have hDc : D c = 1 := by
      have hz := hD.alg _ hc
      rw [map_sub, hD.lo] at hz
      exact sub_eq_zero.mp hz
    rw [h t ht, hwindow, mem_sdiff]
    refine and_congr_right fun hx ↦ ?_
    have hx' : x ≤ G.upper e - t := by simpa [movingIcc, hlo, hhi, sub_eq_add_neg] using hx.2
    simp [movingIcc, hDc, hhi, ← sub_eq_add_neg, hx', not_le]

/-- An arbitrary family of moving cutoffs defines an extension of the tally. The extension
agrees with the tally at every parameter where the cutoffs describe the kept occurrences. -/
theorem exists_hasMovingIntegral_tally_of_cutoff [Finite κ] (D : ℝ →ₗ[ℚ] ℝ)
    (cutoff : κ → ℝ × ℝ) :
    ∃ g : ℝ → ι × ℝ → ℝ,
      (∀ t, (∀ e x, (e, x) ∈ G.kept ((G.deform D t).edges 0) G.prior ↔
          x ∈ movingIcc D t (G.lower e) (G.upper e) \
            movingIcc D t (cutoff e).1 (cutoff e).2) →
        g t = (G.deform D t).tallyWith G.prior 0) ∧
      (∀ i, HasMovingIntegral D (fun t x ↦ g t (i, x))) ∧
      ∀ t i, ∃ S : Set (ℝ × ℝ), S.Finite ∧
        ∀ x y, (∀ p ∈ S, x ∈ Icc p.1 p.2 ↔ y ∈ Icc p.1 p.2) →
          g t (i, x) = g t (i, y) := by
  classical
  let window (e : κ) := (G.lower e, G.upper e)
  let types (t : ℝ) (i : ι) (x : ℝ) : Set κ := {e | G.src e = i ∧
    x ∈ movingIcc D t (window e).1 (window e).2 \ movingIcc D t (cutoff e).1 (cutoff e).2}
  let g (t : ℝ) (v : ι × ℝ) : ℝ :=
    if v.2 ∈ movingIcc D t (G.lo v.1) (G.hi v.1) then 1 - ((types t v.1 v.2).ncard : ℝ)
    else 0
  have hg (t : ℝ) (hcut : ∀ e x, (e, x) ∈ G.kept ((G.deform D t).edges 0) G.prior ↔
      x ∈ movingIcc D t (G.lower e) (G.upper e) \
        movingIcc D t (cutoff e).1 (cutoff e).2) :
      g t = (G.deform D t).tallyWith G.prior 0 := by
    funext ⟨i, x⟩
    have htypes : types t i x =
        {e : κ | G.src e = i ∧ (e, x) ∈ G.kept ((G.deform D t).edges 0) G.prior} := by
      ext e
      exact and_congr Iff.rfl (hcut e x).symm
    simp only [g, tallyWith, G.active_deform_iff_mem_movingIcc D, ncard_outgoing_eq_ncard_types,
      htypes]
    rfl
  let S (i : ι) : Set (ℝ × ℝ) := insert (G.lo i, G.hi i) (range window ∪ range cutoff)
  have hS (i : ι) : (S i).Finite := ((finite_range window).union (finite_range cutoff)).insert _
  have hread (i : ι) (t x s y : ℝ)
      (htests : ∀ p ∈ S i, x ∈ movingIcc D t p.1 p.2 ↔ y ∈ movingIcc D s p.1 p.2) :
      g t (i, x) = g s (i, y) := by
    have htypes : types t i x = types s i y := by
      ext e
      have hw : window e ∈ S i := mem_insert_of_mem _ (Or.inl (mem_range_self e))
      have hc : cutoff e ∈ S i := mem_insert_of_mem _ (Or.inr (mem_range_self e))
      exact and_congr Iff.rfl (and_congr (htests _ hw) (not_congr (htests _ hc)))
    have hroot := htests _ (mem_insert (G.lo i, G.hi i) _)
    simp only [g, hroot, htypes]
  refine ⟨g, hg, fun i ↦ hasMovingIntegral_of_interval_tests (l := G.lo i) (u := G.hi i)
    (hS i) ?_ ?_ (hread i), ?_⟩
  · intro t x hx
    simp [g, hx]
  · intro t x
    by_cases hx : x ∈ movingIcc D t (G.lo i) (G.hi i)
    · exact ⟨1 - ((types t i x).ncard : ℚ), by simp [g, hx]⟩
    · exact ⟨0, by simp [g, hx]⟩
  · intro t i
    let endpoints (p : ℝ × ℝ) := (p.1 + t * D p.1, p.2 + t * D p.2)
    refine ⟨endpoints '' S i, (hS i).image _, fun x y htests ↦ ?_⟩
    exact hread i t x t y fun p hp ↦ htests (endpoints p) (mem_image_of_mem _ hp)

/-- If all positive-parameter components are finite, the tally has a moving-integral
extension and at each positive parameter is determined by finitely many interval tests. -/
theorem exists_hasMovingIntegral_tally [Finite κ] (hD : G.Velocity D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hfin : ∀ t > 0, ∀ v, (G.comp (G.edges t) v).Finite) :
    ∃ g : ℝ → ι × ℝ → ℝ, (∀ t > 0, g t = G.tally t) ∧
      (∀ i, HasMovingIntegral D (fun t x ↦ g t (i, x))) ∧
      ∀ t > 0, ∀ i, ∃ S : Set (ℝ × ℝ), S.Finite ∧
        ∀ x y, (∀ p ∈ S, x ∈ Icc p.1 p.2 ↔ y ∈ Icc p.1 p.2) →
          G.tally t (i, x) = G.tally t (i, y) := by
  choose cutoff hcutoff using G.exists_kept_cutoff_test hD ha hfin
  obtain ⟨g, hg, hgm, htest⟩ := G.exists_hasMovingIntegral_tally_of_cutoff D cutoff
  have heq (t : ℝ) (ht : 0 < t) : g t = G.tally t := by
    have h := hg t (by rw [hD.edges_deform]; exact fun e ↦ hcutoff e t ht)
    classical
    funext v
    simp only [h, tally, tallyWith, hD.active_deform, hD.edges_deform]
    rfl
  exact ⟨g, heq, hgm, fun t ht ↦ heq t ht ▸ htest t⟩

end TDCSG.CriticalRadius.IntervalSystem

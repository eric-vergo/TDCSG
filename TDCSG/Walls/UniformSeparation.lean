/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FoldStabilizer
public import TDCSG.Continuation.AttainmentExact
public import TDCSG.CriticalRadius.ChordReach
import TDCSG.Physics.ExteriorCuts
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Separating limits by strict words

* `exists_strict_separator`: let `r ≥ necklaceRadius 5`. For an interior point
  `z` off the necklace at equality and a distinct point `y` in the closed union,
  some word valid at `z` with slack sends `y` outside by its unrestricted action.
* `EventuallySync.dist_eq`: if each fixed group element eventually fixes both
  points or neither, each fixed element eventually preserves their distance.
* `EventuallySync.limit_eq`: for such pairs converging to `z,y` as above, with
  first coordinate eventually different from `z`, the limits agree.
-/

@[expose] public section

open Set Metric Equiv Filter Topology TDCSG.Continuation TDCSG.CriticalRadius

namespace TDCSG.Supercritical

variable {I : Type*} {L : Filter I} {r : ℝ} {x q : I → ℂ} {z y : ℂ}

/-- Every individual group element eventually has matching fixed-point tests. -/
def EventuallySync (L : Filter I) (r : ℝ) (x q : I → ℂ) : Prop :=
  ∀ g : GG 5 5 r r, ∀ᶠ i in L, g.val (x i) = x i ↔ g.val (q i) = q i

/-- Transporting both points by one fixed permutation conjugates the tests. -/
theorem EventuallySync.apply (h : EventuallySync L r x q) (g : GG 5 5 r r) :
    EventuallySync L r (fun i ↦ g.val (x i)) (fun i ↦ g.val (q i)) := by
  intro f
  filter_upwards [h (g⁻¹ * f * g)] with i hi
  change g.val⁻¹ (f.val (g.val (x i))) = x i ↔ g.val⁻¹ (f.val (g.val (q i))) = q i at hi
  rwa [Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq] at hi

private theorem perm_of_moved {l : Letter} (hm : l.perm 5 r z ≠ z) :
    l.perm 5 r z = l.glob 5 z := by
  apply Letter.perm_apply_of_mem
  by_contra hn
  have hf : diskPerm 5 l.center r z = z := diskRotation_of_notMem hn
  apply hm
  cases l
  · exact hf
  · exact Perm.inv_eq_iff_eq.mpr hf.symm
  · exact hf
  · exact Perm.inv_eq_iff_eq.mpr hf.symm

private theorem glob_isometry (l : Letter) : Isometry (l.glob 5) :=
  Exterior.isometry_global 5 [l]

private theorem EventuallySync.dist_word (h : EventuallySync L r x q) (w : List Letter) :
    ∀ᶠ i in L, dist (applyWord 5 r w (x i)) (applyWord 5 r w (q i)) =
      dist (x i) (q i) := by
  induction w generalizing x q with
  | nil => exact Eventually.of_forall fun _ ↦ rfl
  | cons l w ih =>
    let g : GG 5 5 r r := ⟨_, l.perm_mem_GG 5 r⟩
    filter_upwards [h g, ih (h.apply g)] with i hi ht
    apply ht.trans
    by_cases he : g.val (x i) = x i
    · rw [he, hi.mp he]
    · change dist (l.perm 5 r (x i)) (l.perm 5 r (q i)) = _
      rw [perm_of_moved he, perm_of_moved (hi.not.mp he)]
      exact (glob_isometry l).dist_eq _ _

/-- For each fixed permutation, the pair eventually retains its original distance. -/
theorem EventuallySync.dist_eq (h : EventuallySync L r x q) (g : GG 5 5 r r) :
    ∀ᶠ i in L, dist (g.val (x i)) (g.val (q i)) = dist (x i) (q i) := by
  obtain ⟨w, hw⟩ := exists_applyWord_eq g.property
  simpa only [hw] using h.dist_word w

/-- A pure translation can send the first point into the open union off the necklace
while sending the second outside the entire closed union. -/
private theorem separating_translation (hr : 0 < r) (hy : y ∈ closedUnion r) (hne : z ≠ y) :
    ∃ w, globalWord 5 w z ∈ openUnion r ∧ globalWord 5 w z ∉ fiveNecklace ∧
      globalWord 5 w y ∉ closedUnion r := by
  have hd := (Five.dense_translations z).inter_of_isOpen_right
    (fiveNecklace_finite.countable.dense_compl ℝ) fiveNecklace_finite.isClosed.isOpen_compl
  have hc : IsCompact (closedUnion r) :=
    (isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)
  let f : ℂ → ℝ := fun p ↦ (p * star (y - z)).re
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn ⟨y, hy⟩ hf.continuousOn
  have hout : p + (y - z) ∉ closedUnion r := by
    intro h
    have hb : f (p + (y - z)) ≤ f p := hm h
    unfold f at hb
    rw [add_mul, Complex.add_re, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hb
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - z)] :
      ‖y - z‖ = 0))).symm
  let U := (fun t ↦ t + (y - z)) ⁻¹' (closedUnion r)ᶜ
  have ho : IsOpen U := (isClosed_closedUnion r).isOpen_compl.preimage (by fun_prop)
  rw [← closure_openUnion hr] at hp
  have hv : IsOpen (openUnion r) := isOpen_ball.union isOpen_ball
  obtain ⟨t, ⟨⟨w, hw⟩, hn⟩, ht, he⟩ := hd.exists_mem_open (ho.inter hv)
    (mem_closure_iff.mp hp U ho hout)
  refine ⟨w, ?_, ?_, ?_⟩
  · rwa [hw, show z + (t - z) = t by ring]
  · rw [hw, show z + (t - z) = t by ring]
    exact hn
  · rw [hw, show y + (t - z) = t + (y - z) by ring]
    exact ht

/-- The unrestricted action separates the second point, while the first admits a word
with the same global action and strict slack. -/
theorem exists_strict_separator (hr : necklaceRadius 5 ≤ r) (hz : z ∈ openUnion r)
    (hn : r = necklaceRadius 5 → z ∉ fiveNecklace) (hy : y ∈ closedUnion r) (hne : z ≠ y) :
    ∃ t < r, ∃ w, WordValid 5 t w z z ∧ globalWord 5 w y ∉ closedUnion r := by
  obtain ⟨v, hv, hvn, hout⟩ :=
    separating_translation (by linarith [two_lt_necklaceRadius_five]) hy hne
  have h : superRadius 5 5 < r ∨ (5 = 5 ∧ r = necklaceRadius 5) := by
    rw [superRadius_five_eq_necklaceRadius]
    exact hr.lt_or_eq.imp_right fun he ↦ ⟨rfl, he.symm⟩
  obtain ⟨t, ht, w, he, hw⟩ := strict_of_supercritical_endpoints five_admissible h
    ⟨v, rfl⟩ hz hv (fun _ ↦ hn) (fun _ _ ↦ hvn)
  exact ⟨t, ht, w, hw, by rwa [he]⟩

/-- Strict validity at the first limit forces the second trajectory to follow the
unrestricted rotations eventually. Avoiding the first limit excludes centre hits. -/
private theorem EventuallySync.strict_walk (h : EventuallySync L r x q)
    (hx : Tendsto x L (𝓝 z)) (hq : Tendsto q L (𝓝 y)) (hne : ∀ᶠ i in L, x i ≠ z)
    {t : ℝ} (ht : t < r) {w : List Letter} (hw : WordValid 5 t w z z) :
    Tendsto (fun i ↦ applyWord 5 r w (q i)) L (𝓝 (globalWord 5 w y)) := by
  induction w generalizing x q z y with
  | nil => exact hq
  | cons l w ih =>
    obtain ⟨hz, -, hw⟩ := hw
    let g : GG 5 5 r r := ⟨_, l.perm_mem_GG 5 r⟩
    have hg := glob_isometry l
    have hmem : ∀ᶠ i in L, x i ∈ closedBall l.center r := by
      have hb : z ∈ ball l.center r := closedBall_subset_ball ht hz
      exact (hx.eventually (isOpen_ball.eventually_mem hb)).mono fun _ hi ↦
        ball_subset_closedBall hi
    have hctr : ∀ᶠ i in L, x i ≠ l.center := by
      by_cases he : z = l.center
      · rwa [← he]
      exact hx.eventually (eventually_ne_nhds he)
    have he : ∀ᶠ i in L, g.val (x i) = l.glob 5 (x i) :=
      hmem.mono fun _ hi ↦ Letter.perm_apply_of_mem hi
    have he' : ∀ᶠ i in L, g.val (q i) = l.glob 5 (q i) := by
      filter_upwards [he, hctr, h g] with i hi hc hs
      apply perm_of_moved
      intro hf
      have hm : l.glob 5 (x i) = x i := hi.symm.trans (hs.mpr hf)
      unfold Letter.glob at hm
      apply mul_ne_zero (sub_ne_zero.mpr (Exterior.factor_ne_one (by decide : 1 < 5) l))
        (sub_ne_zero.mpr hc)
      linear_combination hm
    refine ih (h.apply g) ((hg.continuous.tendsto z |>.comp hx).congr' (EventuallyEq.symm he))
      ((hg.continuous.tendsto y |>.comp hq).congr' (EventuallyEq.symm he')) ?_ hw
    filter_upwards [he, hne] with i hi hn
    rw [hi]
    exact hg.injective.ne hn

/-- If every fixed test eventually agrees, a nonconstant approach to a strict interior
point off the exceptional necklace forces the second limit to be the same. -/
theorem EventuallySync.limit_eq [L.NeBot] (h : EventuallySync L r x q)
    (hr : necklaceRadius 5 ≤ r) (hz : z ∈ openUnion r)
    (hn : r = necklaceRadius 5 → z ∉ fiveNecklace) (hy : y ∈ closedUnion r)
    (hx : Tendsto x L (𝓝 z)) (hq : Tendsto q L (𝓝 y))
    (hne : ∀ᶠ i in L, x i ≠ z) (hm : ∀ᶠ i in L, q i ∈ closedUnion r) : z = y := by
  by_contra hne'
  obtain ⟨t, ht, w, hw, hout⟩ := exists_strict_separator hr hz hn hy hne'
  apply hout
  apply (isClosed_closedUnion r).mem_of_tendsto (h.strict_walk hx hq hne ht hw)
  filter_upwards [hm] with i hi
  exact closure_orbit_subset_closedUnion hi
    (subset_closure (applyWord_mem_orbit w (mem_orbit_self 5 5 r r (q i))))

end TDCSG.Supercritical

end

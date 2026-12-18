/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PrefixSafe
public import TDCSG.Suspension.ItineraryValidity
import TDCSG.Suspension.ClockWords
import TDCSG.CriticalRadius.IntervalOrbit
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Avoiding a censor along a translated critical chord -/

@[expose] public noncomputable section

open Metric Set Real Filter Topology TDCSG.Suspension
open TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family TDCSG.Walls.OrbitMeter

namespace TDCSG.ThinWall

local notation "R" => criticalRadius 5

variable {r : ℝ} {a : ℂ} {D : Set ℂ}

theorem continuous_five_word (w : List Letter) : Continuous (globalWord 5 w) := by
  rw [← run_disks]
  exact ((disks 5).isometry_run w).continuous

/-- Offsets for which this prefix sends some point of the closed chord into the censor. -/
def badShift (D : Set ℂ) (w : List Letter) : Set ℂ :=
  {a | ∃ t ∈ Icc (-1 : ℝ) 1,
    globalWord 5 w (a + fiveChord.point t) ∈ D}

theorem badShift_closed (hc : IsClosed D) (w : List Letter) : IsClosed (badShift D w) := by
  let T := Icc (-1 : ℝ) 1
  let f (p : ℂ × T) := globalWord 5 w (p.1 + fiveChord.point p.2)
  have hf : Continuous f := (continuous_five_word w).comp
    (show Continuous (fun p : ℂ × T ↦ p.1 + fiveChord.point p.2) by
      unfold Chord.point
      fun_prop)
  have he : badShift D w = Prod.fst '' (f ⁻¹' D) := by
    ext a
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨(a, ⟨t, ht⟩), h, rfl⟩,
      fun ⟨⟨_, t⟩, h, e⟩ ↦ ⟨t, t.property, e ▸ h⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hc.preimage hf)

/-- A strict word whose global prefixes miss the censor stays in this component. -/
theorem component_word {z : ℂ} (hz : z ∈ component 5 r D a) {w : List Letter}
    (hw : wordCost 5 w z < r) (h : ∀ u : List Letter, u <+: w → globalWord 5 u z ∉ D) :
    globalWord 5 w z ∈ component 5 r D a := by
  obtain ⟨v, hv, rfl⟩ := hz
  have hvalid := (wordCost_le_iff ((wordCost_nonneg ..).trans hw.le)).mp hw.le
  refine ⟨v ++ w, ?_, by rw [applyWord_append,
    IntervalWalk.applyWord_eq_globalWord_of_valid hvalid]⟩
  intro u hu
  rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append v w) with h' | ⟨t, rfl⟩
  · exact hv u h'
  have ht := (List.prefix_append_right_inj v).mp hu
  obtain ⟨l, rfl⟩ := ht
  rw [applyWord_append, IntervalWalk.applyWord_eq_globalWord_of_valid
    ((wordValid_append_iff t l _).mp hvalid).1]
  exact h t (List.prefix_append t l)

/-- The same persistence holds on the closure for points avoiding every word. -/
theorem closure_word {z : ℂ} (hz : z ∈ closure (component 5 r D a)) (hc : IsClosed D)
    (h : ∀ u, globalWord 5 u z ∉ D) {w : List Letter} (hw : wordCost 5 w z < r) :
    globalWord 5 w z ∈ closure (component 5 r D a) := by
  classical
  have hs : ∀ᶠ y in 𝓝 z, ∀ u ∈ w.inits.toFinset, globalWord 5 u y ∉ D := by
    refine (eventually_all_finite w.inits.toFinset.finite_toSet).mpr fun u _ ↦ ?_
    exact (hc.isOpen_compl.preimage (continuous_five_word u)).mem_nhds (h u)
  refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  have hcost := (lipschitzWith_wordCost 5 w).continuous.continuousAt.eventually_lt
    continuousAt_const hw
  have hU' : ∀ᶠ y in 𝓝 z, globalWord 5 w y ∈ U := (continuous_five_word w).continuousAt hU
  obtain ⟨y, ⟨hy, hys, hyU⟩, hym⟩ := mem_closure_iff_nhds.mp hz _ (hcost.and (hs.and hU'))
  exact ⟨_, hyU, component_word hym hy fun u hu ↦ hys u (List.mem_toFinset.mpr
    ((List.mem_inits ..).mpr hu))⟩

/-- One such point in the central disk gives all common accumulation points. -/
theorem spread {z : ℂ} (hz : z ∈ closure (component 5 r D a)) (hc : IsClosed D)
    (h : ∀ u, globalWord 5 u z ∉ D) (hb : z ∈ ball 0 (r - R)) :
    strictSublevelClosure r ⊆ closure (component 5 r D a) := by
  refine closure_minimal ?_ isClosed_closure
  intro y hy
  have hlt : R + dist 0 z < r := by
    rw [dist_comm, add_comm]
    exact lt_sub_iff_add_lt.mp (mem_ball.mp hb)
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt hlt (show seedThreshold 5 y < r from hy))
  have hz' := infinite_orbit_add_dist Supercritical.five_critical_coexistence.1 z
  have hs' := (lt_of_le_of_lt (le_max_left _ _) hs).le
  have hi := hz'.mono (orbit_mono 5 5 hs' hs' z)
  have hpos : 0 ≤ s := (fiveChord.radius_pos.le.trans
    (le_add_of_nonneg_right dist_nonneg)).trans hs'
  have hy' : y ∈ strictSublevelClosure s :=
    subset_closure (lt_of_le_of_lt (le_max_right _ _) hs)
  refine closure_minimal ?_ isClosed_closure (strictSublevelClosure_subset_closure_orbit hi hy')
  intro p hp
  obtain ⟨_, ⟨w, rfl, hv⟩, he⟩ := (mem_orbit_iff_active (by decide)).mp hp
  rw [← he]
  exact closure_word hz hc h (((wordCost_le_iff hpos).mpr hv).trans_lt hsr)

private lemma rotation_dense {S : Set ℝ} {τ : ℝ} (hi : Irrational τ)
    (hzero : 1 / 2 ∈ S) (h : ∀ t ∈ Ico (0 : ℝ) 1, t ∈ S → Int.fract (t + τ) ∈ S) :
    Ioo 0 1 ⊆ closure S := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hk (k : ℕ) : Int.fract (1 / 2 + k * τ) ∈ S := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr (by norm_num)]
      exact hzero
    | succ k ih =>
      have hs := h _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ih
      rwa [Int.fract_fract_add, add_assoc, ← add_one_mul, ← Nat.cast_succ] at hs
  have hd : DenseRange (fun k : ℕ ↦ k • (τ : AddCircle (1 : ℝ))) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using hi
  have ho : IsOpenMap (fun t : ℝ ↦ ((t - 1 / 2 : ℝ) : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenMap_coe.comp (isOpenMap_sub_right _)
  intro t ht
  by_contra hn
  let U := Ioo (0 : ℝ) 1 ∩ (closure S)ᶜ
  obtain ⟨k, y, hy, he⟩ := hd.exists_mem_open
    (ho _ (isOpen_Ioo.inter isClosed_closure.isOpen_compl))
    ((show U.Nonempty from ⟨t, ht, hn⟩).image _)
  have he' : y = Int.fract (1 / 2 + k * τ) := by
    apply AddCircle.injOn_coe_Ico 1 0
    · rw [zero_add]
      exact Ioo_subset_Ico_self hy.1
    · rw [zero_add]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    dsimp only at he
    rw [AddCircle.coe_sub, sub_eq_iff_eq_add, ← AddCircle.coe_nsmul, nsmul_eq_mul] at he
    rw [AddCircle.coe_fract, add_comm, AddCircle.coe_add]
    exact he
  exact hy.2 (subset_closure (he'.symm ▸ hk k))

def chordWords : Finset (List Letter) :=
  [fiveChord.first, fiveChord.second, fiveChord.third].toFinset

private lemma mem_chordWords (t : ℝ) : fiveChord.word t ∈ chordWords := by
  unfold Chord.word chordWords
  split
  · simp
  · split <;> simp

private lemma chord_aux (ha : a ∈ ball 0 (r - R)) (haD : a ∉ D)
    (hs : ∀ w ∈ chordWords, ∀ u : List Letter, u <+: w → a ∉ badShift D u)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    a + fiveChord.point t ∈ closure (component 5 r D a) := by
  let f (s : ℝ) := a + fiveChord.point (fiveChord.phase s)
  have hz : 1 / 2 ∈ f ⁻¹' component 5 r D a := by
    have hf : f (1 / 2) = a := by norm_num [f, Chord.phase, Chord.point]
    rw [mem_preimage, hf]
    exact mem_component_self.mpr haD
  have hi : Irrational fiveChord.tau := fiveChord_tau.symm ▸ alpha_irrational
  have hd : Ioo (0 : ℝ) 1 ⊆ closure (f ⁻¹' component 5 r D a) := by
    refine rotation_dense hi hz ?_
    intro s hsm hy
    let q := fiveChord.phase s
    have hq := fiveChord.phase_mem hsm
    have hc : wordCost 5 (fiveChord.word q) (f s) < r := by
      have hl := (lipschitzWith_wordCost 5 (fiveChord.word q)).dist_le_mul (f s)
        (fiveChord.point q)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hl
      have he : dist (f s) (fiveChord.point q) = dist a 0 := by
        rw [dist_eq_norm, dist_eq_norm, sub_zero]
        simp [f, q]
      rw [he] at hl
      linarith only [(le_abs_self _).trans hl, fiveChord.cost_le hq, mem_ball.mp ha]
    have hh := component_word hy hc (fun u hu h ↦
      hs _ (mem_chordWords q) u hu ⟨q, ⟨hq.1, hq.2.le⟩, h⟩)
    rw [fiveChord.globalWord_eq, show f s = a + fiveChord.point q from rfl,
      add_assoc, add_sub_cancel, show fiveChord.next q = _ from fiveChord.next_phase hsm] at hh
    exact hh
  have hmap : MapsTo f (f ⁻¹' component 5 r D a) (component 5 r D a) := fun _ h ↦ h
  have hf : Continuous f := by unfold f Chord.point Chord.phase; fun_prop
  have ht' : (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : fiveChord.phase ((t + 1) / 2) = t := by
    change (2 * ((t + 1) / 2) - 1) * 1 = t
    ring
  exact he ▸ (show a + fiveChord.point (fiveChord.phase ((t + 1) / 2)) ∈
    closure (component 5 r D a) from hmap.closure hf (hd ht'))

/-- Prefixes of all three critical return words, including the empty prefix. -/
def chordPrefixes : Finset (List Letter) :=
  chordWords.biUnion fun w ↦ w.inits.toFinset

theorem off_censor (hs : ∀ u ∈ chordPrefixes, a ∉ badShift D u) : a ∉ D := by
  have he : [] ∈ chordPrefixes := Finset.mem_biUnion.mpr
    ⟨_, mem_chordWords 0, List.mem_toFinset.mpr ((List.mem_inits ..).mpr ⟨_, rfl⟩)⟩
  exact fun h ↦ hs [] he ⟨0, by norm_num, by simpa [globalWord, Chord.point] using h⟩

/-- Missing the finitely many prefix segments recovers a dense walk, regardless
of the size or regularity of the forbidden set. -/
theorem chord_subset (ha : a ∈ ball 0 (r - R)) (hs : ∀ u ∈ chordPrefixes, a ∉ badShift D u)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    a + fiveChord.point t ∈ closure (component 5 r D a) :=
  chord_aux ha (off_censor hs) (fun w hw u hu ↦ hs u
    (Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr ((List.mem_inits ..).mpr hu)⟩)) ht

end TDCSG.ThinWall

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ThinWallBasic
public import TDCSG.Tensor.CensoredSweepOrbit
public import TDCSG.Tensor.ClearanceLower
public import TDCSG.Continuation.Attainment
import TDCSG.CriticalRadius.IntervalOrbit

/-! # Finite fivefold placements protected along every prefix -/

@[expose] public noncomputable section

open Metric Set Real Filter Topology
open TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family TDCSG.Walls.OrbitMeter
open TDCSG.Tensor TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open Capacity Capacity.Clearance

namespace TDCSG.ThinWall

variable {ι : Type} {r ρ s ε : ℝ} {x : ℂ} {D : Set ℂ} {m k : ℕ}

/-- The words and a common activation bound below `r` work on a whole central ball.
After the censor is given an open part of that ball survives in every infinite orbit. -/
def Protected {ι : Type} (r ρ : ℝ) (w : ι → List Letter) (P : (ι → ℂ) → Prop) : Prop :=
  ∃ δ > 0, ∃ s < r, (∀ a ∈ ball (0 : ℂ) δ, a ∈ ball (0 : ℂ) ρ ∧
    (∀ i, wordCost 5 (w i) a ≤ s) ∧ P (fun i ↦ applyWord 5 r (w i) a)) ∧
    ∀ D : Set ℂ, IsNowhereDense D → ∃ U : Set ℂ, IsOpen U ∧ U ⊆ ball (0 : ℂ) δ ∧
      (∀ a ∈ U, a ∉ closure D ∧ ∀ i, Safe 5 r (closure D) a (w i)) ∧
      ∀ x, (orbit 5 5 r r x).Infinite → (U ∩ orbit 5 5 r r x).Nonempty

private theorem global_isometry (w : List Letter) : Isometry (globalWord 5 w) := by
  rw [← run_disks]
  exact (disks 5).isometry_run w

private theorem preimage_thin (hD : IsNowhereDense D) (w : List Letter) :
    IsNowhereDense (globalWord 5 w ⁻¹' D) := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := globalWord 5 w
      invFun := globalWord 5 (w.reverse.map inverseLetter)
      left_inv := globalWord_reverse_inverse 5 w
      right_inv := Function.LeftInverse.rightInverse_of_injective
        (globalWord_reverse_inverse 5 w) (global_isometry _).injective
      continuous_toFun := (global_isometry _).continuous
      continuous_invFun := (global_isometry _).continuous }
  change interior (closure (e ⁻¹' D)) = ∅
  rw [← e.preimage_closure, ← e.preimage_interior, hD, preimage_empty]

private theorem run_prefix {a : ℂ} {u w : List Letter}
    (hw : wordCost 5 w a < r) (hu : u <+: w) :
    applyWord 5 r u a = globalWord 5 u a := by
  obtain ⟨v, rfl⟩ := hu
  have hv := (wordCost_le_iff ((wordCost_nonneg ..).trans hw.le)).mp hw.le
  exact IntervalWalk.applyWord_eq_globalWord_of_valid ((wordValid_append_iff u v a).mp hv).1

private theorem protected_of_ball [Finite ι] {w : ι → List Letter} {P : (ι → ℂ) → Prop}
    (hr : criticalRadius 5 < r) {δ : ℝ} (hδ : 0 < δ) (hs : s < r)
    (h : ∀ a ∈ ball (0 : ℂ) δ, a ∈ ball (0 : ℂ) ρ ∧
      (∀ i, wordCost 5 (w i) a ≤ s) ∧ P (fun i ↦ applyWord 5 r (w i) a)) :
    Protected r ρ w P := by
  classical
  refine ⟨δ, hδ, s, hs, h, ?_⟩
  intro D hD
  let E := D ∪ ⋃ i, ⋃ u ∈ (w i).inits.toFinset, globalWord 5 u ⁻¹' closure D
  have he : IsNowhereDense E := hD.union (IsNowhereDense.iUnion fun _ ↦
    IsNowhereDense.biUnion fun u _ ↦ preimage_thin hD.closure u)
  let B := ball (0 : ℂ) δ ∩ ball 0 (r - criticalRadius 5)
  have ho : IsOpen B := isOpen_ball.inter isOpen_ball
  have hb : (0 : ℂ) ∈ B := ⟨mem_ball_self hδ, mem_ball_self (sub_pos.mpr hr)⟩
  have hn : (B \ closure E).Nonempty := by
    by_contra hn
    have hsub : B ⊆ closure E := fun a ha ↦ by_contra fun hc ↦ hn ⟨a, ha, hc⟩
    exact (show (interior (closure E)).Nonempty from
      ⟨0, interior_maximal hsub ho hb⟩).ne_empty he
  have hu := ho.sdiff (isClosed_closure (s := E))
  refine ⟨_, hu, sdiff_subset.trans inter_subset_left, ?_, ?_⟩
  · intro a ha
    refine ⟨fun hd ↦ ha.2 (closure_mono subset_union_left hd), ?_⟩
    intro i u hu'
    rw [run_prefix ((h a ha.1.1).2.1 i |>.trans_lt hs) hu']
    exact fun hd ↦ ha.2 (subset_closure (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr
      ⟨u, List.mem_toFinset.mpr ((List.mem_inits ..).mpr hu'), hd⟩⟩)))
  · intro x hx
    obtain ⟨a, ha⟩ := hn
    have hm := (closedBall_subset_strictSublevelClosure hr
      (zero_mem_closedSublevel le_rfl)).trans (strictSublevelClosure_subset_closure_orbit hx)
    exact mem_closure_iff_nhds.mp (hm (ball_subset_closedBall ha.1.2)) _ (hu.mem_nhds ha)

/-- Transfer any stable finite placement from the zero orbit at a smaller radius.
The tested property may involve the whole tuple. -/
theorem protect [Finite ι] {p : ι → ℂ} {P : (ι → ℂ) → Prop}
    (hs : criticalRadius 5 < s) (hsr : s < r) (hρ : 0 < ρ)
    (hp : ∀ i, p i ∈ orbit 5 5 s s 0) (hP : ∀ᶠ y in 𝓝 p, P y) :
    ∃ w, Protected r ρ w P := by
  have hpos : 0 < s := lt_trans (by rw [criticalRadius_five]; positivity) hs
  have hword (i : ι) : ∃ w, globalWord 5 w 0 = p i ∧ wordCost 5 w 0 ≤ s := by
    obtain ⟨_, ⟨w, rfl, hv⟩, he⟩ := (mem_orbit_iff_active (by decide)).mp (hp i)
    exact ⟨w, he, (wordCost_le_iff hpos.le).mpr hv⟩
  choose w hw hc using hword
  obtain ⟨t, hst, htr⟩ := exists_between hsr
  have hcost : ∀ᶠ a in 𝓝 (0 : ℂ), ∀ i, wordCost 5 (w i) a ≤ t :=
    eventually_all.mpr fun i ↦
      ((lipschitzWith_wordCost 5 (w i)).continuous.continuousAt.eventually_lt
        continuousAt_const ((hc i).trans_lt hst)).mono fun _ h ↦ h.le
  have hcont : Continuous (fun a ↦ fun i ↦ globalWord 5 (w i) a) :=
    continuous_pi fun i ↦ (global_isometry _).continuous
  have ht : Tendsto (fun a ↦ fun i ↦ globalWord 5 (w i) a) (𝓝 0) (𝓝 p) := by
    simpa only [ContinuousAt, hw] using hcont.continuousAt (x := 0)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    ((eventually_mem_nhds_iff.mpr (ball_mem_nhds (0 : ℂ) hρ)).and (hcost.and (ht.eventually hP)))
  refine ⟨w, protected_of_ball (hs.trans hsr) hδ htr ?_⟩
  intro a ha
  obtain ⟨haρ, hac, hap⟩ := hb ha
  have he : (fun i ↦ applyWord 5 r (w i) a) = fun i ↦ globalWord 5 (w i) a :=
    funext fun i ↦ run_prefix ((hac i).trans_lt htr) (List.prefix_refl _)
  exact ⟨mem_of_mem_nhds haρ, hac, he.symm ▸ hap⟩

/-- Specialize the common words to one anchor in a prescribed infinite orbit. -/
theorem Protected.anchor {w : ι → List Letter} {P : (ι → ℂ) → Prop}
    (h : Protected r ρ w P) (hx : (orbit 5 5 r r x).Infinite) (hD : IsNowhereDense D) :
    ∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ, a ∉ D ∧
      (∀ i, applyWord 5 r (w i) a ∈ component 5 r D a) ∧
      P (fun i ↦ applyWord 5 r (w i) a) := by
  obtain ⟨_, _, _, _, hb, hu⟩ := h
  obtain ⟨_, _, hsub, hs, hm⟩ := hu D hD
  obtain ⟨a, ha, hax⟩ := hm x hx
  obtain ⟨haρ, _, hp⟩ := hb a (hsub ha)
  exact ⟨a, ⟨hax, haρ⟩, fun hd ↦ (hs a ha).1 (subset_closure hd), fun i ↦
    ⟨w i, fun u hu hd ↦ (hs a ha).2 i u hu (subset_closure hd), rfl⟩, hp⟩

/-- One ordered tuple supports all groupings and initial masks in the crop. -/
def Menu (m : ℕ) (ρ : ℝ) (p : Fin (2 * m) × Bool → ℂ) : Prop :=
  (∀ i, p i ∈ ball (0 : ℂ) ρ) ∧
    ∀ (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m),
      MovableTable (p ∘ linkLabel e v) (fun i ↦ walk e v i.val)

private theorem zero_infinite (hs : criticalRadius 5 < s) : (orbit 5 5 s s 0).Infinite :=
  Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 hs.le hs.le 0)

private theorem near_crop [Finite ι] {p : ι → ℂ} (hp : ∀ i, p i ∈ ball (0 : ℂ) ρ) :
    ∀ᶠ y in 𝓝 p, ∀ i, y i ∈ ball (0 : ℂ) ρ :=
  eventually_all.mpr fun i ↦
    (isOpen_ball.preimage (continuous_apply i)).mem_nhds (hp i)

/-- The same words serve all infinite orbits and all nowhere dense censors.
The grouping and starting mask can be chosen after the anchor. -/
theorem bank_words (hr : criticalRadius 5 < r) (hρ : 0 < ρ) (hm : 0 < m) :
    ∃ w, Protected r ρ w (Menu m ρ) := by
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have hu := (five_crop_iff hs hρ isNowhereDense_empty).mpr (zero_infinite hs)
  obtain ⟨p, hp, ht⟩ := unlimited_iff_banks.mp hu m hm
  refine protect hs hsr hρ (p := p) (fun i ↦ (hp i).1.1)
    ((near_crop fun i ↦ (hp i).1.2).and ?_)
  refine eventually_all.mpr fun e ↦ eventually_all.mpr fun v ↦ ?_
  obtain ⟨U, ho, hmem, hmenu, hcut⟩ := ht e v
  have hc : Continuous (fun y : Fin (2 * m) × Bool → ℂ ↦ y ∘ linkLabel e v) :=
    continuous_pi fun _ ↦ continuous_apply _
  filter_upwards [(ho.preimage hc).mem_nhds (x := p) hmem] with y hy
  exact ⟨U, ho, hy, hmenu, hcut⟩

/-- One surviving component carries any prescribed finite bank. -/
theorem bank_any (hr : criticalRadius 5 < r) (hρ : 0 < ρ) (hm : 0 < m)
    (hx : (orbit 5 5 r r x).Infinite) (hD : IsNowhereDense D) :
    ∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ, a ∉ D ∧ Bank (component 5 r D a ∩ ball 0 ρ) m := by
  obtain ⟨_, hw⟩ := bank_words hr hρ hm
  obtain ⟨a, ha, hd, hc, hp, ht⟩ := hw.anchor hx hD
  exact ⟨a, ha, hd, _, fun i ↦ ⟨hc i, hp i⟩, ht⟩

/-- A labelled placement at the minimum width with the specified affine clearance. -/
def Clear (k : ℕ) (ρ ε : ℝ) (p : Fin (2 * k) × Site → ℂ) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ ball (0 : ℂ) ρ) ∧ EncodesWith p k ε

private theorem near_witness {p : Fin m × Site → ℂ} {θ h ε' : ℝ} {w b : Word m}
    (hw : Witness p θ h w b ε') (he : ε < ε') :
    ∀ᶠ y in 𝓝 p, Witness y θ h w b ε := by
  refine eventually_all.mpr fun i ↦ ?_
  have hc : ContinuousAt (fun y : Fin m × Site → ℂ ↦ proj θ (y i)) p := by
    unfold proj
    fun_prop
  by_cases hi : i ∈ oriented w b
  · have hlt : h + ε < proj θ (p i) :=
      (add_lt_add_right he h).trans_le ((hw i).1 hi)
    filter_upwards [continuousAt_const.eventually_lt hc hlt] with y hy
    exact ⟨fun _ ↦ hy.le, fun hn ↦ (hn hi).elim⟩
  · have hlt : proj θ (p i) < h - ε :=
      ((hw i).2 hi).trans_lt (sub_lt_sub_left he h)
    filter_upwards [hc.eventually_lt continuousAt_const hlt] with y hy
    exact ⟨fun hm ↦ (hi hm).elim, fun _ ↦ hy.le⟩

private theorem near_clear {p : Fin (2 * k) × Site → ℂ} {ε' : ℝ}
    (hp : Clear k ρ ε' p) (he : ε < ε') :
    ∀ᶠ y in 𝓝 p, Clear k ρ ε y := by
  obtain ⟨hi, hb, V, hc, hs, hr⟩ := hp
  have hinj : ∀ᶠ y in 𝓝 p, Function.Injective y := by
    change ∀ᶠ y in 𝓝 p, ∀ i j, y i = y j → i = j
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases h : i = j
    · simp [h]
    simp only [h, imp_false]
    exact (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds
      (x := p) (mt (@hi i j) h)
  have hcut : ∀ᶠ y in 𝓝 p, ∀ i w, V i w ≠ 0 → ∃ θ h b, Witness y θ h w b ε := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun w ↦ ?_
    by_cases h : V i w ≠ 0
    · obtain ⟨θ, t, b, hw⟩ := hs i w h
      filter_upwards [near_witness hw he] with y hy
      exact fun _ ↦ ⟨θ, t, b, hy⟩
    exact Eventually.of_forall fun _ h' ↦ (h h').elim
  filter_upwards [hinj, near_crop hb, hcut] with y hy hyb hyc
  exact ⟨hy, hyb, V, hc, hyc, hr⟩

/-- Use any clearance below the angular bound on the guaranteed central disk.
For larger crops the central disk need not exhaust the available region. -/
theorem clearance_words (hr : criticalRadius 5 < r) (hρ : 0 < ρ) (hk : 2 ≤ k) (he : 0 < ε)
    (hlt : ε < min ρ (r - criticalRadius 5) * sin (π / (4 * k))) :
    ∃ w, Protected r ρ w (Clear k ρ ε) := by
  have hsin := pos_of_mul_pos_right (he.trans hlt) (lt_min hρ (sub_pos.mpr hr)).le
  obtain ⟨d, hd, hdm⟩ := exists_between ((div_lt_iff₀ hsin).mpr hlt)
  have hd0 := (div_pos he hsin).trans hd
  obtain ⟨hdρ, hdr⟩ := lt_min_iff.mp hdm
  obtain ⟨s, hs, hsr⟩ := exists_between (lt_sub_iff_add_lt.mp hdr)
  have hs' : criticalRadius 5 < s := by linarith
  have hm := (closedBall_subset_strictSublevelClosure hs'
    (zero_mem_closedSublevel le_rfl)).trans
      (strictSublevelClosure_subset_closure_orbit (zero_infinite hs'))
  have hc : closedBall (0 : ℂ) d ⊆ closure (orbit 5 5 s s 0 ∩ ball 0 ρ) :=
    fun _ hz ↦ isOpen_ball.closure_inter
      ⟨hm (closedBall_subset_closedBall (lt_sub_iff_add_lt.mpr hs).le hz),
        closedBall_subset_ball hdρ hz⟩
  obtain ⟨ε', he', hlt'⟩ := exists_between ((div_lt_iff₀ hsin).mp hd)
  obtain ⟨p, hi, hp, hw⟩ := of_dense hc hd0 (he.trans he') hk hlt'
  exact protect hs' hsr hρ (p := p) (fun i ↦ (hp i).1)
    (near_clear ⟨hi, fun i ↦ (hp i).2, hw⟩ he')

/-- A protected code at width `2 * k`, with one anchor for all its sites. -/
theorem clearance (hr : criticalRadius 5 < r) (hρ : 0 < ρ) (hk : 2 ≤ k) (he : 0 < ε)
    (hlt : ε < min ρ (r - criticalRadius 5) * sin (π / (4 * k)))
    (hx : (orbit 5 5 r r x).Infinite) (hD : IsNowhereDense D) :
    ∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ, a ∉ D ∧
      FitsWith (component 5 r D a ∩ ball 0 ρ) (2 * k) k ε := by
  obtain ⟨_, hw⟩ := clearance_words hr hρ hk he hlt
  obtain ⟨a, ha, hd, hc, hi, hp, he'⟩ := hw.anchor hx hD
  exact ⟨a, ha, hd, _, hi, fun i ↦ ⟨hc i, hp i⟩, he'⟩

/-- In a crop inside the guaranteed central disk, even arbitrary width and a
free choice of anchor cannot improve on the clearance at width `2 * k`. -/
theorem clearance_iff (hr : criticalRadius 5 < r) (hρ : 0 < ρ) (hb : ρ ≤ r - criticalRadius 5)
    (hk : 2 ≤ k) (he : 0 < ε) (hx : (orbit 5 5 r r x).Infinite) (hD : IsNowhereDense D) :
    (∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ, a ∉ D ∧
      ∃ m, FitsWith (component 5 r D a ∩ ball 0 ρ) m k ε) ↔ ε < ρ * sin (π / (4 * k)) := by
  constructor
  · rintro ⟨_, _, _, _, hf⟩
    exact hf.lt (inter_subset_right.trans ball_subset_closedBall) hρ he hk
  · intro hlt
    obtain ⟨a, ha, hd, hf⟩ := clearance hr hρ hk he (by rwa [min_eq_left hb]) hx hD
    exact ⟨a, ha, hd, _, hf⟩

end TDCSG.ThinWall

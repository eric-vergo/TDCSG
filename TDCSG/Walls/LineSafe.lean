/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.LineSafeChord
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TDCSG.Physics.Cloud
import TDCSG.Family.FiveFrameReturn
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # A single surviving component for every crop -/

@[expose] public noncomputable section

open Metric Set Real Filter Topology MeasureTheory
open TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family TDCSG.Walls.OrbitMeter
open TDCSG.Tensor TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open Capacity Capacity.Clearance TDCSG.Suspension

namespace TDCSG.ThinWall

local notation "R" => criticalRadius 5

variable {r δ ρ : ℝ} {a x : ℂ} {D : Set ℂ}

/-- Heights normal to the five rotations of the critical chord. -/
def height (j : Fin 5) (z : ℂ) : ℝ := (Five.zeta ^ j.val * z / fiveChord.dir).im

/-- None of the five height sets contains an interval of positive length. -/
def ThinHeights (D : Set ℂ) : Prop := ∀ j, interior (height j '' D) = ∅

theorem thinHeights_of_null (hd : μH[1] D = 0) : ThinHeights D := by
  intro j
  let c := Five.zeta ^ j.val / fiveChord.dir
  have hh : height j = Complex.imCLM ∘ fun z : ℂ ↦ c • z := by
    ext z
    simp only [height, Function.comp_apply, smul_eq_mul, Complex.imCLM_apply, c, div_mul_eq_mul_div]
  have hl := Complex.imCLM.lipschitzWith.comp (lipschitzWith_smul (β := ℂ) c)
  have hm := hl.hausdorffMeasure_image_le zero_le_one D
  rw [← hh, hausdorffMeasure_real, hd, mul_zero] at hm
  exact not_nonempty_iff_eq_empty.mp fun hn ↦
    (isOpen_interior.measure_pos volume hn).not_ge ((measure_mono interior_subset).trans hm)

theorem thinHeights_of_countable (hd : D.Countable) : ThinHeights D := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact thinHeights_of_null (hd.measure_zero _)

private lemma height_word (w : List Letter) (n : ℕ) :
    ∃ j, ∀ a b : ℂ, height j (globalWord 5 w (a + b * fiveChord.dir)) =
      height j (globalWord 5 w a) + (Five.zeta ^ n * b).im := by
  obtain ⟨k, _, _, hw⟩ := Five.globalWord_form w
  let j : Fin 5 := ⟨(n + 5 - k % 5) % 5, Nat.mod_lt _ (by decide)⟩
  have hj : Five.zeta ^ j.val * Five.zeta ^ k = Five.zeta ^ n := by
    dsimp [j]
    rw [Five.zeta_pow_mod, ← Five.zeta_pow_mod k, ← pow_add,
      Nat.sub_add_cancel (by omega), pow_add, Five.zeta_pow_five, mul_one]
  refine ⟨j, fun a b ↦ ?_⟩
  unfold height
  rw [← Complex.add_im, hw, hw]
  congr 1
  rw [← hj]
  have h := fiveChord.dir_ne
  field_simp
  ring

private lemma thin_range {X : Type} [TopologicalSpace X] {U : Set X} {f : X → ℝ}
    (hd : ThinHeights D) {j : Fin 5} (hf : IsOpenMap f) (hu : IsOpen U)
    (hs : ∀ t ∈ U, f t ∈ height j '' D) (hn : U.Nonempty) : False := by
  have hi : f '' U ⊆ interior (height j '' D) :=
    interior_maximal (image_subset_iff.mpr hs) (hf _ hu)
  exact (Nonempty.mono hi (hn.image _)).ne_empty (hd j)

private lemma bad_thin (hc : IsClosed D) (hd : ThinHeights D) (w : List Letter) :
    IsNowhereDense (badShift D w) := by
  have hcl := badShift_closed hc w
  rw [hcl.isNowhereDense_iff, ← not_nonempty_iff_eq_empty]
  rintro ⟨a, ha⟩
  obtain ⟨j, hj⟩ := height_word w 0
  let f (s : ℝ) := a + (s * Complex.I) * fiveChord.dir
  have hf : Continuous f := by unfold f; fun_prop
  have ho := (isOpen_interior (s := badShift D w)).preimage hf
  refine thin_range hd (j := j) (isOpenMap_add_left (height j (globalWord 5 w a))) ho ?_
    ⟨0, by simpa [f] using ha⟩
  intro s hs
  obtain ⟨t, _, ht⟩ := interior_subset (show f s ∈ interior (badShift D w) from hs)
  refine ⟨_, ht, ?_⟩
  rw [show f s + fiveChord.point t = a + (s * Complex.I + t) * fiveChord.dir by
    simp [f, Chord.point, Complex.real_smul, add_mul, add_assoc], hj]
  simp

private lemma avoid_dense (hc : IsClosed D) (hd : ThinHeights D) (a : ℂ) :
    Dense {t : ℝ | ∀ w, globalWord 5 w (a + fiveChord.point t) ∉ D} := by
  let : Finite Letter := Set.finite_univ_iff.mp (by
    refine (Set.finite_singleton Letter.bInv |>.insert Letter.b |>.insert Letter.aInv
      |>.insert Letter.a).subset ?_
    rintro (_ | _ | _ | _) _ <;> simp)
  let f (w : List Letter) (t : ℝ) := globalWord 5 w (a + fiveChord.point t)
  have he : {t : ℝ | ∀ w, globalWord 5 w (a + fiveChord.point t) ∉ D} =
      ⋂ w, (f w ⁻¹' D)ᶜ := by ext; simp [f]
  rw [he]
  refine dense_iInter_of_isOpen (fun w ↦ ?_) (fun w ↦ ?_)
  · refine (hc.preimage ?_).isOpen_compl
    exact (continuous_five_word w).comp (show Continuous (fun t ↦ a + fiveChord.point t) by
      unfold Chord.point
      fun_prop)
  · rw [dense_iff_closure_eq, closure_compl, compl_univ_iff, ← not_nonempty_iff_eq_empty]
    obtain ⟨j, hj⟩ := height_word w 1
    refine thin_range hd (j := j) ((isOpenMap_add_left (height j (globalWord 5 w a))).comp
      (Homeomorph.mulRight₀ Five.zeta.im five_zeta_im_ne_zero).isOpenMap) isOpen_interior ?_
    intro t ht
    refine ⟨f w t, show t ∈ f w ⁻¹' D from interior_subset ht, ?_⟩
    change height j (globalWord 5 w (a + fiveChord.point t)) = _ + t * Five.zeta.im
    rw [Chord.point, Complex.real_smul, hj]
    simp [mul_comm]


/-- Offsets avoiding every prefix segment. This set does not depend on the radius. -/
def safeShifts (D : Set ℂ) : Set ℂ :=
  (⋃ u ∈ chordPrefixes, badShift D u)ᶜ

theorem safeShifts_open (hc : IsClosed D) : IsOpen (safeShifts D) :=
  (isClosed_biUnion_finset fun u _ ↦ badShift_closed hc u).isOpen_compl

theorem safeShifts_dense (hc : IsClosed D) (hd : ThinHeights D) : Dense (safeShifts D) := by
  have hn : IsNowhereDense (⋃ u ∈ chordPrefixes, badShift D u) :=
    IsNowhereDense.biUnion fun u _ ↦ bad_thin hc hd u
  rw [dense_iff_closure_eq, safeShifts, closure_compl, compl_univ_iff]
  exact eq_empty_of_subset_empty ((interior_mono subset_closure).trans (subset_of_eq hn))

/-- Every surviving chord in the central disk recovers the common accumulation set. -/
theorem safeShifts_dense_component (hc : IsClosed D) (hd : ThinHeights D)
    (ha : a ∈ safeShifts D) (hb : a ∈ ball 0 (r - R)) :
    a ∉ D ∧ strictSublevelClosure r ⊆ closure (component 5 r D a) := by
  have hs : ∀ u ∈ chordPrefixes, a ∉ badShift D u :=
    fun u hu h ↦ ha (mem_iUnion₂.mpr ⟨u, hu, h⟩)
  have hf : Continuous (fun t ↦ a + fiveChord.point t) := by unfold Chord.point; fun_prop
  have ho : IsOpen (Ioo (-1 : ℝ) 1 ∩ (fun t ↦ a + fiveChord.point t) ⁻¹' ball 0 (r - R)) :=
    isOpen_Ioo.inter (isOpen_ball.preimage hf)
  obtain ⟨t, ht, htm, htb⟩ := (avoid_dense hc hd a).exists_mem_open
    ho ⟨0, by norm_num, by simpa [Chord.point] using hb⟩
  exact ⟨off_censor hs, spread (chord_subset hb hs htm) hc ht htb⟩

/-- A prescribed infinite orbit supplies one anchor as near zero as desired. -/
theorem dense_anchor (hr : R < r) (hδ : 0 < δ) (hx : (orbit 5 5 r r x).Infinite)
    (hc : IsClosed D) (hd : ThinHeights D) :
    ∃ a ∈ orbit 5 5 r r x ∩ ball 0 δ, a ∉ D ∧
      strictSublevelClosure r ⊆ closure (component 5 r D a) := by
  let B := ball (0 : ℂ) δ ∩ ball 0 (r - R)
  have ho : IsOpen B := isOpen_ball.inter isOpen_ball
  have hn : B.Nonempty := ⟨0, mem_ball_self hδ, mem_ball_self (sub_pos.mpr hr)⟩
  obtain ⟨b, hb, hB⟩ := (safeShifts_dense hc hd).exists_mem_open ho hn
  have hm := (closedBall_subset_strictSublevelClosure hr
    (zero_mem_closedSublevel le_rfl)).trans (strictSublevelClosure_subset_closure_orbit hx)
  obtain ⟨a, ⟨ha, haδ, har⟩, hax⟩ := mem_closure_iff_nhds.mp
    (hm (ball_subset_closedBall hB.2)) _ (((safeShifts_open hc).inter ho).mem_nhds ⟨hb, hB⟩)
  exact ⟨a, ⟨hax, haδ⟩, safeShifts_dense_component hc hd ha har⟩

/-- In every positive central crop the component supports every finite bank.
Inside the central disk its closure fills exactly the corresponding closed disk. -/
theorem dense_crop (hr : R < r) (hρ : 0 < ρ)
    (ha : strictSublevelClosure r ⊆ closure (component 5 r D a)) :
    Unlimited (component 5 r D a ∩ ball 0 ρ) ∧
      (ρ ≤ r - R → closure (component 5 r D a ∩ ball 0 ρ) = closedBall 0 ρ) := by
  have hm := (closedBall_subset_strictSublevelClosure hr
    (zero_mem_closedSublevel le_rfl)).trans ha
  have hs : ball (0 : ℂ) ρ ∩ ball 0 (r - R) ⊆ closure (component 5 r D a ∩ ball 0 ρ) :=
    fun _ hz ↦ isOpen_ball.closure_inter ⟨hm (ball_subset_closedBall hz.2), hz.1⟩
  constructor
  · suffices Unlimited ((component 5 r D a ∩ ball 0 ρ) \ ∅) by simpa using this
    exact unlimited_of_interior ⟨0,
      interior_maximal hs (isOpen_ball.inter isOpen_ball)
        ⟨mem_ball_self hρ, mem_ball_self (sub_pos.mpr hr)⟩, by simp⟩
  · intro hρr
    refine Subset.antisymm (closure_minimal
      (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall) ?_
    rw [← closure_ball _ hρ.ne']
    exact closure_minimal (fun z hz ↦ hs ⟨hz, ball_subset_ball hρr hz⟩) isClosed_closure

/-- All crop sizes, bank sizes, logical dimensions and positive clearances are
chosen after the anchor. The last equivalence gives the sharp upper bound at every width. -/
def AllCrops (r : ℝ) (D : Set ℂ) (a : ℂ) : Prop :=
  ∀ ρ > 0, Unlimited (component 5 r D a ∩ ball 0 ρ) ∧
    (ρ ≤ r - R → ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      (FitsWith (component 5 r D a ∩ ball 0 ρ) (2 * k) k ε ↔
        ε < ρ * sin (π / (4 * k))) ∧
      ((∃ m, FitsWith (component 5 r D a ∩ ball 0 ρ) m k ε) ↔
        ε < ρ * sin (π / (4 * k))))

/-- The anchor works simultaneously for the entire common accumulation set and
all the stated capacity tests. -/
theorem all_crops (hr : R < r) (hδ : 0 < δ) (hx : (orbit 5 5 r r x).Infinite)
    (hc : IsClosed D) (hd : ThinHeights D) :
    ∃ a ∈ orbit 5 5 r r x ∩ ball 0 δ, a ∉ D ∧
      strictSublevelClosure r ⊆ closure (component 5 r D a) ∧ AllCrops r D a := by
  obtain ⟨a, ha, had, hm⟩ := dense_anchor hr hδ hx hc hd
  refine ⟨a, ha, had, hm, fun ρ hρ ↦ ?_⟩
  obtain ⟨hu, he⟩ := dense_crop hr hρ hm
  refine ⟨hu, fun hb k hk ε hε ↦ ?_⟩
  have h := exists_fitsWith_iff (he hb).ge (inter_subset_right.trans ball_subset_closedBall)
    hρ hε hk
  exact ⟨⟨fun hf ↦ h.mp ⟨_, hf⟩, of_dense (he hb).ge hρ hε hk⟩, h⟩

theorem all_crops_of_null (hr : R < r) (hδ : 0 < δ) (hx : (orbit 5 5 r r x).Infinite)
    (hc : IsClosed D) (hd : μH[1] D = 0) :
    ∃ a ∈ orbit 5 5 r r x ∩ ball 0 δ, a ∉ D ∧
      strictSublevelClosure r ⊆ closure (component 5 r D a) ∧ AllCrops r D a :=
  all_crops hr hδ hx hc (thinHeights_of_null hd)

theorem all_crops_of_countable (hr : R < r) (hδ : 0 < δ) (hx : (orbit 5 5 r r x).Infinite)
    (hc : IsClosed D) (hd : D.Countable) :
    ∃ a ∈ orbit 5 5 r r x ∩ ball 0 δ, a ∉ D ∧
      strictSublevelClosure r ⊆ closure (component 5 r D a) ∧ AllCrops r D a :=
  all_crops hr hδ hx hc (thinHeights_of_countable hd)

end TDCSG.ThinWall

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SpinDoubletTen
public import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Covering.DensityTheorem
import all TDCSG.Walls.MeasureTransport
import all TDCSG.Walls.PhaseSeparationTen
import all TDCSG.Walls.SpinDoublet

/-!
# Area and resolution of the tenfold spin gauge

Every planar set of positive completed measure in the active core contains a
full tenfold rotation cycle with all its slopes realized by lifts. Consequently
a site gauge cannot be measurable even on a positive-area restriction.
In a countable measurable pixel partition, almost every active seed realizes
all ten slopes inside its own pixel.
-/

@[expose] public noncomputable section

open Filter Metric MeasureTheory Set TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ENNReal NNReal Topology

namespace TDCSG.SpinDoublet

open GoldenBridge

local notation "L" => AddSubgroup.closure (range fun j : ℕ ↦ 2 * η ^ j)

private theorem exists_dense_ball {A : Set ℂ} (hA : 0 < volume A) :
    ∃ c : ℂ, c - 1 ∈ L ∧ ∃ δ > 0,
      ((9 / 10 : ℝ≥0) : ℝ≥0∞) * volume (closedBall c δ) < volume (A ∩ closedBall c δ) := by
  obtain ⟨x, -, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hA.ne'
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℂ) A 1)
  let δ (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ)⁻¹
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hlim : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1),
      Eventually.of_forall hδ⟩
  choose c hc hxc using fun j ↦
    Metric.mem_closure_iff.mp (dense_coset 1 x) (δ j) (hδ j)
  have hmem : ∀ᶠ j in atTop, x ∈ closedBall (c j) (1 * δ j) :=
    Eventually.of_forall fun j ↦ by simpa only [one_mul] using mem_closedBall.mpr (hxc j).le
  have hratio := hx c δ hlim hmem
  have hth : ((9 / 10 : ℝ≥0) : ℝ≥0∞) < 1 :=
    ENNReal.coe_lt_coe.mpr (by norm_num)
  obtain ⟨j, hj⟩ := (hratio.eventually (lt_mem_nhds hth)).exists
  refine ⟨c j, hc j, δ j, hδ j, ?_⟩
  exact (ENNReal.lt_div_iff_mul_lt
    (.inl (measure_closedBall_pos volume _ (hδ j)).ne')
    (.inl measure_closedBall_lt_top.ne)).mp hj

private def turnAbout (c x : ℂ) (i : ℕ) : ℂ := c + η ^ i * (x - c)

private theorem turnAbout_measurePreserving (c : ℂ) (i : ℕ) :
    MeasurePreserving (fun x ↦ turnAbout c x i) volume volume := by
  let e := (rotationIsometry 10 c).symm
  have he : ∀ x, e x = c + η * (x - c) := fun _ ↦ rfl
  have ht (j : ℕ) (x : ℂ) : (e : ℂ → ℂ)^[j] x = turnAbout c x j := by
    induction j with
    | zero => simp [turnAbout]
    | succ j ih =>
      rw [Function.iterate_succ_apply', he, ih]
      simp [turnAbout, pow_succ', mul_assoc]
  rw [show (fun x ↦ turnAbout c x i) = (e : ℂ → ℂ)^[i] from (funext (ht i)).symm]
  exact (measurePreserving_isometry e).iterate i

private theorem turnAbout_mem_closedBall {c x : ℂ} {δ : ℝ} (hx : x ∈ closedBall c δ) (i : ℕ) :
    turnAbout c x i ∈ closedBall c δ := by
  simpa [turnAbout, mem_closedBall, dist_eq_norm, norm_mul, norm_pow, norm_η] using hx

private theorem exists_turnAbout_mem {A : Set ℂ} (hA : MeasurableSet A) (hpos : 0 < volume A) :
    ∃ c : ℂ, c - 1 ∈ L ∧ ∃ p ≠ c, ∀ i : Fin 10, turnAbout c p i ∈ A := by
  classical
  obtain ⟨c, hc, δ, hδ, hd⟩ := exists_dense_ball hpos
  let B := closedBall c δ
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hb : volume (B \ A) < ((1 / 10 : ℝ≥0) : ℝ≥0∞) * volume B := by
    have hlt : volume B < volume (A ∩ B) + ((1 / 10 : ℝ≥0) : ℝ≥0∞) * volume B := by
      calc
        volume B = (((9 / 10 : ℝ≥0) : ℝ≥0∞) + ((1 / 10 : ℝ≥0) : ℝ≥0∞)) * volume B := by
          rw [← ENNReal.coe_add, show (9 / 10 : ℝ≥0) + 1 / 10 = 1 by norm_num]
          simp
        _ = ((9 / 10 : ℝ≥0) : ℝ≥0∞) * volume B + ((1 / 10 : ℝ≥0) : ℝ≥0∞) * volume B := by
          rw [add_mul]
        _ < _ := ENNReal.add_lt_add_right
          (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne) hd
    have hs := measure_sdiff_lt_of_lt_add (hA.inter hB).nullMeasurableSet inter_subset_right
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne hlt
    simpa [sdiff_inter_self_eq_sdiff] using hs
  let bad (i : Fin 10) := (fun x ↦ turnAbout c x (i : ℕ)) ⁻¹' (B \ A)
  have hbad (i : Fin 10) : volume (bad i) = volume (B \ A) :=
    (turnAbout_measurePreserving c i).measure_preimage (hB.diff hA).nullMeasurableSet
  refine ⟨c, hc, ?_⟩
  by_contra! hn
  have hcover : B ⊆ {c} ∪ ⋃ i, bad i := by
    intro x hx
    by_cases h : x = c
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := hn x h
      exact Or.inr (mem_iUnion.mpr ⟨i, turnAbout_mem_closedBall hx i, hi⟩)
  have hle : volume B ≤ 10 * volume (B \ A) := calc
    volume B ≤ volume ({c} ∪ ⋃ i, bad i) := measure_mono hcover
    _ ≤ volume {c} + ∑' i, volume (bad i) := (measure_union_le ..).trans
      (add_le_add_right (measure_iUnion_le bad) _)
    _ = _ := by simp [hbad, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  have hlt := ENNReal.mul_lt_mul_right (by norm_num : (10 : ℝ≥0∞) ≠ 0) (by norm_num) hb
  rw [← mul_assoc, show (10 : ℝ≥0∞) * ((1 / 10 : ℝ≥0) : ℝ≥0∞) = 1 by
    exact_mod_cast (show (10 : ℝ≥0) * (1 / 10) = 1 by norm_num), one_mul] at hlt
  exact hlt.not_ge hle

variable {r : ℝ} {A X : Set ℂ} {u : ℂ → ℂ}

private theorem exists_lift_turnAbout {p c : ℂ} {i : ℕ}
    (hr : overlapSuperRadius 10 10 ≤ r) (hp : p ∈ activeCore 10 10 r)
    (hq : turnAbout c p i ∈ activeCore 10 10 r) (hc : c - 1 ∈ L) :
    ∃ G : spinLiftGroup 10 r, G.val.1 p = turnAbout c p i ∧ spinLiftPhase G.val p ^ 2 = η ^ i := by
  have hrpos : 0 < r := zero_lt_one.trans (one_lt_of_ten hr)
  let a := η ^ i
  have he : a * p + (c - a * c) = turnAbout c p i := by dsimp [a, turnAbout]; ring
  have hf : ReachableFrame 10 r p (a, c - a * c) := by
    refine (reachableFrame_ten_iff hr hp).mpr ⟨he.symm ▸ hq, ⟨i, rfl⟩, ?_⟩
    convert sub_mem hc (GoldenIsotropy.rotate_mem i hc) using 1
    dsimp [a]
    ring
  obtain ⟨G, hG, hGe, hGs⟩ := hf.exists_spinLift (by decide) hrpos
  exact ⟨⟨G, hG⟩, hGe.trans he, hGs⟩

/-- Every positive-area patch of the active core contains a complete decagon
whose ten slopes from its first vertex are realized by actual spin lifts. -/
theorem exists_full_cycle (hr : overlapSuperRadius 10 10 ≤ r)
    (hcore : A ⊆ activeCore 10 10 r) (hA : NullMeasurableSet A volume) (hpos : 0 < volume A) :
    ∃ p ∈ A, ∃ c : ℂ, p ≠ c ∧ ∀ i : Fin 10, ∃ G ∈ spinLiftGroup 10 r,
      G.1 p = c + η ^ (i : ℕ) * (p - c) ∧ G.1 p ∈ A ∧ spinLiftPhase G p ^ 2 = η ^ (i : ℕ) := by
  obtain ⟨B, hBA, hB, hBeq⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨c, hc, p, hpc, hp⟩ := exists_turnAbout_mem hB (by rwa [measure_congr hBeq])
  have hpA : p ∈ A := hBA (by simpa [turnAbout] using hp 0)
  refine ⟨p, hpA, c, hpc, fun i ↦ ?_⟩
  obtain ⟨G, he, hs⟩ := exists_lift_turnAbout hr (hcore hpA) (hcore (hBA (hp i))) hc
  exact ⟨G.val, G.property, he, he ▸ hBA (hp i), hs⟩

/-- Almost every active seed can realize each of the ten slopes without
changing its pixel label, even for measurable pixels with empty interior. -/
theorem ae_exists_same_pixel_slopes (hr : overlapSuperRadius 10 10 ≤ r)
    {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (pixel : ℂ → ι) (hpixel : Measurable pixel) :
    ∀ᵐ p ∂volume.restrict (activeCore 10 10 r), ∀ i : Fin 10, ∃ G : spinLiftGroup 10 r,
      pixel (G.val.1 p) = pixel p ∧ spinLiftPhase G.val p ^ 2 = η ^ (i : ℕ) := by
  let C := {c : ℂ | c - 1 ∈ L}
  have hC : C.Countable := (countable_range (fun a : Five.Label ↦ 1 + 2 * Five.Label.proj a)).mono
    (fun c hc ↦ by
      obtain ⟨a, ha⟩ := GoldenIsotropy.mem_iff_twice_proj.mp hc
      exact ⟨a, by linear_combination -ha⟩)
  let _ : Countable C := hC
  let K := activeCore 10 10 r
  have hK : MeasurableSet K := (isCompact_activeCore ..).isClosed.measurableSet
  let F (k : ι) := K ∩ pixel ⁻¹' {k}
  have hF (k : ι) : MeasurableSet (F k) := hK.inter (hpixel (measurableSet_singleton k))
  let E (i : Fin 10) (k : ι) := ⋃ c : C, (fun p ↦ turnAbout c p i) ⁻¹' F k
  have hE (i : Fin 10) (k : ι) : MeasurableSet (E i k) := MeasurableSet.iUnion fun c ↦
    (turnAbout_measurePreserving c i).measurable (hF k)
  have hzero (i : Fin 10) (k : ι) : volume (F k \ E i k) = 0 := by
    by_contra! hne
    obtain ⟨c, hc, p, -, hp⟩ :=
      exists_turnAbout_mem ((hF k).diff (hE i k)) (pos_iff_ne_zero.mpr hne)
    have hpb : p ∈ F k \ E i k := by simpa [turnAbout] using hp 0
    exact hpb.2 (mem_iUnion.mpr ⟨⟨c, hc⟩, (hp i).1⟩)
  have hae : ∀ᵐ p ∂volume, ∀ i k, p ∉ F k \ E i k :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ compl_mem_ae_iff.mpr (hzero i k)
  apply (ae_restrict_iff' hK).mpr
  filter_upwards [hae] with p hp hpK i
  have he : p ∈ E i (pixel p) := by
    by_contra hn
    exact hp i (pixel p) ⟨⟨hpK, rfl⟩, hn⟩
  obtain ⟨c, hc⟩ := mem_iUnion.mp he
  obtain ⟨G, hGe, hGs⟩ := exists_lift_turnAbout hr hpK hc.1 c.property
  exact ⟨G, hGe ▸ hc.2, hGs⟩

private def halfPlane : Set ℂ := {z | 0 < z.re ∨ z.re = 0 ∧ 0 < z.im}

private theorem measurableSet_halfPlane : MeasurableSet halfPlane :=
  (measurableSet_Ioi.preimage Complex.continuous_re.measurable).union
    ((measurableSet_singleton 0 |>.preimage Complex.continuous_re.measurable).inter
      (measurableSet_Ioi.preimage Complex.continuous_im.measurable))

private theorem neg_mem_halfPlane {z : ℂ} (hz : z ≠ 0) :
    -z ∈ halfPlane ↔ z ∉ halfPlane := by
  simp only [halfPlane, mem_ofPred_eq, Complex.neg_re, Complex.neg_im]
  rcases lt_trichotomy z.re 0 with h | h | h
  · simp [h.not_gt, h.ne, neg_pos.mpr h]
  · have hi : z.im ≠ 0 := fun hi ↦ hz (Complex.ext h hi)
    simp only [h, neg_zero, lt_self_iff_false, false_or, true_and]
    rw [neg_pos, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left hi)
  · simp [h, h.ne', h.not_gt]

/-- A gauge on any domain fails to be area-measurable upon restriction to
every positive-area, completed-measurable patch of its active sites. -/
theorem not_aemeasurable_restrict (hr : overlapSuperRadius 10 10 ≤ r)
    (hu : Gauge 10 r X u) (hAX : A ⊆ X) (hcore : A ⊆ activeCore 10 10 r)
    (hA : NullMeasurableSet A volume) (hpos : 0 < volume A) :
    ¬AEMeasurable u (volume.restrict A) := by
  intro hm
  let B (b : Bool) := A ∩ u ⁻¹' (if b then halfPlane else halfPlaneᶜ)
  have hB (b : Bool) : NullMeasurableSet (B b) volume := by
    change NullMeasurableSet (A ∩ u ⁻¹' _) volume
    rw [inter_comm, ← nullMeasurableSet_restrict hA]
    apply hm.nullMeasurable
    split
    · exact measurableSet_halfPlane
    · exact measurableSet_halfPlane.compl
  have hAB : A = B false ∪ B true := by
    ext x
    by_cases h : u x ∈ halfPlane <;> simp [B, h]
  obtain ⟨b, hb⟩ : ∃ b, 0 < volume (B b) := by
    by_contra! hn
    rw [hAB] at hpos
    exact hpos.not_ge ((measure_union_le ..).trans (by simpa using add_le_add (hn false) (hn true)))
  obtain ⟨p, hp, _c, -, hcycle⟩ := exists_full_cycle hr
    (inter_subset_left.trans hcore) (hB b) hb
  obtain ⟨G, hG, -, hq, hs⟩ := hcycle 5
  change spinLiftPhase G p ^ 2 = η ^ 5 at hs
  have he : u (G.1 p) = -u p := by
    rw [(hu p (hAX hp.1)).2 G hG, hs, η_pow_five, neg_one_mul]
  have hne : u p ≠ 0 := by
    intro hz
    have hh := (hu p (hAX hp.1)).1
    simp [hz] at hh
  have hp' := hp.2
  have hq' := hq.2
  cases b <;>
    simp only [mem_preimage, Bool.false_eq_true, ite_false, ite_true, mem_compl_iff,
      he, neg_mem_halfPlane hne] at hp' hq' <;>
    exact hq' hp'

/-- On the regular core, the site phases can be chosen among the ten roots.
Each orbit is normalized by setting its base phase to one. -/
theorem exists_root_gauge (hr : overlapSuperRadius 10 10 ≤ r) :
    ∃ u, Gauge 10 r (regular r) u ∧ ∀ p ∈ regular r, ∃ j : Fin 10, u p = η ^ (j : ℕ) := by
  obtain ⟨u, hu⟩ := exists_regular_gauge hr
  have hrpos : 0 < r := zero_lt_one.trans (one_lt_of_ten hr)
  have hb {p : ℂ} (hp : p ∈ regular r) : base 10 r p ∈ regular r :=
    invariant_regular r p hp (base_mem p)
  let v (p : ℂ) := u p / u (base 10 r p)
  refine ⟨v, ?_, ?_⟩
  · intro p hp
    refine ⟨by simp [v, (hu p hp).1, (hu _ (hb hp)).1], fun G hG ↦ ?_⟩
    simp only [v, base_eq (mem_orbit (by decide) hrpos hG p), (hu p hp).2 G hG, mul_div_assoc]
  · intro p hp
    obtain ⟨G, hG, he⟩ := from_base (by decide : 10 ≠ 0) hrpos p
    obtain ⟨-, ⟨j, hj⟩, -⟩ := (reachableFrame_ten_iff hr (hb hp).1).mp
      (reachableFrame_spinLift (by decide) hrpos hG (p := base 10 r p))
    have huG := (hu _ (hb hp)).2 G hG
    rw [he] at huG
    have hne : u (base 10 r p) ≠ 0 := by
      intro hz
      have hnorm := (hu _ (hb hp)).1
      simp [hz] at hnorm
    refine ⟨⟨j % 10, Nat.mod_lt _ (by decide)⟩, ?_⟩
    dsimp [v]
    rw [huG, mul_div_cancel_right₀ _ hne, hj, η_pow_mod]

/-- For a gauge taking values among the ten roots, each color has full outer
measure in every completed-measurable patch of its active domain. -/
theorem volume_color (hr : overlapSuperRadius 10 10 ≤ r)
    (hu : Gauge 10 r X u) (hAX : A ⊆ X) (hcore : A ⊆ activeCore 10 10 r)
    (hA : NullMeasurableSet A volume) (hn : ∀ p ∈ A, ∃ j : Fin 10, u p = η ^ (j : ℕ))
    (i : Fin 10) : volume {p ∈ A | u p = η ^ (i : ℕ)} = volume A := by
  let S := {p ∈ A | u p = η ^ (i : ℕ)}
  refine le_antisymm (measure_mono fun _ hp ↦ hp.1) (not_lt.mp fun hlt ↦ ?_)
  let T := toMeasurable volume S
  have hT : MeasurableSet T := measurableSet_toMeasurable ..
  have hD : 0 < volume (A \ T) :=
    (tsub_pos_iff_lt.mpr (by rwa [measure_toMeasurable] : volume T < volume A)).trans_le
      le_measure_sdiff
  obtain ⟨p, hp, _c, -, hcycle⟩ :=
    exists_full_cycle hr (sdiff_subset.trans hcore) (hA.diff hT.nullMeasurableSet) hD
  obtain ⟨j, hj⟩ := hn p hp.1
  let k : ℕ := (i : ℕ) + 10 - (j : ℕ)
  obtain ⟨G, hG, -, hq, hs⟩ := hcycle ⟨k % 10, Nat.mod_lt _ (by decide)⟩
  have hkj : k + (j : ℕ) = (i : ℕ) + 10 := by dsimp [k]; omega
  have he : u (G.1 p) = η ^ (i : ℕ) := by
    rw [(hu p (hAX hp.1)).2 G hG, hs, η_pow_mod, hj, ← pow_add, hkj, pow_add, η_pow_ten, mul_one]
  exact hq.2 (subset_toMeasurable volume S ⟨hq.1, he⟩)

end TDCSG.SpinDoublet

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RayRejoin
public import TDCSG.CriticalRadius.UniformSync
import TDCSG.CriticalRadius.CyclotomicSize
import TDCSG.CriticalRadius.OrbitSphere
import TDCSG.CriticalRadius.SplitTriangle
import TDCSG.ForMathlib.LagDisplacements

/-!
# Synchronization on open patches of a preferred ray limit

A finite collection of circle tests for short blocks misses some state of the ray. Near
that state the tests have fixed outcomes. Short aligned blocks can then compete in both
directions, so preferred comparison identifies their corresponding states.
-/

public section

open Complex Filter Metric Set
open scoped Pointwise Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ} {S : Set ℂ} {order : LinearOrder ℂ}
  {a c b d : ℕ → ℂ}

/-- A sphere of the ray's radius contains only finitely many pulled-back centres of the
ray. -/
theorem IsSwitchRay.finite_centres_on_sphere (h : IsSwitchRay n r p b d) (hn : n ≠ 0)
    (q : ℂ) : (range b ∩ sphere q r).Finite := by
  refine Set.Finite.of_injOn (f := fun z ↦ z - b 0) ?_
    (fun _ _ _ _ he ↦ sub_left_inj.mp he) (finite_cyclotomicIntegers_inter_sphere n (q - b 0) r)
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  obtain ⟨w, hw, hwint, -⟩ := cyclotomicSize_sub_of_switch hn h.center h.step
    (s := 0) (L := i) (i := i) (j := 0) (Nat.zero_le _) (by simp) le_rfl (Nat.zero_le _)
  change b i - b 0 ∈ {z | z ∈ cyclotomicField n ∧ IsIntegral ℤ z} ∩ sphere (q - b 0) r
  refine ⟨⟨hw ▸ w.property, hw ▸ hwint.map ((cyclotomicField n).val.restrictScalars ℤ)⟩, ?_⟩
  rwa [mem_sphere, dist_sub_right]

/-- Away from the boundaries of finitely many translated disks, activity in those disks
is locally constant and every active point lies in the corresponding open disk. -/
theorem exists_activity_neighbourhood {D : Set ℂ} (hD : D.Finite) {v : ℂ}
    (hne : ∀ z ∈ D, dist p (v + z) ≠ r) :
    ∃ δ > 0, ∀ x y : ℂ, dist x v < δ → dist y v < δ →
      ∀ z ∈ D, dist p (x + z) ≤ r → dist p (y + z) < r := by
  have hev : ∀ᶠ x in 𝓝 v, ∀ z ∈ D,
      (dist p (x + z) ≤ r → dist p (v + z) < r) ∧
      (dist p (v + z) < r → dist p (x + z) < r) := by
    refine hD.eventually_all.mpr fun z hz ↦ ?_
    have hcont : Continuous (fun x : ℂ ↦ dist p (x + z)) := by fun_prop
    rcases lt_or_gt_of_ne (hne z hz) with hlt | hgt
    · have hlt' : ∀ᶠ x in 𝓝 v, dist p (x + z) < r :=
        (isOpen_lt hcont continuous_const).mem_nhds hlt
      exact hlt'.mono fun _ hx ↦ ⟨fun _ ↦ hlt, fun _ ↦ hx⟩
    · have hgt' : ∀ᶠ x in 𝓝 v, r < dist p (x + z) :=
        (isOpen_lt continuous_const hcont).mem_nhds hgt
      exact hgt'.mono fun _ hx ↦ ⟨fun hle ↦ (hx.not_ge hle).elim, fun hlt ↦ (hgt.not_gt hlt).elim⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨δ, hδ, fun x y hx hy z hz ha ↦ (hδ' hy z hz).2 ((hδ' hx z hz).1 ha)⟩

/-- Finitely many translated circle tests have locally constant strict activity near
some centre of the ray. -/
private theorem IsSwitchRay.exists_activity_patch (h : IsSwitchRay n r p b d) (hn : n ≠ 0)
    {D : Set ℂ} (hD : D.Finite) :
    ∃ t : ℕ, ∃ δ > 0, ∀ x y : ℂ, dist x (b t) < δ → dist y (b t) < δ →
      ∀ z ∈ D, dist p (x + z) ≤ r → dist p (y + z) < r := by
  let B := ⋃ z ∈ D, range b ∩ sphere (p - z) r
  have hB : B.Finite := hD.biUnion fun z _ ↦ h.finite_centres_on_sphere hn _
  obtain ⟨t, ht⟩ : ∃ t, b t ∉ B := by
    by_contra! hsub
    exact h.infinite_range_pulledBack (hB.subset (range_subset_iff.mpr hsub))
  refine ⟨t, exists_activity_neighbourhood hD fun z hz he ↦ ht (mem_iUnion₂.mpr
    ⟨z, hz, mem_range_self t, ?_⟩)⟩
  rwa [mem_sphere, dist_comm, ← dist_add_right _ _ z, sub_add_cancel]

/-- On an open patch of a preferred ray's limit set, all sufficiently close
synchronizations have corresponding states throughout any short block visiting the patch. -/
theorem IsPreferredSwitchRay.exists_sync_patch
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    {ε : ℝ} (hε : 0 < ε) (M N : ℕ) :
    ∃ η > 0, η ≤ ε ∧
      ∃ U, IsOpen U ∧ (∃ t, (p - b t, d t) ∈ U) ∧ IsRaySyncPatch p b d η M N U := by
  have hbRay := hb.isSwitchRay hn h.toIsSwitchRay
  let L := ⋃ l ∈ Iic M, lagDisplacements b l
  let D := L - L
  have hL : L.Finite := (finite_Iic M).biUnion fun l _ ↦
    finite_lagDisplacements (finite_range_switch_displacement hn hbRay.center hbRay.step) l
  have hLag (i l : ℕ) (hl : l ≤ M) : b (i + l) - b i ∈ L :=
    mem_iUnion₂.mpr ⟨l, hl, mem_range_self i⟩
  obtain ⟨t₀, δ, hδ, htest⟩ := hbRay.exists_activity_patch hn (hL.sub hL : D.Finite)
  obtain ⟨τ, hτ, hτ'⟩ := hS.exists_translation_radius
  let η := min ε (min (δ / 2) τ)
  have hη : 0 < η := lt_min hε (lt_min (half_pos hδ) hτ)
  let U := (fun z : ℂ × ℂ ↦ p - z.1) ⁻¹' ball (b t₀) (δ / 2)
  have hU : IsOpen U := isOpen_ball.preimage (continuous_const.sub continuous_fst)
  refine ⟨η, hη, min_le_left _ _, U, hU, ⟨t₀, ?_⟩, ?_⟩
  · change p - (p - b t₀) ∈ ball (b t₀) (δ / 2)
    simpa only [sub_sub_cancel] using mem_ball_self (half_pos hδ)
  intro i j m k t _ _ hlabel hij hsync hit htm htU
  obtain ⟨_, hm, _, hk, hendlabel, hnet⟩ := hsync
  let w := b i - b j
  have hw : ‖w‖ < η := by simpa only [w, dist_eq_norm] using hij
  have hw_half : ‖w‖ < δ / 2 := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwτ : ‖w‖ < τ := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hbS := hb.mem_allowed hS.isClosed h.mem_allowed
  have hplus : ∀ x ∈ S, x + w ∈ S := hτ' w hwτ
    ⟨b j, hbS j, by rw [show b j + w = b i by dsimp [w]; abel]; exact hbS i⟩
  have hminus : ∀ x ∈ S, x + -w ∈ S := hτ' (-w) (by simpa only [norm_neg] using hwτ)
    ⟨b i, hbS i, by rw [show b i + -w = b j by dsimp [w]; abel]; exact hbS j⟩
  have ht : dist (b t) (b t₀) < δ / 2 := by
    simpa only [U, mem_preimage, Prod.fst, sub_sub_cancel, mem_ball] using htU
  have htδ : dist (b t) (b t₀) < δ := ht.trans (half_lt_self hδ)
  have ht_shift : dist (b t + -w) (b t₀) < δ := by
    have htri := dist_triangle (b t + -w) (b t) (b t₀)
    have hw_dist : dist (b t + -w) (b t) = ‖w‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_neg]
    rw [hw_dist] at htri
    linarith only [ht, hw_half, htri]
  have hbase : b t - b i ∈ L := by
    simpa only [Nat.add_sub_of_le hit] using hLag i (t - i) (by omega)
  have hbe (l : ℕ) (hl : l ≤ k) :
      b (j + l) + w ∈ S ∧ dist p (b (j + l) + w) < r := by
    refine ⟨hplus _ (hbS _), ?_⟩
    have hz : b (j + l) + w - b t ∈ D :=
      mem_sub.mpr ⟨_, hLag j l (hl.trans hk), _, hbase, by dsimp [w]; abel⟩
    have hx : (b t + -w) + (b (j + l) + w - b t) = b (j + l) := by abel
    have hy : b t + (b (j + l) + w - b t) = b (j + l) + w := by abel
    simpa only [hy] using htest _ _ ht_shift htδ _ hz (hx.symm ▸ hbRay.active (j + l))
  have heb (l : ℕ) (hl : l ≤ m) :
      b (i + l) + -w ∈ S ∧ dist p (b (i + l) + -w) < r := by
    refine ⟨hminus _ (hbS _), ?_⟩
    have hz : b (i + l) - b t ∈ D :=
      mem_sub.mpr ⟨_, hLag i l (hl.trans hm), _, hbase, by abel⟩
    have hx : b t + (b (i + l) - b t) = b (i + l) := by abel
    have hy : (b t + -w) + (b (i + l) - b t) = b (i + l) + -w := by abel
    simpa only [hy] using htest _ _ htδ ht_shift _ hz (hx.symm ▸ hbRay.active (i + l))
  have hstart : (b i, d i) = (b j + w, d j) := Prod.ext (by dsimp [w]; abel) hlabel
  have hend : (b (i + m), d (i + m)) = (b (j + k) + w, d (j + k)) :=
    Prod.ext (by dsimp [w]; linear_combination hnet) hendlabel
  obtain ⟨hmk, halign⟩ := h.eq_of_aligned_strict_blocks hn hS hb hb hstart hend hbe heb
  have hstate := halign (t - i) (by omega)
  rw [Nat.add_sub_of_le hit] at hstate
  obtain ⟨hcentre, hlabel'⟩ := Prod.mk.inj hstate
  exact ⟨j + (t - i), Nat.le_add_right _ _, by omega, hlabel'.symm,
    by dsimp [w] at hcentre; linear_combination -hcentre⟩

end TDCSG.CriticalRadius

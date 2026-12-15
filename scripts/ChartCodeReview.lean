/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks for two disks, registered translations and repeated parity -/

open TDCSG TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.StarModel TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow
open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Tiling.TripleCode
open TDCSG.Physics.DiffuseWindow TDCSG.Physics.ObservationMenu MeasureTheory

namespace ChartCodeReview

/-- At any radius above the first threshold even a boundary seed can register. -/
theorem registered_iff {r : ℝ} (hr : criticalRadius 5 < r) (b : Label) :
    OneChart.Registered r b ↔ weight b = 0 ∧ 2 * proj b ∈ closedSublevel r := by
  have h₀ := zero_mem_closedSublevel hr.le
  constructor
  · intro h
    have hx := ((Walls.StarModel.mem_orbit_iff hr h₀ _).mp h.2.1).1
    exact ⟨h.1, by simpa [closedSublevel] using hx⟩
  rintro ⟨hb, ht⟩
  have hx : seedThreshold 5 (-(2 * proj b)) ≤ r := by simpa [closedSublevel] using ht
  refine ⟨hb, (Walls.StarModel.mem_orbit_iff hr h₀ _).mpr
    ⟨hx, 0, -b, by simp [hb], by simp⟩, fun u ↦ ?_⟩
  rw [sample_recenter hr hx 0 hb, sample_eq_row hr h₀]
  simp only [endpoint_zero_index, neg_add_cancel, map_zero, mul_zero, add_zero, neg_zero]
  exact ⟨fun h ↦ ⟨_, h, sub_add_cancel ..⟩, by rintro ⟨_, h, rfl⟩; simpa using h⟩

/-- Reflect a registered shift in a hit address. -/
theorem registered_sub {r : ℝ} (hr : criticalRadius 5 < r) {a b : Label}
    (ha : weight a = 0) (hb : weight b = 0) :
    OneChart.Registered r (a - b) ↔ internal a - internal b ∈ sample 0 0 r := by
  have hw : weight (a - b) = 0 := by simp [ha, hb]
  rw [registered_iff hr, ← internal_sub, internal_mem_sample_iff hr
    (zero_mem_closedSublevel hr.le) 0 hw]
  simp [hw, closedSublevel]

/-- If two addresses are indistinguishable, composing their reflections preserves a bounded set. -/
theorem distinguish {r : ℝ} (hr : criticalRadius 5 < r) {a c : Label}
    (ha : weight a = 0) (hc : weight c = 0) (hne : internal a ≠ internal c)
    {b : Label} (hb : OneChart.Registered r b)
    (h : internal a - internal b ∈ sample 0 0 r) :
    ∃ d, OneChart.Registered r d ∧
      ¬ (internal a - internal d ∈ sample 0 0 r ↔ internal c - internal d ∈ sample 0 0 r) := by
  by_contra! hsame
  let S : Set ℂ := {x | ∃ d, OneChart.Registered r d ∧ OneChart.Registered r (a - d) ∧
    x = 2 * proj d}
  have hs : S.Nonempty := ⟨_, b, hb, (registered_sub hr ha hb.1).mpr h, rfl⟩
  have hB : Bornology.IsBounded S := (isBounded_closedSublevel r).subset (by
    rintro _ ⟨d, hd, _, rfl⟩
    exact ((registered_iff hr d).mp hd).2)
  have he (d : Label) (hd : OneChart.Registered r d) :
      OneChart.Registered r (a - d) ↔ OneChart.Registered r (c - d) := by
    rw [registered_sub hr ha hd.1, registered_sub hr hc hd.1]
    exact hsame d hd
  have hm : ∀ x ∈ S, x + 2 * (proj c - proj a) ∈ S := by
    rintro _ ⟨d, hd, had, rfl⟩
    have hcd := (he _ had).mp (by simpa)
    refine ⟨_, hcd, (he _ hcd).mpr (by simpa), ?_⟩
    rw [map_sub, map_sub]
    ring
  have hp := (mul_eq_zero.mp (shift_eq_zero hs hB hm)).resolve_left (by norm_num)
  exact hne (congrArg internal (eq_of_weight_proj (ha.trans hc.symm) (sub_eq_zero.mp hp).symm))

/-- Even the registered translations give extra words on the list realizing every repeated row. -/
theorem registered_extra {r : ℝ} (hr : necklaceRadius 5 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : Addr n ↪ ℂ,
      (∀ p : Fin 3 → Bool, RelativelyDense {v : ℂ | ∃ b, OneChart.Registered r b ∧
        v = internal b ∧ ∀ j, u j - v ∈ sample 0 0 r ↔ p j.1 = true}) ∧
      ∃ b, OneChart.Registered r b ∧ ∃ y : Addr n → Bool, (∀ i, encode n i y = 0) ∧
        ∀ j, u j - internal b ∈ sample 0 0 r ↔ y j = true := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha, hi, hd⟩ := OneChart.repeated hr n
  refine ⟨⟨internal ∘ a, hi⟩, hd, ?_⟩
  let j : Addr n := (0, 0)
  let k : Addr n := (0, ⟨1, hn⟩)
  have hne : internal (a j) ≠ internal (a k) :=
    hi.ne (fun h ↦ Nat.zero_ne_one (congrArg (fun i ↦ i.2.val) h))
  obtain ⟨_, _, hcover⟩ := hd (fun _ ↦ true)
  obtain ⟨_, ⟨b, hb, rfl, hbits⟩, _⟩ := hcover 0
  obtain ⟨d, hreg, hdiff⟩ := distinguish (criticalRadius_five_lt_necklaceRadius.trans_le hr)
    (ha j) (ha k) hne hb ((hbits j).mpr rfl)
  let y (l : Addr n) := decide (internal (a l) - internal d ∈ sample 0 0 r)
  have hy (l : Addr n) : internal (a l) - internal d ∈ sample 0 0 r ↔ y l = true :=
    decide_eq_true_iff.symm
  refine ⟨d, hreg, y, fun i ↦ ?_, hy⟩
  by_contra h
  obtain ⟨p, hp⟩ := (support_encode_iff y).mp ⟨i, h⟩
  apply hdiff
  rw [hy, hy, hp, hp]

/-- The origin can never be made vacant by a registered translation. -/
theorem fixed_origin {r : ℝ} {b : Label} (hb : OneChart.Registered r b) :
    (0 : ℂ) - internal b ∈ sample 0 0 r := by
  apply (hb.2.2 0).mpr
  refine ⟨0, by simp, by simpa using (internal_sub (0 : Label) 0).symm, ?_⟩
  simpa using mem_orbit_self 5 5 r r (-(2 * proj b))

/-- At tangency one offset per coordinate permits a word no common offset can give. -/
theorem separate_offsets :
    (∀ i : Fin 8, ∃ x : ℂ, i ∈ CirclePatterns.record (fun _ ↦ 0) 1 x ↔ i = 0) ∧
    ({0} : Finset (Fin 8)) ∉ CirclePatterns.family (fun _ ↦ 0) 1 := by
  constructor
  · intro i
    by_cases hi : i = 0
    · exact ⟨0, by simp [CirclePatterns.mem_record, hi, diskUnion, leftDisk, leftCenter]⟩
    refine ⟨4, ?_⟩
    norm_num [CirclePatterns.mem_record, hi, diskUnion, leftDisk, rightDisk, leftCenter,
      rightCenter, Metric.mem_closedBall, dist_eq_norm]
  intro h
  obtain ⟨x, hx⟩ := CirclePatterns.mem_family.mp h
  have he : (0 : Fin 8) ∈ ({0} : Finset (Fin 8)) ↔ (1 : Fin 8) ∈ ({0} : Finset (Fin 8)) := by
    rw [← hx, CirclePatterns.mem_record, CirclePatterns.mem_record]
  simp at he

/-- A single sector above the word bound forces error even allowing area-null exceptions. -/
theorem sector_error {ι : Type} [Fintype ι] {r : ι → ℝ} (C : Code r) (i : ι)
    (hi : necklaceRadius 5 ≤ r i) {n : ℕ} (z : Fin n → Label)
    (hn : 1 + n + 2 * n * (2 * n - 1) < Fintype.card ι) (d : (Fin n → Bool) → ι) :
    ∃ k, ¬ ∀ᵐ x : ℂ, C.amp k i x ≠ 0 →
      d (TDCSG.Physics.ObservationMenu.bits z (r i) x) = k := by
  classical
  by_contra! h
  have he (k : ι) : ∃ x, d (TDCSG.Physics.ObservationMenu.bits z (r i) x) = k := by
    by_contra! hk
    have hz : (fun x ↦ C.amp k i x ^ 2) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [h k] with x hx
      have : C.amp k i x = 0 := by_contra fun hn ↦ hk _ (hx hn)
      simp [this]
    exact ((C.mass k i).trans_ne (C.positive i).ne') (by rw [integral_congr_ae hz]; simp)
  choose x hx using he
  let c (j : Fin n) := 2 * proj (z j)
  let f (k : ι) := CirclePatterns.record c (r i) (x k)
  have hf : Function.Injective f := by
    intro k l hkl
    have heq : TDCSG.Physics.ObservationMenu.bits z (r i) (x k) =
        TDCSG.Physics.ObservationMenu.bits z (r i) (x l) := by
      funext j
      apply Bool.eq_iff_iff.mpr
      have hm : j ∈ f k ↔ j ∈ f l := by rw [hkl]
      simpa [f, CirclePatterns.mem_record, c, TDCSG.Physics.ObservationMenu.bits,
        (closedSublevel_eq_closedUnion_iff
          (criticalRadius_five_lt_necklaceRadius.le.trans hi)).mpr hi, closedUnion] using hm
    exact (hx k).symm.trans ((congrArg d heq).trans (hx l))
  have hb := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := CirclePatterns.family c (r i)) f
    (fun k _ ↦ CirclePatterns.mem_family.mpr ⟨x k, rfl⟩) hf.injOn
  exact hn.not_ge (by simpa using hb.trans (CirclePatterns.card_family_le c (r i)))

/-- Equal lost basis states can coexist with failed recovery on both sides of a split. -/
theorem neither_side :
    ∃ s : Finset Site, ¬ Recoverable column s ∧ ¬ Recoverable column sᶜ ∧
      (∀ e f, unitGram column s e f false false = unitGram column s e f true true) ∧
      ∃ e f, unitGram column s e f false true ≠ 0 := by
  let s : Finset Site := {(1, 0), (1, 1), (1, 2), (2, 1)}
  refine ⟨s, (recoverable_iff _).not.mpr (by decide),
    (recoverable_compl_iff _).not.mpr (by decide), (lost_equal_iff _).mpr (by decide), ?_⟩
  by_contra! h
  exact (by decide : ¬ ∀ k, ∃ l, (k, l) ∉ s) ((lost_cross_iff s).mp h)

/-- After the logical basis change the signed repetition product holds at every word. -/
theorem shor_all (b : Bool) (y : Site → Bool) :
    (column false y + (if b then -1 else 1) * column true y) / (Real.sqrt 2 : ℂ) =
      (∏ k : Fin 3, if ∀ l, y (k, l) = y (k, 0) then
        (if b && y (k, 0) then (-1 : ℂ) else 1) else 0) / (2 * (Real.sqrt 2 : ℂ)) := by
  by_cases h : ∀ k l, y (k, l) = y (k, 0)
  · have he : y = fun j ↦ y (j.1, 0) := funext fun j ↦ h j.1 j.2
    simpa only [h, implies_true, ite_true, ← he] using shor_coeff b (fun k ↦ y (k, 0))
  push Not at h
  obtain ⟨k, l, hne⟩ := h
  have hz (i) : column i y = 0 := by
    by_contra hn
    obtain ⟨p, hp⟩ := support i y hn
    exact hne ((hp (k, l)).trans (hp (k, 0)).symm)
  rw [hz, hz, Finset.prod_eq_zero (Finset.mem_univ k)
    (ite_eq_right (fun h ↦ hne (h l)))]
  simp

#print axioms registered_iff
#print axioms registered_sub
#print axioms distinguish
#print axioms registered_extra
#print axioms fixed_origin
#print axioms separate_offsets
#print axioms sector_error
#print axioms neither_side
#print axioms shor_all
#print axioms IsCode.distance_le_vcDim
#print axioms IsCode.recoverable_iff
#print axioms CirclePatterns.vcDim_le_seven_of_mask

end ChartCodeReview

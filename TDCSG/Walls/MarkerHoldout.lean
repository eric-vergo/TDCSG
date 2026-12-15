/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.EvenMarkersOrbit

/-! # Transfer when a frozen marker bank gains ports -/

@[expose] public section

namespace TDCSG.Five.MarkerHoldout

open GoldenTransfer GoldenAdditions EvenMarkers
open TDCSG.Physics.HiddenLocation.Crop (origin)
open scoped goldenRatio

/-- Charge for sending the old key at x to the new key at y, provided it is included. -/
def cost (p : Finset Cyc) (s t : Snapshot) (x y : Cyc) : ℕ :=
  (key p t y \ key p s x).card

/-- Every old key matches at its own centre. Other labels may also match. -/
def Retains (p old : Finset Cyc) (s t : Snapshot) (k : ℕ) : Prop :=
  ∀ x ∈ old, Adds k (key p s x) (key p t x)

/-- At least one row carrying this label matches the new observation. -/
def Matches (p old : Finset Cyc) (s t : Snapshot) (y : Cyc) (k : ℕ) (b : Bool) : Prop :=
  ∃ x ∈ old, target x = b ∧ Adds k (key p s x) (key p t y)

private theorem key_union (p e : Finset Cyc) (s : Snapshot) (x : Cyc) :
    key (p ∪ e) s x = key p s x ∪ key e s x := by
  simp only [key, Finset.filter_union, Finset.image_union]

private theorem key_disjoint {p e : Finset Cyc} (h : Disjoint p e)
    (s t : Snapshot) (x y : Cyc) : Disjoint (key p s x) (key e t y) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨f, hf, he⟩ := Finset.mem_image.mp hb
  have hfd : f = d := congrArg Prod.fst he
  subst f
  exact Finset.disjoint_left.mp h (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hf).1

/-- Each bank must preserve both occupied ports and their colours. Only then
do the two directed charges add to the cost of the combined match. -/
theorem adds_union_iff {p e : Finset Cyc} (s t : Snapshot) (x y : Cyc) (k : ℕ)
    (h : Disjoint p e) :
    Adds k (key (p ∪ e) s x) (key (p ∪ e) t y) ↔
      key p s x ⊆ key p t y ∧ key e s x ⊆ key e t y ∧ cost p s t x y + cost e s t x y ≤ k := by
  have sub : key (p ∪ e) s x ⊆ key (p ∪ e) t y ↔
      key p s x ⊆ key p t y ∧ key e s x ⊆ key e t y := by
    rw [key_union, key_union]
    constructor
    · intro hs
      exact ⟨fun _ ha ↦ (Finset.mem_union.mp (hs (Finset.mem_union_left _ ha))).resolve_right
        (Finset.disjoint_left.mp (key_disjoint h s t x y) ha),
        fun _ ha ↦ (Finset.mem_union.mp (hs (Finset.mem_union_right _ ha))).resolve_left
          (Finset.disjoint_left.mp (key_disjoint h.symm s t x y) ha)⟩
    · exact fun ⟨hp, he⟩ ↦ Finset.union_subset_union hp he
  unfold Adds cost
  by_cases hs : key (p ∪ e) s x ⊆ key (p ∪ e) t y
  · obtain ⟨hp, he⟩ := sub.mp hs
    rw [Finset.card_sdiff_of_subset hs, Finset.card_sdiff_of_subset hp,
      Finset.card_sdiff_of_subset he, and_iff_right hs, and_iff_right hp, and_iff_right he,
      key_union, key_union, Finset.card_union_of_disjoint (key_disjoint h t t y y),
      Finset.card_union_of_disjoint (key_disjoint h s s x x)]
    have := Finset.card_le_card hp
    have := Finset.card_le_card he
    omega
  · exact iff_of_false (fun a ↦ hs a.1) (fun a ↦ hs (sub.mpr ⟨a.1, a.2.1⟩))

/-- A fixed budget only loses candidate labels when extra ports are inspected.
Thus conflicts cannot appear, and unmatched observations stay unmatched. -/
theorem matches_of_union {p e old : Finset Cyc} {s t : Snapshot} {y : Cyc} {k : ℕ} {b : Bool}
    (h : Disjoint p e) (hm : Matches (p ∪ e) old s t y k b) : Matches p old s t y k b := by
  obtain ⟨x, hx, ht, ha⟩ := hm
  obtain ⟨hp, _, hk⟩ := (adds_union_iff s t x y k h).mp ha
  exact ⟨x, hx, ht, hp, (Nat.le_add_right _ _).trans hk⟩

/-- Increasing the budget by the number of extra ports suffices to keep
every old centre if its occupied extra ports persist. -/
theorem retains_union {p e old : Finset Cyc} {s t : Snapshot} {k : ℕ}
    (h : Disjoint p e) (hr : Retains p old s t k)
    (hs : ∀ x ∈ old, ∀ d ∈ e, s.sites.contains (x + d) → t.sites.contains (x + d)) :
    Retains (p ∪ e) old s t (k + e.card) := by
  intro x hx
  refine (adds_union_iff s t x x _ h).mpr
    ⟨(hr x hx).1, (persistence e s t x (hs x hx)).1, Nat.add_le_add (hr x hx).2 ?_⟩
  exact (Finset.card_le_card Finset.sdiff_subset).trans
    (Finset.card_image_le.trans (Finset.card_filter_le _ _))

/-- A newly acquired label must come from a previously compatible source
whose original charge falls strictly above the old budget. -/
theorem new_label {p e old : Finset Cyc} {s t : Snapshot} {y : Cyc} {k l : ℕ} {b : Bool}
    (h : Disjoint p e) (hm : Matches (p ∪ e) old s t y l b) (hn : ¬ Matches p old s t y k b) :
    ∃ x ∈ old, target x = b ∧ key p s x ⊆ key p t y ∧
      k < cost p s t x y ∧ cost p s t x y + cost e s t x y ≤ l := by
  obtain ⟨x, hx, ht, ha⟩ := hm
  obtain ⟨hp, _, hl⟩ := (adds_union_iff s t x y l h).mp ha
  exact ⟨x, hx, ht, hp, lt_of_not_ge fun hk ↦ hn ⟨x, hx, ht, hp, hk⟩, hl⟩

/-- If the budget rises by one, a previously absent label appears exactly when
a source one over the old budget agrees on the entire extra key. -/
theorem new_label_succ_iff {p e old : Finset Cyc} {s t : Snapshot} {y : Cyc} {k : ℕ} {b : Bool}
    (h : Disjoint p e) (hn : ¬ Matches p old s t y k b) :
    Matches (p ∪ e) old s t y (k + 1) b ↔
      ∃ x ∈ old, target x = b ∧ key p s x ⊆ key p t y ∧
        cost p s t x y = k + 1 ∧ key e s x = key e t y := by
  constructor
  · rintro ⟨x, hx, ht, ha⟩
    obtain ⟨hp, he, hl⟩ := (adds_union_iff s t x y _ h).mp ha
    have hk : k < cost p s t x y := lt_of_not_ge fun hle ↦ hn ⟨x, hx, ht, hp, hle⟩
    have hzero : cost e s t x y = 0 := by omega
    refine ⟨x, hx, ht, hp, by omega, Finset.Subset.antisymm he ?_⟩
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero)
  · rintro ⟨x, hx, ht, hp, hk, he⟩
    refine ⟨x, hx, ht, (adds_union_iff s t x y _ h).mpr ⟨hp, he.subset, ?_⟩⟩
    rw [hk]
    simp [cost, he]

/-- The closed test in the zero-seed search is always strict.
A squared cyclotomic norm has integral constant coefficient. -/
theorem walk_strict (q : Cyc) (h : Cyc.memCheckAt 301 100 origin ((10 : ℤ) • q)) :
    ‖Cyc.embed q‖ < radius := by
  have hb := Cyc.mem_closedBall_of_memCheckAt h le_rfl
  have hz : Cyc.embed origin = 0 := by simp [origin, Cyc.embed]
  rw [Metric.mem_closedBall, hz, dist_zero_right, Cyc.embed_smul, norm_mul,
    show ‖((10 : ℤ) : ℂ)‖ = (10 : ℝ) by norm_num] at hb
  push_cast at hb
  have hsq := Real.sq_sqrt (show 0 ≤ 301 + 100 * φ by positivity)
  have hle : ‖q.embed‖ ^ 2 ≤ 3 + φ + 1 / 100 := by
    nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr hb]
  unfold radius
  rw [Real.lt_sqrt (norm_nonneg _)]
  apply lt_of_le_of_ne hle
  intro he
  let z := Cyc.mul q q.conj
  have h₁ : z.c1 = 0 := by
    simp [z, Cyc.mul, Cyc.conj, Cyc.mulZeta, Cyc.add_def, Cyc.smul_def]
    ring
  have h₃ : z.c3 = z.c2 := by
    simp [z, Cyc.mul, Cyc.conj, Cyc.mulZeta, Cyc.add_def, Cyc.smul_def]
    ring
  rw [Cyc.norm_embed_sq h₁ h₃] at he
  have hd : ((100 * z.c0 - 301 : ℤ) : ℝ) + ((-100 * z.c2 - 100 : ℤ) : ℝ) * φ = 0 := by
    push_cast
    change (z.c0 : ℝ) - (z.c2 : ℝ) * φ = _ at he
    linarith
  have := (eq_zero_of_add_mul_phi_eq_zero hd).1
  omega

/-! ### A sparse control on three reachable sites -/

/-- Both training labels occur. -/
def pair : Finset Cyc := {inside, outside}

/-- A two-port bank with the reflected offset but without the positive offset. -/
def control : Finset Cyc := {origin, origin - offset}

/-- Two training sites, with one possible additional observed site at the later depth.
The keys recompute the marker directly at every occupied port. -/
def sparse (later : Bool) : Snapshot :=
  let sites : Std.HashSet Cyc := if later then
      (((∅ : Std.HashSet Cyc).insert (outside + offset)).insert outside).insert inside
    else ((∅ : Std.HashSet Cyc).insert outside).insert inside
  ⟨67, sites.size, sites, sites.filter (finiteMark 17), {}⟩

/-- Increasing to the least retention budget can turn an unseen row into
a conflict. These are sparse subsets of one orbit, not full depth crops. -/
theorem retention_counterexample :
    let p := control
    let q := p ∪ {offset}
    let s := sparse false
    let t := sparse true
    let y := outside + offset
    Retains p pair s t 0 ∧ ¬ Retains q pair s t 0 ∧ Retains q pair s t 1 ∧
      (∀ b, ¬ Matches p pair s t y 0 b) ∧ (∀ b, Matches q pair s t y 1 b) := by
  simp only [Retains, Matches, pair, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    exists_eq_or_imp, forall_eq, exists_eq_left, Bool.forall_bool, Adds, phase_change.1,
    phase_change.2.1]
  repeat' apply And.intro
  all_goals simp only [key, sparse, Std.HashSet.contains_iff_mem, Bool.false_eq_true, ite_false,
    ite_true, Std.HashSet.mem_insert, Std.HashSet.not_mem_empty, finiteMark,
    Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel

end TDCSG.Five.MarkerHoldout

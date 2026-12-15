/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.MarkerHoldout

/-! # Temporal transfer at the least marker retention budget -/

@[expose] public section

namespace TDCSG.Five.MarkerAnnuli

open GoldenTransfer GoldenAdditions MarkerHoldout EvenMarkers
open TDCSG.Physics.HiddenLocation.Crop (origin)

/-- The worst observed charge for carrying a training key at its original centre. -/
def retention (p old : Finset Cyc) (s t : Snapshot) : ℕ :=
  old.sup fun x ↦ cost p s t x x

/-- Provided the old keys persist, the worst charge is the least budget retaining them all. -/
theorem retains_iff {p old : Finset Cyc} {s t : Snapshot} {k : ℕ} :
    Retains p old s t k ↔
      (∀ x ∈ old, key p s x ⊆ key p t x) ∧ retention p old s t ≤ k := by
  rw [retention, Finset.sup_le_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩,
    fun ⟨h, hk⟩ x hx ↦ ⟨h x hx, hk x hx⟩⟩

/-- Once a training key is included, all subsequent additions to the test key
are charged in full to that source. -/
theorem cost_add_of_subset {p : Finset Cyc} {s t u : Snapshot} {x y : Cyc}
    (hst : key p s x ⊆ key p t y) (htu : key p t y ⊆ key p u y) :
    cost p s u x y = cost p s t x y + cost p t u y y := by
  unfold cost
  rw [Finset.card_sdiff_of_subset (hst.trans htu), Finset.card_sdiff_of_subset hst,
    Finset.card_sdiff_of_subset htu]
  have hst' := Finset.card_le_card hst
  have htu' := Finset.card_le_card htu
  omega

/-- The latest least retention budget rises by at most the largest number of
ports added at any training centre during the intervening interval. -/
theorem retention_le_add {p old : Finset Cyc} {s t u : Snapshot}
    (hst : ∀ x ∈ old, key p s x ⊆ key p t x)
    (htu : ∀ x ∈ old, key p t x ⊆ key p u x) :
    retention p old s u ≤ retention p old s t + retention p old t u := by
  apply Finset.sup_le_iff.mpr
  intro x hx
  rw [cost_add_of_subset (hst x hx) (htu x hx)]
  exact Nat.add_le_add (Finset.le_sup (f := fun q ↦ cost p s t q q) hx)
    (Finset.le_sup (f := fun q ↦ cost p t u q q) hx)

/-- If the test row grows at least as much as every training centre, a label
previously absent at the least retention budget can enter only through a
newly included source key. -/
theorem new_label_of_growth_iff {p old : Finset Cyc} {s t u : Snapshot} {y : Cyc} {b : Bool}
    (hst : ∀ x ∈ old, key p s x ⊆ key p t x)
    (htu : ∀ x ∈ old, key p t x ⊆ key p u x)
    (hy : key p t y ⊆ key p u y) (hg : retention p old t u ≤ cost p t u y y)
    (hn : ¬ Matches p old s t y (retention p old s t) b) :
    Matches p old s u y (retention p old s u) b ↔
      ∃ x ∈ old, target x = b ∧ ¬ key p s x ⊆ key p t y ∧
        Adds (retention p old s u) (key p s x) (key p u y) := by
  constructor
  · rintro ⟨x, hx, hb, ha⟩
    refine ⟨x, hx, hb, ?_, ha⟩
    intro hxy
    have hcost := cost_add_of_subset hxy hy
    have hr := retention_le_add hst htu
    have ha' : cost p s u x y ≤ retention p old s u := ha.2
    refine hn ⟨x, hx, hb, hxy, ?_⟩
    change cost p s t x y ≤ retention p old s t
    omega
  · rintro ⟨x, hx, hb, _, ha⟩
    exact ⟨x, hx, hb, ha⟩

/-- Before the first visit to a test centre, the centre port prevents a match
from any occupied training centre, at every budget. -/
theorem not_matches_of_absent {p old : Finset Cyc} {s t : Snapshot} {y : Cyc} {k : ℕ} {b : Bool}
    (hp : origin ∈ p) (hs : ∀ x ∈ old, s.sites.contains x) (hy : ¬ t.sites.contains y) :
    ¬ Matches p old s t y k b := by
  rintro ⟨x, hx, _, ha⟩
  have hx0 : x + origin = x := by cases x; simp [origin, Cyc.add_def]
  have hy0 : y + origin = y := by cases y; simp [origin, Cyc.add_def]
  have hm : (origin, finiteMark 17 (x + origin)) ∈ key p s x :=
    Finset.mem_image.mpr
      ⟨origin, Finset.mem_filter.mpr ⟨hp, by simpa only [hx0] using hs x hx⟩, rfl⟩
  obtain ⟨d, hd, he⟩ := Finset.mem_image.mp (ha.1 hm)
  have he' : d = origin := congrArg Prod.fst he
  subst d
  exact hy (by simpa only [hy0] using (Finset.mem_filter.mp hd).2)

/-- Put the fourth strictly reachable witness site into the sparse observation. -/
def controlLater : Snapshot :=
  let sites := (sparse true).sites.insert (inside + offset)
  ⟨67, sites.size, sites, sites.filter (finiteMark 17), {}⟩

/-- Without the growth bound, an already compatible source can supply a
new label. Here a stationary negative query becomes a false positive
because the least retention budget rises from zero to one. The four
sites in these sparse subsets have signed interior paths from zero. -/
theorem wrong_of_slow_growth :
    let p := control ∪ {offset}
    let s := sparse true
    let t := controlLater
    let y := outside + offset
    retention p pair s s = 0 ∧ retention p pair s t = 1 ∧ cost p s t y y = 0 ∧
      key p s inside ⊆ key p s y ∧ target y = false ∧
      ¬ Matches p pair s s y 0 true ∧ Matches p pair s t y 1 true ∧
      ¬ Matches p pair s t y 1 false := by
  dsimp only
  set p := control ∪ {offset}
  set s := sparse true
  set t := controlLater
  set y := outside + offset
  have hc : retention p pair s s = 0 ∧ retention p pair s t = 1 := by
    simp only [retention, pair, Finset.sup_insert, Finset.sup_singleton, cost, key, p, s, t,
      controlLater, sparse, Std.HashSet.contains_iff_mem, ite_true, Std.HashSet.mem_insert,
      Std.HashSet.not_mem_empty, finiteMark, Std.Legacy.Range.forIn_eq_forIn_range']
    decide +kernel
  have hkeys : cost p s t y y = 0 ∧ key p s inside ⊆ key p s y ∧
      cost p s s inside y = 1 ∧ Adds 1 (key p s inside) (key p t y) ∧
      ¬ key p s outside ⊆ key p t y := by
    simp only [cost, Adds, key, p, s, t, y, controlLater, sparse, Std.HashSet.contains_iff_mem,
      ite_true, Std.HashSet.mem_insert, Std.HashSet.not_mem_empty, finiteMark,
      Std.Legacy.Range.forIn_eq_forIn_range']
    decide +kernel
  have hy : target y = false := by
    simp only [target, Std.Legacy.Range.forIn_eq_forIn_range']
    decide +kernel
  have hmem : ∀ x ∈ pair, x = inside ∨ x = outside := by simp [pair]
  have hip : inside ∈ pair := Finset.mem_insert_self _ _
  refine ⟨hc.1, hc.2, hkeys.1, hkeys.2.1, hy, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hb, ha⟩
    rcases hmem x hx with rfl | rfl
    · have h := hkeys.2.2.1
      have ha' : cost p s s inside y ≤ 0 := ha.2
      omega
    · rw [phase_change.2.1] at hb
      contradiction
  · exact ⟨inside, hip, phase_change.1, hkeys.2.2.2.1⟩
  · rintro ⟨x, hx, hb, ha⟩
    rcases hmem x hx with rfl | rfl
    · rw [phase_change.1] at hb
      contradiction
    · exact hkeys.2.2.2.2 ha.1

end TDCSG.Five.MarkerAnnuli

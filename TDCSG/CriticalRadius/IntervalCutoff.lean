/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalForest
public import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Cutoffs for kept occurrences in translation graphs

Order edge occurrences by decreasing slack to their upper bounds. If all components are
finite at positive parameters, each type's kept occurrences have at most one extra upper
bound. The intercept of that bound differs from a lower endpoint by an algebraic number.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Relation Set

variable {ι κ : Type*} (G : IntervalSystem ι κ)

/-- The lower bound on the source coordinate of an occurrence at parameter zero. -/
noncomputable def lower (e : κ) : ℝ :=
  max (G.lo (G.src e)) (G.lo (G.dst e) - G.shift e)

/-- The upper bound on the source coordinate of an occurrence at parameter zero. -/
noncomputable def upper (e : κ) : ℝ :=
  min (G.hi (G.src e)) (G.hi (G.dst e) - G.shift e)

/-- An occurrence is available exactly when its coordinate lies between the shrunken bounds. -/
theorem mem_edges_iff {e : κ} {x t : ℝ} :
    (e, x) ∈ G.edges t ↔ G.lower e + t ≤ x ∧ x ≤ G.upper e - t := by
  change (G.lo (G.src e) + t ≤ x ∧ x ≤ G.hi (G.src e) - t) ∧
    (G.lo (G.dst e) + t ≤ x + G.shift e ∧ x + G.shift e ≤ G.hi (G.dst e) - t) ↔ _
  have hlo : G.lo (G.dst e) - G.shift e + t ≤ x ↔ G.lo (G.dst e) + t ≤ x + G.shift e := by
    constructor <;> intro h <;> linarith
  have hhi : x ≤ G.hi (G.dst e) - G.shift e - t ↔ x + G.shift e ≤ G.hi (G.dst e) - t := by
    constructor <;> intro h <;> linarith
  rw [lower, upper, ← max_add_add_right, ← min_sub_sub_right, max_le_iff, le_min_iff, hlo, hhi]
  tauto

/-- When every shift is algebraic, the coordinate difference between reachable vertices
is algebraic. -/
theorem Reach.isAlgebraic_sub {G : IntervalSystem ι κ} {E : Set (κ × ℝ)} {u v : ι × ℝ}
    (h : G.Reach E u v) (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) :
    IsAlgebraic ℚ (v.2 - u.2) := by
  induction h with
  | refl => simpa only [sub_self] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℝ))
  | @tail v w _ hs ih =>
    have hshift : IsAlgebraic ℚ (w.2 - v.2) := by
      obtain ⟨p, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hs
      · simpa [left, right] using ha p.1
      · simpa [left, right, sub_add_eq_sub_sub] using (ha p.1).neg
    simpa only [sub_add_sub_cancel] using hshift.add ih

private theorem lower_move_iff (v : ι × ℝ) (x₀ x t : ℝ) :
    G.lo (move (x - x₀) v).1 + t ≤ (move (x - x₀) v).2 ↔
      G.lo v.1 - (v.2 - x₀) ≤ x - t := by
  change G.lo v.1 + t ≤ v.2 + (x - x₀) ↔ _
  constructor <;> intro h <;> linarith

variable [LinearOrder κ]

/-- Order occurrences by decreasing slack from the upper bound, breaking ties by edge type. -/
def prior (p q : κ × ℝ) : Prop :=
  G.upper q.1 - q.2 < G.upper p.1 - p.2 ∨
    (G.upper p.1 - p.2 = G.upper q.1 - q.2 ∧ p.1 < q.1)

instance : IsStrictTotalOrder (κ × ℝ) G.prior where
  irrefl p := by simp [prior]
  trans p q r hpq hqr := by
    rcases hpq with hpq | ⟨hpq, hpq'⟩ <;> rcases hqr with hqr | ⟨hqr, hqr'⟩
    · exact Or.inl (hqr.trans hpq)
    · exact Or.inl (hqr ▸ hpq)
    · exact Or.inl (hpq ▸ hqr)
    · exact Or.inr ⟨hpq.trans hqr, hpq'.trans hqr'⟩
  trichotomous p q hpq hqp := by
    have hslack : G.upper p.1 - p.2 = G.upper q.1 - q.2 :=
      le_antisymm (le_of_not_gt fun h ↦ hpq (Or.inl h)) (le_of_not_gt fun h ↦ hqp (Or.inl h))
    have htype : p.1 = q.1 := le_antisymm
      (le_of_not_gt fun h ↦ hqp (Or.inr ⟨hslack.symm, h⟩))
      (le_of_not_gt fun h ↦ hpq (Or.inr ⟨hslack, h⟩))
    apply Prod.ext htype
    rw [htype] at hslack
    linarith

/-- Translating both occurrences preserves their priority. -/
private theorem prior_move_iff (p q : κ × ℝ) (s : ℝ) :
    G.prior (move s p) (move s q) ↔ G.prior p q := by
  simp only [prior, move, ← sub_sub, sub_lt_sub_iff_right, sub_left_inj]

/-- A discarded occurrence below its upper bound persists at a positive erosion. Translating
by half its upper slack gives the same clearance at both ends of every earlier occurrence. -/
theorem exists_pos_discard_of_lt_upper {e : κ} {x : ℝ} (hp : (e, x) ∈ G.edges 0)
    (hx : x < G.upper e)
    (hr : G.Reach (earlier (G.edges 0) G.prior (e, x)) (G.left (e, x)) (G.right (e, x))) :
    ∃ s > 0, ∃ y, (e, y) ∈ G.edges s ∧
      G.Reach (earlier (G.edges s) G.prior (e, y)) (G.left (e, y)) (G.right (e, y)) := by
  let s := (G.upper e - x) / 2
  have hmove {f : κ} {y : ℝ} (hq : (f, y) ∈ G.edges 0)
      (hslack : G.upper e - x ≤ G.upper f - y) : (f, y + s) ∈ G.edges s := by
    obtain ⟨hl, _⟩ := G.mem_edges_iff.mp hq
    exact G.mem_edges_iff.mpr ⟨by linarith, by dsimp only [s]; linarith⟩
  refine ⟨s, half_pos (sub_pos.mpr hx), x + s, hmove hp le_rfl, ?_⟩
  have h := hr.move (s := s) (F := earlier (G.edges s) G.prior (move s (e, x))) fun q hq ↦
    ⟨hmove hq.1 (hq.2.elim le_of_lt fun h ↦ h.1.ge), (G.prior_move_iff _ _ s).mpr hq.2⟩
  rw [← left_move, ← right_move] at h
  exact h

/-- Translate one coordinate to another by their difference. -/
private theorem move_sub_coordinate {α : Type*} (e : α) (x y : ℝ) :
    move (y - x) (e, x) = (e, y) := by
  simp [move]

/-- Opposite differences give inverse translations. -/
private theorem move_sub_cancel {α : Type*} (x y : ℝ) (p : α × ℝ) :
    move (y - x) (move (x - y) p) = p := by
  rw [move_move, sub_add_sub_cancel, sub_self, move_zero]

/-- Earlier occurrences satisfy their upper tests whenever the reference type is available. -/
private theorem earlier_move_iff {e : κ} {x₀ x t : ℝ} (hp : (e, x) ∈ G.edges t) (q : κ × ℝ) :
    move (x - x₀) q ∈ earlier (G.edges t) G.prior (e, x) ↔
      G.prior q (e, x₀) ∧
        G.lo (G.left q).1 - ((G.left q).2 - x₀) ≤ x - t ∧
        G.lo (G.right q).1 - ((G.right q).2 - x₀) ≤ x - t := by
  have hprior : G.prior (move (x - x₀) q) (e, x) ↔ G.prior q (e, x₀) := by
    rw [← move_sub_coordinate e x₀ x, prior_move_iff]
  constructor
  · intro h
    have he : G.Active t (G.left (move (x - x₀) q)) ∧
        G.Active t (G.right (move (x - x₀) q)) := h.1
    rw [left_move, right_move] at he
    exact ⟨hprior.1 h.2, (G.lower_move_iff _ _ _ _).1 he.1.1,
      (G.lower_move_iff _ _ _ _).1 he.2.1⟩
  · rintro ⟨h, hl, hr⟩
    have h' := hprior.2 h
    refine ⟨?_, h'⟩
    have hslack : G.upper e - x ≤ G.upper q.1 - (q.2 + (x - x₀)) :=
      h'.elim le_of_lt (fun h ↦ h.1.ge)
    have hp' := ((G.mem_edges_iff).1 hp).2
    have hu : q.2 + (x - x₀) ≤ G.upper q.1 - t := by linarith
    have hus := hu.trans (sub_le_sub_right (min_le_left _ _) t)
    have hut := hu.trans (sub_le_sub_right (min_le_right _ _) t)
    change G.Active t (G.left (move (x - x₀) q)) ∧ G.Active t (G.right (move (x - x₀) q))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [left_move]
      exact (G.lower_move_iff _ _ _ _).2 hl
    · exact hus
    · rw [right_move]
      exact (G.lower_move_iff _ _ _ _).2 hr
    · change q.2 + (x - x₀) + G.shift q.1 ≤ G.hi (G.dst q.1) - t
      change q.2 + (x - x₀) ≤ G.hi (G.dst q.1) - G.shift q.1 - t at hut
      linarith

/-- The ends of `p` lie in `S` and can be joined inside `S` by earlier occurrences in `E`.
Both ends are tested even for the empty walk. -/
def Bypass (E : Set (κ × ℝ)) (p : κ × ℝ) (S : Set (ι × ℝ)) : Prop :=
  p ∈ G.edgesOn S ∧
    G.Reach (earlier E G.prior p ∩ G.edgesOn S) (G.left p) (G.right p)

/-- A bypass only tests vertices in the component of the source in the earlier graph. -/
theorem Bypass.mono {G : IntervalSystem ι κ} {E : Set (κ × ℝ)} {p : κ × ℝ}
    {S T : Set (ι × ℝ)} (h : G.Bypass E p S)
    (hST : ∀ v ∈ G.comp (earlier E G.prior p) (G.left p), v ∈ S → v ∈ T) :
    G.Bypass E p T := by
  let C := G.comp (earlier E G.prior p) (G.left p)
  have hright : G.right p ∈ C := h.2.mono inter_subset_left
  refine ⟨⟨hST _ mem_comp_self h.1.1, hST _ hright h.1.2⟩, ?_⟩
  have hwalk := h.2
  generalize G.right p = v at hwalk ⊢
  induction hwalk with
  | refl => exact ReflTransGen.refl
  | @tail v w hv hs ih =>
    have hvC : v ∈ C := Reach.mono hv inter_subset_left
    have hwC : w ∈ C := Reach.trans hvC (reach_of_step (hs.mono inter_subset_left))
    obtain ⟨q, hq, hends⟩ := hs
    have hendsC : G.left q ∈ C ∧ G.right q ∈ C := by
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hvC, hwC⟩
      · exact ⟨hwC, hvC⟩
    exact ReflTransGen.tail ih ⟨q, ⟨hq.1, hST _ hendsC.1 hq.2.1, hST _ hendsC.2 hq.2.2⟩,
      hends⟩

/-- Every vertex on an earlier walk has at least the original upper slack of the source. -/
theorem upper_le_of_mem_earlier_comp {E : Set (κ × ℝ)} {e : κ} {x₀ : ℝ} {v : ι × ℝ}
    (hv : v ∈ G.comp (earlier E G.prior (e, x₀)) (G.left (e, x₀))) :
    G.upper e ≤ G.hi v.1 - (v.2 - x₀) := by
  let S := {w : ι × ℝ | G.upper e ≤ G.hi w.1 - (w.2 - x₀)}
  refine G.comp_subset_of_step (S := S) ?_ ?_ hv
  · simp only [S, mem_ofPred_eq, left, sub_self, sub_zero]
    exact min_le_left _ _
  · rintro u w _ ⟨q, hq, hends⟩
    have hslack : G.upper e - x₀ ≤ G.upper q.1 - q.2 :=
      hq.2.elim le_of_lt (fun h ↦ h.1.ge)
    have hu : G.upper q.1 ≤ G.hi (G.src q.1) := min_le_left _ _
    have hv : G.upper q.1 ≤ G.hi (G.dst q.1) - G.shift q.1 := min_le_right _ _
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [S, mem_ofPred_eq, left, right] <;> linarith

/-- Translate an earlier walk to a new system of windows, keeping the priority fixed. -/
theorem Bypass.reach_move {G : IntervalSystem ι κ} {E : Set (κ × ℝ)} {e : κ} {x₀ x : ℝ}
    {S : Set (ι × ℝ)} (h : G.Bypass E (e, x₀) (move (x - x₀) ⁻¹' S)) :
    G.Reach (earlier (G.edgesOn S) G.prior (e, x)) (G.left (e, x)) (G.right (e, x)) := by
  have hm := h.2.move (s := x - x₀) (F := earlier (G.edgesOn S) G.prior (e, x)) fun q hq ↦ by
    refine ⟨?_, ?_⟩
    · change G.left (move _ q) ∈ S ∧ G.right (move _ q) ∈ S
      rw [left_move, right_move]
      exact hq.2
    · rw [← move_sub_coordinate e x₀ x, prior_move_iff]
      exact hq.1.2
  simpa only [← left_move, ← right_move, move_sub_coordinate] using hm

/-- An earlier walk in other windows translates back to the reference graph if all its
possible lower tests fit there. The original priority gives the upper tests. -/
theorem bypass_of_discard {S : Set (ι × ℝ)} {e : κ} {x₀ t₀ x : ℝ}
    (hp₀ : (e, x₀) ∈ G.edges t₀) (hl : ∀ v ∈ S, G.lo v.1 - (v.2 - x) ≤ x₀ - t₀)
    (hp : (e, x) ∈ G.edgesOn S)
    (hr : G.Reach (earlier (G.edgesOn S) G.prior (e, x)) (G.left (e, x)) (G.right (e, x))) :
    G.Bypass (G.edges t₀) (e, x₀) (move (x - x₀) ⁻¹' S) := by
  let F := earlier (G.edges t₀) G.prior (e, x₀) ∩ G.edgesOn (move (x - x₀) ⁻¹' S)
  refine ⟨?_, ?_⟩
  · change move _ (G.left (e, x₀)) ∈ S ∧ move _ (G.right (e, x₀)) ∈ S
    rw [← left_move, ← right_move, move_sub_coordinate]
    exact hp
  · have hm := hr.move (s := x₀ - x) (F := F) fun q hq ↦ by
      refine ⟨(G.earlier_move_iff hp₀ q).2 ⟨hq.2, hl _ hq.1.1, hl _ hq.1.2⟩, ?_⟩
      change move _ (G.left (move _ q)) ∈ S ∧ move _ (G.right (move _ q)) ∈ S
      rw [← left_move, ← right_move, move_sub_cancel]
      exact hq.1
    simpa only [← left_move, ← right_move, move_sub_coordinate] using hm

/-- A cutoff is a minimum of the largest lower endpoint tests along earlier walks in
a reference component. The reference occurrence has strict slack above this minimum. -/
structure Cutoff (e : κ) (x₀ t₀ c : ℝ) : Prop where
  /-- The reference graph has positive erosion. -/
  pos : 0 < t₀
  /-- The reference occurrence is available. -/
  available : (e, x₀) ∈ G.edges t₀
  /-- A strict margin allows small perturbations of the cutoff. -/
  lt : c < x₀ - t₀
  /-- The cutoff is attained at a vertex of the reference component. -/
  level : ∃ v ∈ G.comp (G.edges t₀) (G.left (e, x₀)), G.lo v.1 - (v.2 - x₀) = c
  /-- There is an earlier walk with all lower tests at most `c`. -/
  witness : G.Bypass (G.edges t₀) (e, x₀) {v | G.lo v.1 - (v.2 - x₀) ≤ c}
  /-- No earlier walk has all lower tests strictly below `c`. -/
  minimal : ¬ G.Bypass (G.edges t₀) (e, x₀) {v | G.lo v.1 - (v.2 - x₀) < c}

/-- A discarded occurrence at a positive erosion yields a cutoff at half that erosion. -/
theorem exists_cutoff (hfin : ∀ s > 0, ∀ u, (G.comp (G.edges s) u).Finite)
    {e : κ} {x₀ s : ℝ} (hs : 0 < s) (hp : (e, x₀) ∈ G.edges s)
    (hr : G.Reach (earlier (G.edges s) G.prior (e, x₀)) (G.left (e, x₀)) (G.right (e, x₀))) :
    ∃ c, G.Cutoff e x₀ (s / 2) c := by
  classical
  let p₀ := (e, x₀)
  let E₀ := G.edges (s / 2)
  let C := G.comp E₀ (G.left p₀)
  let level (v : ι × ℝ) := G.lo v.1 - (v.2 - x₀)
  let P (z : ℝ) := G.Bypass E₀ p₀ {v | level v ≤ z}
  have hsub : G.edges s ⊆ E₀ := by
    rintro ⟨f, y⟩ hy
    obtain ⟨hl, hu⟩ := G.mem_edges_iff.1 hy
    exact G.mem_edges_iff.2 ⟨by linarith, by linarith⟩
  have hlevel {v : ι × ℝ} (hv : G.Active s v) : level v ≤ x₀ - s := by
    dsimp only [level]
    linarith [hv.1]
  have hP : P (x₀ - s) :=
    ⟨⟨hlevel hp.1, hlevel hp.2⟩, hr.mono fun _ hq ↦
      ⟨⟨hsub hq.1, hq.2⟩, hlevel hq.1.1, hlevel hq.1.2⟩⟩
  let B := (hfin (s / 2) (half_pos hs) (G.left p₀)).toFinset.image level
  have hB {v : ι × ℝ} (hv : v ∈ C) : level v ∈ B :=
    Finset.mem_image.mpr ⟨v, Set.Finite.mem_toFinset _ |>.2 hv, rfl⟩
  -- A bypass has a largest allowed level among the vertices in the reference component.
  have hdiscrete (T : Set ℝ) (h : G.Bypass E₀ p₀ {v | level v ∈ T}) :
      ∃ b ∈ B, b ∈ T ∧ P b := by
    let S := B.filter (· ∈ T)
    have hS : S.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨hB mem_comp_self, h.1.1⟩⟩
    let b := S.max' hS
    have hb : b ∈ B ∧ b ∈ T := Finset.mem_filter.mp (S.max'_mem hS)
    refine ⟨b, hb.1, hb.2, h.mono fun v hv hvT ↦ ?_⟩
    have hvC : v ∈ C := Reach.mono hv fun _ hq ↦ hq.1
    exact S.le_max' _ (Finset.mem_filter.mpr ⟨hB hvC, hvT⟩)
  let W := B.filter P
  obtain ⟨b, hb, hb₀, hPb⟩ := hdiscrete (Iic (x₀ - s)) hP
  have hbW : b ∈ W := Finset.mem_filter.mpr ⟨hb, hPb⟩
  have hW : W.Nonempty := ⟨b, hbW⟩
  let c := W.min' hW
  have hc : c ∈ B ∧ P c := Finset.mem_filter.mp (W.min'_mem hW)
  have hle : c ≤ x₀ - s := (W.min'_le _ hbW).trans hb₀
  refine ⟨c, half_pos hs, hsub hp, by linarith, ?_, hc.2, fun h ↦ ?_⟩
  · obtain ⟨v, hv, hvlevel⟩ := Finset.mem_image.mp hc.1
    exact ⟨v, (Set.Finite.mem_toFinset _).1 hv, hvlevel⟩
  · obtain ⟨a, ha, halt, hPa⟩ := hdiscrete (Iio c) h
    exact (not_lt.2 (W.min'_le a (Finset.mem_filter.mpr ⟨ha, hPa⟩))) halt

/-- Among available occurrences, a uniform erosion adds exactly `t` to the cutoff. -/
theorem Cutoff.discard_iff {G : IntervalSystem ι κ} {e : κ} {x₀ t₀ c t x : ℝ}
    (hc : G.Cutoff e x₀ t₀ c) (hp : (e, x) ∈ G.edges t) :
    G.Reach (earlier (G.edges t) G.prior (e, x)) (G.left (e, x)) (G.right (e, x)) ↔
      c ≤ x - t := by
  let S := {v | G.Active t v}
  constructor
  · intro hr
    by_contra! hlt
    have hl (v : ι × ℝ) (hv : v ∈ S) : G.lo v.1 - (v.2 - x) ≤ x₀ - t₀ := by
      have hv' : G.Active t v := hv
      linarith [hv'.1, hc.lt]
    have hb := G.bypass_of_discard hc.available hl hp hr
    exact hc.minimal (hb.mono fun v _ hv ↦ ((G.lower_move_iff _ _ _ _).1 hv.1).trans_lt hlt)
  · intro h
    refine Bypass.reach_move (S := S) (x₀ := x₀) (hc.witness.mono fun v hv hl ↦ ?_)
    refine ⟨(G.lower_move_iff _ _ _ _).2 (hl.trans h), ?_⟩
    change v.2 + (x - x₀) ≤ G.hi v.1 - t
    linarith [G.upper_le_of_mem_earlier_comp hv, (G.mem_edges_iff.1 hp).2]

/-- For each type, either every available occurrence is kept or the kept occurrences are
exactly the available ones below a single cutoff. Its intercept differs from a lower
endpoint by an algebraic number. -/
theorem kept_cutoff (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hfin : ∀ t > 0, ∀ u, (G.comp (G.edges t) u).Finite) (e : κ) :
    (∀ t > 0, ∀ x, (e, x) ∈ G.kept (G.edges t) G.prior ↔ (e, x) ∈ G.edges t) ∨
      ∃ c : ℝ, (∃ i, IsAlgebraic ℚ (c - G.lo i)) ∧
        ∀ t > 0, ∀ x, (e, x) ∈ G.kept (G.edges t) G.prior ↔
          (e, x) ∈ G.edges t ∧ x < c + t := by
  classical
  by_cases hex : ∃ t > 0, ∃ x, (e, x) ∈ G.edges t ∧
      G.Reach (earlier (G.edges t) G.prior (e, x)) (G.left (e, x)) (G.right (e, x))
  · right
    obtain ⟨s, hs, x₀, hp₀, hr₀⟩ := hex
    obtain ⟨c, hc⟩ := G.exists_cutoff hfin hs hp₀ hr₀
    refine ⟨c, ?_, ?_⟩
    · obtain ⟨v, hv, hvlevel⟩ := hc.level
      have ha' : IsAlgebraic ℚ (v.2 - x₀) := Reach.isAlgebraic_sub hv ha
      refine ⟨v.1, ?_⟩
      rw [← hvlevel, sub_right_comm, sub_self, zero_sub]
      exact ha'.neg
    · intro t _ x
      by_cases hp : (e, x) ∈ G.edges t
      · change (_ ∧ ¬ _) ↔ _
        rw [hc.discard_iff hp, not_le, sub_lt_iff_lt_add]
      · exact ⟨fun h ↦ (hp h.1).elim, fun h ↦ (hp h.1).elim⟩
  · exact Or.inl fun t ht x ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hr ↦ hex ⟨t, ht, x, h, hr⟩⟩⟩

end TDCSG.CriticalRadius.IntervalSystem

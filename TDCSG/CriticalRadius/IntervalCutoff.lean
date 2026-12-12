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

private theorem prior_move_iff (p q : κ × ℝ) (s : ℝ) :
    G.prior (move s p) (move s q) ↔ G.prior p q := by
  simp only [prior, move, ← sub_sub, sub_lt_sub_iff_right, sub_left_inj]

private theorem move_sub_coordinate {α : Type*} (e : α) (x y : ℝ) :
    move (y - x) (e, x) = (e, y) := by
  simp [move]

private theorem move_sub_cancel {α : Type*} (x y : ℝ) (p : α × ℝ) :
    move (y - x) (move (x - y) p) = p := by
  rw [move_move, sub_add_sub_cancel, sub_self, move_zero]

-- Earlier occurrences satisfy their upper tests whenever the reference type is available.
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
    obtain ⟨t₀, ht₀, x₀, hp₀, hr₀⟩ := hex
    let p₀ := (e, x₀)
    let E₀ := G.edges t₀
    let C := G.comp E₀ (G.left p₀)
    let level (v : ι × ℝ) := G.lo v.1 - (v.2 - x₀)
    let Q (z : ℝ) := earlier E₀ G.prior p₀ ∩ G.edgesOn {v | level v ≤ z}
    let P (z : ℝ) := (level (G.left p₀) ≤ z ∧ level (G.right p₀) ≤ z) ∧
      G.Reach (Q z) (G.left p₀) (G.right p₀)
    have hroot {t x : ℝ} (hp : (e, x) ∈ G.edges t) :
        level (G.left p₀) ≤ x - t ∧ level (G.right p₀) ≤ x - t := by
      change G.Active t (G.left (e, x)) ∧ G.Active t (G.right (e, x)) at hp
      rw [← move_sub_coordinate e x₀ x, left_move, right_move] at hp
      exact ⟨(G.lower_move_iff _ _ _ _).1 hp.1.1, (G.lower_move_iff _ _ _ _).1 hp.2.1⟩
    have hmono : Monotone P := by
      intro a b hab h
      exact ⟨⟨h.1.1.trans hab, h.1.2.trans hab⟩, h.2.mono fun q hq ↦
        ⟨hq.1, ⟨hq.2.1.trans hab, hq.2.2.trans hab⟩⟩⟩
    have href (q : κ × ℝ) : q ∈ earlier E₀ G.prior p₀ ↔
        G.prior q p₀ ∧ level (G.left q) ≤ x₀ - t₀ ∧ level (G.right q) ≤ x₀ - t₀ := by
      simpa only [sub_self, move_zero] using G.earlier_move_iff (x₀ := x₀) hp₀ q
    have hP₀ : P (x₀ - t₀) :=
      ⟨hroot hp₀, hr₀.mono fun q hq ↦ ⟨hq, ((href q).1 hq).2⟩⟩
    -- All witnesses below the reference threshold translate back to the reference component.
    have hcutoff {t x : ℝ} (hp : (e, x) ∈ G.edges t) :
        G.Reach (earlier (G.edges t) G.prior (e, x)) (G.left (e, x)) (G.right (e, x)) ↔
          P (x - t) := by
      constructor
      · intro hr
        by_cases hz : x - t ≤ x₀ - t₀
        · refine ⟨hroot hp, ?_⟩
          have hm := hr.move (s := x₀ - x) (F := Q (x - t)) fun q hq ↦ by
            have hq' := (G.earlier_move_iff hp (move (x₀ - x) q)).1
              (move_sub_cancel x₀ x q ▸ hq)
            exact ⟨(href _).2 ⟨hq'.1, hq'.2.1.trans hz, hq'.2.2.trans hz⟩, hq'.2⟩
          simpa only [← left_move, ← right_move, move_sub_coordinate] using hm
        · exact hmono (le_of_not_ge hz) hP₀
      · intro h
        have hm := h.2.move (s := x - x₀) (F := earlier (G.edges t) G.prior (e, x)) fun q hq ↦
          (G.earlier_move_iff hp q).2 ⟨hq.1.2, hq.2⟩
        simpa only [← left_move, ← right_move, p₀, move_sub_coordinate] using hm
    let B := (hfin t₀ ht₀ (G.left p₀)).toFinset.image level
    have hB {v : ι × ℝ} (hv : v ∈ C) : level v ∈ B :=
      Finset.mem_image.mpr ⟨v, Set.Finite.mem_toFinset _ |>.2 hv, rfl⟩
    have hleft : G.left p₀ ∈ C := mem_comp_self
    have hright : G.right p₀ ∈ C := hr₀.mono fun _ hq ↦ hq.1
    -- A witness at any threshold also works at the greatest candidate below that threshold.
    have hdiscrete {z : ℝ} (hz : P z) : ∃ b ∈ B, b ≤ z ∧ P b := by
      let S := B.filter (· ≤ z)
      have hS : S.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨hB hleft, hz.1.1⟩⟩
      let b := S.max' hS
      have hb : b ∈ B ∧ b ≤ z := Finset.mem_filter.mp (S.max'_mem hS)
      have hround {v : ι × ℝ} (hv : v ∈ C) (h : level v ≤ z) : level v ≤ b :=
        S.le_max' _ (Finset.mem_filter.mpr ⟨hB hv, h⟩)
      have hroundWalk {u : ι × ℝ} (hwalk : G.Reach (Q z) (G.left p₀) u) :
          G.Reach (Q b) (G.left p₀) u := by
        induction hwalk with
        | refl => exact ReflTransGen.refl
        | @tail v w hv hs ih =>
          have hvC : v ∈ C := Reach.mono (G := G) hv fun _ hq ↦ hq.1.1
          have hwC : w ∈ C := Reach.trans hvC (reach_of_step (hs.mono fun _ hq ↦ hq.1.1))
          obtain ⟨q, hq, hends⟩ := hs
          have hendsC : G.left q ∈ C ∧ G.right q ∈ C := by
            rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hvC, hwC⟩
            · exact ⟨hwC, hvC⟩
          exact ReflTransGen.tail ih ⟨q, ⟨hq.1, hround hendsC.1 hq.2.1, hround hendsC.2 hq.2.2⟩,
            hends⟩
      exact ⟨b, hb.1, hb.2, ⟨hround hleft hz.1.1, hround hright hz.1.2⟩, hroundWalk hz.2⟩
    let W := B.filter P
    have hW : W.Nonempty := by
      obtain ⟨b, hb, _, hPb⟩ := hdiscrete hP₀
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, hPb⟩⟩
    let c := W.min' hW
    have hc : c ∈ B ∧ P c := Finset.mem_filter.mp (W.min'_mem hW)
    have hP {z : ℝ} : P z ↔ c ≤ z := by
      refine ⟨fun h ↦ ?_, fun h ↦ hmono h hc.2⟩
      obtain ⟨b, hb, hbz, hPb⟩ := hdiscrete h
      exact (W.min'_le _ (Finset.mem_filter.mpr ⟨hb, hPb⟩)).trans hbz
    refine ⟨c, ?_, ?_⟩
    · obtain ⟨v, hv, hvlevel⟩ := Finset.mem_image.mp hc.1
      have hvC : G.Reach E₀ (G.left p₀) v := (Set.Finite.mem_toFinset _).1 hv
      have ha' : IsAlgebraic ℚ (v.2 - x₀) := hvC.isAlgebraic_sub ha
      refine ⟨v.1, ?_⟩
      rw [← hvlevel, show level v - G.lo v.1 = -(v.2 - x₀) by dsimp [level]; linarith]
      exact ha'.neg
    · intro t _ x
      by_cases hp : (e, x) ∈ G.edges t
      · change (_ ∧ ¬ _) ↔ _
        rw [hcutoff hp, hP, not_le, sub_lt_iff_lt_add]
      · exact ⟨fun h ↦ (hp h.1).elim, fun h ↦ (hp h.1).elim⟩
  · exact Or.inl fun t ht x ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hr ↦ hex ⟨t, ht, x, h, hr⟩⟩⟩

end TDCSG.CriticalRadius.IntervalSystem

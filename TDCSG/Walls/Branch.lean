/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Exterior

/-!
# Exact branches of an exterior word

A Boolean mask records every test, including inactive tests. The prefix used to pull
back each disk contains only the earlier active letters. Continuity of the completed
action is equivalent to agreement at the point of all incident affine formulas.
-/

@[expose] public section

open Set Metric Filter Topology TDCSG.Family

namespace TDCSG.Exterior.Branch

noncomputable section

/-- Activation histories of the given word, including histories with empty cells. -/
def masks (w : List Letter) : Set (List Bool) := {m | m.length = w.length}

theorem finite_masks (w : List Letter) : (masks w).Finite := by
  induction w with
  | nil => simp [masks]
  | cons l w ih =>
    apply ((ih.image (List.cons true)).union (ih.image (List.cons false))).subset
    rintro (_ | ⟨b, m⟩) h
    · simp [masks] at h
    have hm : m ∈ masks w := Nat.succ.inj h
    cases b
    · exact .inr (mem_image_of_mem _ hm)
    · exact .inl (mem_image_of_mem _ hm)

/-- Keep a turn precisely when its bit is set. -/
def advance (u : List Letter) (l : Letter) (b : Bool) := if b then u ++ [l] else u

/-- The active subword, accumulated after the already active prefix `u`. -/
def kept (u : List Letter) : List Letter → List Bool → List Letter
  | l :: w, b :: m => kept (advance u l b) w m
  | _, _ => u

/-- Pulled centres paired with the decisions prescribed there. -/
def tests (n : ℕ) (u : List Letter) : List Letter → List Bool → List (ℂ × Bool)
  | l :: w, b :: m => (pull n u l, b) :: tests n (advance u l b) w m
  | _, _ => []

/-- The predicate `p` gives a positive answer exactly at the marked tests. -/
def Matches (p : ℂ → Prop) (t : List (ℂ × Bool)) : Prop :=
  ∀ d ∈ t, d.2 = true ↔ p d.1

/-- The cell of a mask. False bits impose closed disk constraints. -/
def cell (n : ℕ) (r : ℝ) (w : List Letter) (m : List Bool) : Set ℂ :=
  {x | Matches (fun c ↦ r < dist x c) (tests n [] w m)}

/-- All possible centres, regardless of feasibility of their history. -/
def centres (n : ℕ) (w : List Letter) : Set ℂ :=
  ⋃ m ∈ masks w, Prod.fst '' {d : ℂ × Bool | d ∈ tests n [] w m}

theorem finite_centres (n : ℕ) (w : List Letter) : (centres n w).Finite :=
  (finite_masks w).biUnion fun _ _ ↦ (List.finite_toSet _).image _

variable {n : ℕ} {r : ℝ} {u w : List Letter} {m : List Bool} {x : ℂ}

theorem mem_centres (hm : m ∈ masks w) {d : ℂ × Bool} (hd : d ∈ tests n [] w m) :
    d.1 ∈ centres n w :=
  mem_biUnion hm (mem_image_of_mem _ hd)

theorem matches_cons {p : ℂ → Prop} {d : ℂ × Bool} {t : List (ℂ × Bool)} :
    Matches p (d :: t) ↔ (d.2 = true ↔ p d.1) ∧ Matches p t := by
  simp [Matches]

/-- A fixed assignment of signs to centres determines one history even when some
centres are visited repeatedly. -/
theorem unique_mask (n : ℕ) (p : ℂ → Prop) (u w : List Letter) :
    ∃! m, m ∈ masks w ∧ Matches p (tests n u w m) := by
  classical
  induction w generalizing u with
  | nil =>
    refine ⟨[], ⟨rfl, by simp [Matches, tests]⟩, fun m h ↦ ?_⟩
    exact List.eq_nil_of_length_eq_zero h.1
  | cons l w ih =>
    let b := decide (p (pull n u l))
    obtain ⟨m, ⟨hm, ht⟩, huniq⟩ := ih (advance u l b)
    refine ⟨b :: m, ⟨congrArg Nat.succ hm, matches_cons.mpr ⟨decide_eq_true_iff, ht⟩⟩, ?_⟩
    rintro (_ | ⟨a, v⟩) ⟨hv, ha⟩
    · simp [masks] at hv
    rw [tests, matches_cons] at ha
    have hab : a = b := Bool.eq_iff_iff.mpr (ha.1.trans decide_eq_true_iff.symm)
    subst a
    rw [huniq v ⟨Nat.succ.inj hv, ha.2⟩]

theorem partition (n : ℕ) (r : ℝ) (w : List Letter) (x : ℂ) :
    ∃! m, m ∈ masks w ∧ x ∈ cell n r w m :=
  unique_mask n (fun c ↦ r < dist x c) [] w

theorem run_kept (hm : m ∈ masks w)
    (ht : Matches (fun c ↦ r < dist x c) (tests n u w m)) :
    run n r w (globalWord n u x) = globalWord n (kept u w m) x := by
  induction w generalizing u m with
  | nil => cases m <;> rfl
  | cons l w ih =>
    cases m with
    | nil => simp [masks] at hm
    | cons b m =>
      rw [tests, matches_cons] at ht
      have hb : b = true ↔ r < dist x (pull n u l) := ht.1
      rw [dist_pull] at hb
      rw [run, kept, ← ih (Nat.succ.inj hm) ht.2, step]
      cases b <;> simp [← hb, advance, globalWord_append, globalWord]

theorem run_eq (hm : m ∈ masks w) (hx : x ∈ cell n r w m) :
    run n r w x = globalWord n (kept [] w m) x :=
  run_kept (u := []) hm hx

/-- Nonincident cells can all be excluded in a single neighbourhood. -/
theorem eventually_incident (n : ℕ) (r : ℝ) (w : List Letter) (x : ℂ) :
    ∀ᶠ z in 𝓝 x, ∃ m ∈ masks w, z ∈ cell n r w m ∧ x ∈ closure (cell n r w m) := by
  have ha : ∀ᶠ z in 𝓝 x, ∀ m ∈ masks w,
      z ∈ cell n r w m → x ∈ closure (cell n r w m) := by
    apply (finite_masks w).eventually_all.mpr
    intro m _
    by_cases h : x ∈ closure (cell n r w m)
    · exact Eventually.of_forall fun _ _ ↦ h
    rw [mem_closure_iff_frequently, not_frequently] at h
    exact h.mono fun _ hz hmem ↦ (hz hmem).elim
  filter_upwards [ha] with z hz
  obtain ⟨m, ⟨hm, hc⟩, _⟩ := partition n r w z
  exact ⟨m, hm, hc, hz m hm hc⟩

/-- No regularity hypotheses on the contact, radius or order are needed. -/
theorem continuousAt_iff :
    ContinuousAt (run n r w) x ↔
      ∀ m ∈ masks w, x ∈ closure (cell n r w m) →
        globalWord n (kept [] w m) x = run n r w x := by
  constructor
  · intro h m hm hx
    by_contra hne
    have ht := ((isometry_global n (kept [] w m)).continuous.continuousAt.sub h).eventually_ne
      (sub_ne_zero.mpr hne)
    obtain ⟨z, hz, hz'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually ht).exists
    exact hz' (sub_eq_zero.mpr (run_eq hm hz).symm)
  · intro h s hs
    have he : ∀ᶠ z in 𝓝 x, ∀ m ∈ masks w, x ∈ closure (cell n r w m) →
        globalWord n (kept [] w m) z ∈ s := by
      apply (finite_masks w).eventually_all.mpr
      intro m hm
      by_cases hx : x ∈ closure (cell n r w m)
      · rw [← h m hm hx] at hs
        filter_upwards [(isometry_global n (kept [] w m)).continuous.continuousAt hs]
          with z hz _
        exact hz
      exact Eventually.of_forall fun _ hcl ↦ (hx hcl).elim
    apply mem_of_superset (he.and (eventually_incident n r w x))
    rintro z ⟨hz, m, hm, hc, hcl⟩
    change run n r w z ∈ s
    rw [run_eq hm hc]
    exact hz m hm hcl

end

end TDCSG.Exterior.Branch

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.DeletedPulseSharp

/-!
# Directed edges after a lost tick

An observed edge comes from one of at most two raw indices. For pulses whose runs
have length at least two, every raw edge away from the endpoints survives.
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse.ThreeEdges

open EdgeCrossover (AdmissibleWidth pulse)
open PulseDuration (Pulse edge interval_pulse)

variable {n m u a d i j S : ℕ} {x y : ℕ → Bool} {c : Bool}

/-- Three transitions to the same bit within a span of two short periods. -/
def HasTriple (x : ℕ → Bool) (n S : ℕ) : Prop :=
  ∃ (c : Bool) (i j k : ℕ), i < j ∧ j < k ∧ k + 1 < S ∧ k ≤ i + 2 * n ∧
    edge x c i ∧ edge x c j ∧ edge x c k

/-- A prefix equality transports its internal transitions. -/
theorem edge_congr (h : ∀ i < S, x i = y i) (hi : i + 1 < S) :
    edge x c i ↔ edge y c i := by
  simp only [edge, h i (by omega), h (i + 1) hi]

/-- A survivor edge lifts to a raw edge between its two readings. -/
theorem edge_lift (h : edge (dropTick d x) c i) :
    ∃ j, tick d i ≤ j ∧ j < tick d (i + 1) ∧ edge x c j := by
  have hi := h.1
  have hj := h.2
  simp only [dropTick, Function.comp_apply, tick] at hi hj
  by_cases hd : i + 1 < d
  · have hd' : i < d := by omega
    exact ⟨i, by simp [tick, hd'], by simp [tick, hd],
      by simpa [edge, hd, hd'] using And.intro hi hj⟩
  by_cases hd' : d ≤ i
  · exact ⟨i + 1, by simp [tick, not_lt_of_ge hd'], by simp [tick, hd],
      by simpa [edge, hd, not_lt_of_ge hd'] using And.intro hi hj⟩
  have hid : i < d := by omega
  have hi' : x i ≠ c := by simpa [hid] using hi
  have hj' : x (i + 1 + 1) = c := by simpa [hd] using hj
  by_cases hmid : x (i + 1) = c
  · exact ⟨i, by simp [tick, hid], by simp [tick, hd], hi', hmid⟩
  · exact ⟨i + 1, by simp [tick, hid], by simp [tick, hd], hmid, hj'⟩

/-- A lifted index differs from the surviving index by at most one tick. -/
theorem lift_bounds {p : ℕ} (hp : tick d i ≤ p) (hp' : p < tick d (i + 1)) :
    i ≤ p ∧ p ≤ i + 1 := by
  unfold tick at hp hp'
  split_ifs at hp hp' <;> omega

private theorem lift_lt {p q : ℕ} (hp : p < tick d (i + 1)) (hq : tick d j ≤ q)
    (hij : i < j) : p < q := by
  unfold tick at hp hq
  split_ifs at hp hq <;> omega

/-- Successive raw edges of the same direction are at least one period apart. -/
theorem same_edge_gap (hx : Pulse m x) (hi : edge x c i) (hj : edge x c j) (hij : i < j) :
    i + m ≤ j := by
  obtain ⟨r, _, hr⟩ := hx c
  have hd : m ∣ j - i := Nat.ModEq.dvd' ((hr i).mp hi |>.trans ((hr j).mp hj).symm)
  have := Nat.le_of_dvd (show 0 < j - i by omega) hd
  omega

/-- Two surviving edges of the same direction span at least one period minus one. -/
theorem survivor_edge_gap (hx : Pulse m x) (hi : edge (dropTick d x) c i)
    (hj : edge (dropTick d x) c j) (hij : i < j) : i + m ≤ j + 1 := by
  obtain ⟨p, hp, hp', he⟩ := edge_lift hi
  obtain ⟨q, hq, hq', he'⟩ := edge_lift hj
  have hg := same_edge_gap hx he he' (lift_lt hp' hq hij)
  have := lift_bounds hp hp'
  have := lift_bounds hq hq'
  omega

/-- Joining across the loss can shrink the span of a triple by at most one tick. -/
theorem no_triple (hx : Pulse m x) (hnm : n < m) : ¬HasTriple (dropTick d x) n S := by
  rintro ⟨c, i, j, k, hij, hjk, _, hik, hi, hj, hk⟩
  obtain ⟨p, hp, hp', he⟩ := edge_lift hi
  obtain ⟨q, hq, hq', he'⟩ := edge_lift hj
  obtain ⟨r, hr, hr', he''⟩ := edge_lift hk
  have h₁ := same_edge_gap hx he he' (lift_lt hp' hq hij)
  have h₂ := same_edge_gap hx he' he'' (lift_lt hq' hr hjk)
  have := lift_bounds hp hp'
  have := lift_bounds hr hr'
  omega

/-- A phase of an admissible-width pulse has one raw edge of each direction per period. -/
theorem is_pulse (hn : 3 ≤ n) (hu : AdmissibleWidth n u) (a : ℕ) : Pulse n (pulse n u a) := by
  unfold AdmissibleWidth at hu
  exact interval_pulse (by omega) (by omega) fun _ ↦ rfl

/-- The residue at the earlier tick specifies the direction of an edge. -/
theorem edge_at_residue (hu : 0 < u) (hn : u < n) :
    edge (pulse n u a) c i ↔ (i + a) % n = (if c then n - 1 else u - 1) := by
  rw [edge, pulse, pulse, add_right_comm, ← Nat.mod_add_mod (i + a) n 1]
  have := Nat.mod_lt (i + a) (by omega : 0 < n)
  by_cases h : (i + a) % n + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    cases c <;> simp <;> omega
  rw [show (i + a) % n + 1 = n by omega, Nat.mod_self]
  cases c <;> simp [hu] <;> omega

/-- An edge repeats after a period. -/
theorem edge_add_period (hx : Pulse n x) (hi : edge x c i) : edge x c (i + n) := by
  obtain ⟨r, _, hr⟩ := hx c
  rw [hr] at hi ⊢
  simpa using hi

private theorem next_eq (hu : 2 ≤ u) (hn : u + 2 ≤ n)
    (hi : edge (pulse n u a) c i) : pulse n u a (i + 1 + 1) = c := by
  rw [edge_at_residue (by omega) (by omega)] at hi
  have hmod : (i + 1 + 1 + a) % n = ((i + a) % n + 2) % n := by
    rw [show i + 1 + 1 + a = i + a + 2 by omega, Nat.mod_add_mod]
  unfold pulse
  rw [hmod, hi]
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [show ¬u - 1 + 2 < u by omega]
  · simp only [ite_true]
    rw [show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp [show 1 < u by omega]

private theorem prev_ne (hu : 2 ≤ u) (hn : u + 2 ≤ n)
    (hi : edge (pulse n u a) c (i + 1)) : pulse n u a i ≠ c := by
  rw [edge_at_residue (by omega) (by omega)] at hi
  rw [show i + 1 + a = i + a + 1 by omega, ← Nat.mod_add_mod] at hi
  have hlt := Nat.mod_lt (i + a) (by omega : 0 < n)
  have hnext : (i + a) % n + 1 < n := by
    by_contra! h
    rw [show (i + a) % n + 1 = n by omega, Nat.mod_self] at hi
    cases c <;> simp at hi <;> omega
  rw [Nat.mod_eq_of_lt hnext] at hi
  cases c <;> simp [pulse] at hi ⊢ <;> omega

/-- With both run lengths at least two, deletion away from the initial tick
preserves the edge and moves its earlier index back exactly when the lost tick
is at or before that index. -/
theorem edge_drop (hu : 2 ≤ u) (hn : u + 2 ≤ n) (hd : 0 < d)
    (hi : edge (pulse n u a) c i) :
    edge (dropTick d (pulse n u a)) c (if d ≤ i then i - 1 else i) := by
  by_cases hp : d ≤ i
  · have hpred : i - 1 + 1 = i := by omega
    have prev : pulse n u a (i - 1) ≠ c :=
      prev_ne hu hn (hpred.symm ▸ hi)
    simp only [hp, ↓reduceIte, edge, dropTick, Function.comp_apply, tick, hpred]
    constructor
    · split_ifs <;> simpa [hpred] using (by first | exact prev | exact hi.1)
    · simp [not_lt_of_ge hp, hi.2]
  · simp only [hp, ↓reduceIte, edge, dropTick, Function.comp_apply, tick, show i < d by omega]
    refine ⟨hi.1, ?_⟩
    split_ifs
    · exact hi.2
    · exact next_eq hu hn hi

end TDCSG.Walls.DeletedPulse.ThreeEdges

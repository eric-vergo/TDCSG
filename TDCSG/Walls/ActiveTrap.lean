/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ActiveTrapReplay
public import TDCSG.Walls.TargetTree
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Three fivefold translation demands

On the prescribed annulus, each pair admits one fully active spelling of the same
translation. The joint active component has 21 ordered triples and misses the requested
destination. A single piecewise word realizes all three demands with selective idle steps.
-/

@[expose] public section

namespace TDCSG.Walls.ActiveTrap

open Five Five.Cyc PinGerm Continuation

/-- The three requested destinations in the magnified chart. -/
def destination : Fin 3 → Cyc := ![⟨3, 6, 0, -6⟩, ⟨3, 10, 8, 2⟩, ⟨7, 14, 4, -2⟩]

/-- Each source is two chart units to the right of its destination. -/
def source (i : Fin 3) : Cyc := destination i + ⟨2, 0, 0, 0⟩

/-- Physical position of a magnified chart address. -/
noncomputable def site (q : Cyc) : ℂ := physical (targetPoint q)

/-- The actual piecewise action sends the specified source to its destination. -/
def Moves (r : ℝ) (w : List Letter) (i : Fin 3) : Prop :=
  applyWord 5 r w (site (source i)) = site (destination i)

/-- All turns at this source are active and its physical endpoint is correct. -/
def Serves (r : ℝ) (w : List Letter) (i : Fin 3) : Prop :=
  wordCost 5 w (site (source i)) ≤ r ∧ Moves r w i

/-- All physical triples attainable by a single word, with every turn active at all sites. -/
def component (r : ℝ) : Set (Fin 3 → ℂ) :=
  {x | ∃ w : List Letter, ∀ i, wordCost 5 w (site (source i)) ≤ r ∧
    applyWord 5 r w (site (source i)) = x i}

set_option maxRecDepth 2048 in
/-- The sources and destinations belong to the same list of 312 annulus targets. -/
theorem mem_annulusTargets (i : Fin 3) :
    source i ∈ annulusTargets ∧ destination i ∈ annulusTargets := by
  revert i
  decide +kernel

/-- The six physical points are distinct. -/
theorem sites_nodup :
    ([source 0, source 1, source 2, destination 0, destination 1,
      destination 2].map site).Nodup := by
  have h : [source 0, source 1, source 2, destination 0, destination 1, destination 2].Pairwise
      (fun p q ↦ targetSeparated (targetPoint p) (targetPoint q) = true) := by decide +kernel
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact h.imp (fun hp ↦ targetSeparated_sound hp)

/-- All three demands specify the same physical displacement. -/
theorem site_source (i : Fin 3) :
    site (source i) = site (destination i) + site ⟨2, 0, 0, 0⟩ := by
  simp only [site, source, physical_targetPoint, EvenMarkers.physical, embed_linePt, embed_add]
  ring

/-- The spelling indexed by the omitted demand. -/
def pairWord (j : Fin 3) : List Letter :=
  targetSpell (!["BabaBABabaBABAABABabaBABababbabaBABabaBABAABA",
    "bABAABABabaBABAbabABAbabAbabABAbabABABabaBABAABA",
    "babaababbabaababABAbabABAbabaBABabaBABababABAbabABA"] j)

/-- A single piecewise spelling for the full triple. -/
def commonWord : List Letter :=
  targetSpell "BabAbbABaBaaBABabaBABAbabABAbabAbaBaaBAbABBabaBABababABAbabABA"

variable {r : ℝ}

private theorem pair_checks : ∀ j, (pairWord j).length = 45 + 3 * j.val ∧
    ∀ i, i ≠ j → targetTrace (pairWord j) (targetPoint (source i)) =
      some (targetPoint (destination i)) := by decide +kernel

/-- Omitting demand 0, 1 or 2 gives an active witness of length 45, 48 or 51. -/
theorem pairWord_spec (hr : R ≤ r) (j : Fin 3) :
    (pairWord j).length = 45 + 3 * j.val ∧ ∀ i, i ≠ j → Serves r (pairWord j) i :=
  ⟨(pair_checks j).1, fun i hi ↦ activeTrace_sound hr ((pair_checks j).2 i hi)⟩

private theorem active_eq {w : List Letter} {x : ℂ} (hc : wordCost 5 w x ≤ r) :
    applyWord 5 r w x = globalWord 5 w x :=
  CriticalRadius.IntervalWalk.applyWord_eq_globalWord_of_valid
    ((wordCost_le_iff ((wordCost_nonneg _ _ _).trans hc)).mp hc)

private theorem affine (w : List Letter) (x y t : ℂ) :
    globalWord 5 w (x + t * (y - x)) =
      globalWord 5 w x + t * (globalWord 5 w y - globalWord 5 w x) := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih => simp only [globalWord, Letter.glob_affine, ih]

/-- All three spellings induce exactly the same unrestricted translation. -/
theorem pairWord_global (j : Fin 3) (z : ℂ) :
    globalWord 5 (pairWord j) z = z - site ⟨2, 0, 0, 0⟩ := by
  have hp : ∀ k, ∃ i m, i ≠ k ∧ m ≠ k ∧
      targetSeparated (targetPoint (source i)) (targetPoint (source m)) = true := by
    decide +kernel
  obtain ⟨i, m, hi, hm, hd⟩ := hp j
  have hne : site (source i) ≠ site (source m) := targetSeparated_sound hd
  have he (k : Fin 3) (hk : k ≠ j) :
      globalWord 5 (pairWord j) (site (source k)) = site (source k) - site ⟨2, 0, 0, 0⟩ := by
    obtain ⟨hc, ht⟩ := (pairWord_spec le_rfl j).2 k hk
    rw [← active_eq hc, show applyWord 5 R (pairWord j) (site (source k)) =
      site (destination k) from ht, site_source, add_sub_cancel_right]
  let t := (z - site (source i)) / (site (source m) - site (source i))
  have hz : site (source i) + t * (site (source m) - site (source i)) = z := by
    unfold t
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm), add_sub_cancel]
  rw [← hz, affine, he i hi, he m hm]
  ring

/-- Every pair can share an active word of at most 51 letters. -/
theorem pairwise_active (hr : R ≤ r) (i j : Fin 3) :
    ∃ w : List Letter, w.length ≤ 51 ∧ Serves r w i ∧ Serves r w j := by
  have h : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k, hi, hj⟩ := h i j
  obtain ⟨hl, hw⟩ := pairWord_spec hr k
  exact ⟨pairWord k, by omega, hw i hi, hw j hj⟩

/-- The 62-letter word realizes the full triple with the physical piecewise action. -/
theorem commonWord_spec (hr : R ≤ r) (hr' : r < 5 / 2) :
    commonWord.length = 62 ∧ ∀ i, Moves r commonWord i := by
  have h : ∀ i, targetReplay commonWord (targetPoint (source i)) =
      some (targetPoint (destination i)) := by decide +kernel
  exact ⟨by decide +kernel, fun i ↦ targetReplay_sound hr hr' (h i)⟩

private abbrev State := Fin 3 → Cyc

private noncomputable def realize (s : State) : Fin 3 → ℂ := fun i ↦ physical (s i)

private def paths : List (List Letter) :=
  ["", "a", "A", "b", "B", "aa", "AA", "ba", "bA", "bb", "Ba", "BA", "BB", "baa", "bAA",
    "Baa", "BAA", "BBa", "BBA", "BBaa", "BBAA"].map targetSpell

private def endState (w : List Letter) : State := fun i ↦
  w.foldl (fun q l ↦ targetMove l q) (targetPoint (source i))

private def states : List State := paths.map endState

private def step (l : Letter) (s : State) : State := fun i ↦ targetMove l (s i)

private def closed (s : State) (l : Letter) : Bool :=
  decide (∃ i, targetFar l (s i) = true) ||
    states.any (fun t ↦ decide (∀ i, t i = step l s i))

private def misses (s : State) : Bool :=
  targetSeparated (s 0) (targetPoint (destination 0))

private theorem checks : states.all (fun s ↦
    closed s .a && closed s .aInv && closed s .b && closed s .bInv && misses s) := by
  decide +kernel

private theorem checks_of_mem {s : State} (hs : s ∈ states) :
    (∀ l, closed s l) ∧ misses s := by
  have h := List.all_eq_true.mp checks s hs
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hA⟩, hb⟩, hB⟩, hd⟩ := h
  exact ⟨fun l ↦ by cases l <;> assumption, hd⟩

private theorem step_mem {s : State} (hs : s ∈ states) {l : Letter}
    (hl : ∀ i, dist (physical (s i)) l.center < 5 / 2) : step l s ∈ states := by
  have h := (checks_of_mem hs).1 l
  simp only [closed, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ⟨i, hi⟩ | ⟨t, ht, he⟩
  · exact ((hl i).not_ge (targetFar_sound hi)).elim
  · rwa [← show t = step l s from funext he]

private theorem confined {w : List Letter} {s : State} (hs : s ∈ states)
    (hc : ∀ i, wordCost 5 w (physical (s i)) < 5 / 2) :
    ∃ t ∈ states, ∀ i, globalWord 5 w (physical (s i)) = physical (t i) := by
  induction w generalizing s with
  | nil => exact ⟨s, hs, fun _ ↦ rfl⟩
  | cons l w ih =>
    simp only [wordCost_cons, max_lt_iff] at hc
    obtain ⟨t, ht, he⟩ := ih (step_mem (l := l) hs (fun i ↦ (hc i).1))
      (fun i ↦ by rw [step, physical_targetMove]; exact (hc i).2)
    refine ⟨t, ht, fun i ↦ ?_⟩
    simpa only [step, physical_targetMove, globalWord] using he i

private theorem confined_start {w : List Letter}
    (hc : ∀ i, wordCost 5 w (site (source i)) < 5 / 2) :
    ∃ t ∈ states, ∀ i, globalWord 5 w (site (source i)) = physical (t i) :=
  confined (s := endState []) (List.mem_map_of_mem (by decide +kernel : [] ∈ paths)) hc

/-- Even matching just the first unrestricted endpoint costs at least `5/2` at some source. -/
theorem cost_gap {w : List Letter}
    (h : globalWord 5 w (site (source 0)) = site (destination 0)) :
    ∃ i, 5 / 2 ≤ wordCost 5 w (site (source i)) := by
  by_contra! hc
  obtain ⟨t, ht, he⟩ := confined_start hc
  exact targetSeparated_sound (p := t 0) (q := targetPoint (destination 0))
    (checks_of_mem ht).2 ((he 0).symm.trans h)

/-- No word of any length can serve all three demands below `5/2`. -/
theorem not_jointly_active (hr : r < 5 / 2) : ¬∃ w, ∀ i, Serves r w i := by
  rintro ⟨w, hw⟩
  obtain ⟨i, hi⟩ := cost_gap ((active_eq (hw 0).1).symm.trans (hw 0).2)
  exact (hr.trans_le hi).not_ge (hw i).1

private theorem paths_legal : paths.all fun w ↦ decide (∀ i,
    targetTrace w (targetPoint (source i)) = some (endState w i)) := by decide +kernel

private theorem component_eq (hr : R ≤ r) (hr' : r < 5 / 2) :
    component r = {x | x ∈ states.map realize} := by
  ext x
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨t, ht, he⟩ := confined_start (fun i ↦ (hw i).1.trans_lt hr')
    refine List.mem_map.mpr ⟨t, ht, funext fun i ↦ ?_⟩
    exact (he i).symm.trans ((active_eq (hw i).1).symm.trans (hw i).2)
  · intro hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show x ∈ states.map realize from hx)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
    have h := of_decide_eq_true (List.all_eq_true.mp paths_legal w hw)
    exact ⟨w, fun i ↦ activeTrace_sound hr (h i)⟩

private theorem states_separated :
    states.Pairwise (fun s t ↦ targetSeparated (s 0) (t 0) = true) := by decide +kernel

private theorem states_nodup : (states.map realize).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine states_separated.imp ?_
  intro s t h he
  exact targetSeparated_sound h (congrFun he 0)

/-- The full component contains exactly 21 distinct ordered triples of physical points. -/
theorem component_ncard (hr : R ≤ r) (hr' : r < 5 / 2) : (component r).ncard = 21 := by
  classical
  rw [component_eq hr hr', ← List.coe_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup states_nodup, List.length_map]
  decide +kernel

/-- At the annulus threshold, the pairwise test fails for active words.
The actual piecewise action admits a common solution. -/
theorem separation :
    (∀ i j, ∃ w : List Letter, w.length ≤ 51 ∧ Serves R w i ∧ Serves R w j) ∧
    (¬∃ w, ∀ i, Serves R w i) ∧
    (∃ w : List Letter, w.length = 62 ∧ ∀ i, Moves R w i) := by
  have hr : R < 5 / 2 := by linarith [R_bounds.2]
  exact ⟨pairwise_active le_rfl, not_jointly_active hr, commonWord, commonWord_spec le_rfl hr⟩

end TDCSG.Walls.ActiveTrap

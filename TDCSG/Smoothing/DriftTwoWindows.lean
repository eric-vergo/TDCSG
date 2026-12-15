/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.DriftTwoBasic
import Mathlib.Tactic.FinCases

/-!
# Two loss locations in short and extended windows
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

open SlowResonance (bit signal)

variable {δ ε : ℝ} {L p r : ℕ}

/-- Equality of the rational survivor tables suffices for equality over real
starting phases. -/
theorem sameAfter_of_gridSurvivors {a b c d : ℕ}
    (hp : 0 < p) (hb : 0 < b) (hd : 0 < d)
    (hδ : 1 + δ / 8 = a / (25 * (b : ℝ))) (hε : 1 + ε / 8 = c / (25 * (d : ℝ)))
    (h₁ : ∀ w ∈ gridSurvivors r L p a b, w ∈ gridSurvivors r L p c d)
    (h₂ : ∀ w ∈ gridSurvivors r L p c d, w ∈ gridSurvivors r L p a b) :
    SameAfter r δ ε L p := by
  intro w
  rw [observedAfter_iff_grid hp hb hδ, observedAfter_iff_grid hp hd hε]
  exact ⟨h₁ w, h₂ w⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Check the two rational tables at all three lengths in the kernel.
/-- Drifts minus one tenth and zero merge at five, six and seven scheduled ticks. -/
theorem merger_two_short (h₅ : 5 ≤ L) (h₇ : L ≤ 7) : Merger 2 L := by
  refine ⟨by omega, -1 / 10, 0, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · interval_cases L <;>
      apply sameAfter_of_gridSurvivors (a := 395) (b := 16) (c := 25) (d := 1)
        (by decide) (by decide) (by decide) (by norm_num) (by norm_num) <;> decide +kernel
  · interval_cases L <;>
      apply sameAfter_of_gridSurvivors (a := 395) (b := 16) (c := 25) (d := 1)
        (by decide) (by decide) (by decide) (by norm_num) (by norm_num) <;> decide +kernel
  rw [full_iff (by omega) (by norm_num) (by norm_num)]
  intro h
  have he := ((h.1 (by omega)).1).mp (by norm_num : (-1 / 10 : ℝ) < 0)
  norm_num at he

/-- No deletion budget can merge distinct intact classes before five ticks. -/
theorem not_merger_before_five (hL : L ≤ 4) : ¬ Merger r L := by
  rintro ⟨_, δ, ε, hδ, hε, _, _, h⟩
  apply h
  apply (full_iff (by omega) hδ hε).mpr
  unfold Matches
  repeat' apply And.intro
  all_goals omega

private theorem clockWord_prefix {M : ℕ} (h : L ≤ M) (x : ℝ) :
    clockWord δ x L p <+: clockWord δ x M p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold clockWord
  rw [List.ofFn_add]
  exact ⟨_, rfl⟩

/-- Every short survivor is the prefix of a long survivor at the same deletion
budget. Conversely, the prefix of the appropriate length reads a short survivor. -/
theorem observedAfter_iff_prefix {M : ℕ} {w : List Bool} (hr : r ≤ L) (hL : L ≤ M) :
    ObservedAfter r δ L p w ↔
      w.length = L - r ∧ ∃ v, ObservedAfter r δ M p v ∧ w <+: v := by
  constructor
  · rintro ⟨hw, x, hx⟩
    obtain ⟨u, hu⟩ := clockWord_prefix (δ := δ) (p := p) hL x
    refine ⟨hw, w ++ u, ⟨?_, x, ?_⟩, ⟨u, rfl⟩⟩
    · have he := congrArg List.length hu
      simp only [clockWord, List.length_append, List.length_ofFn] at he ⊢
      omega
    rw [← hu]
    exact hx.append (.refl _)
  rintro ⟨hw, v, ⟨hv, x, hx⟩, ⟨u, rfl⟩⟩
  obtain ⟨a, b, hab, ha, hb⟩ := List.append_sublist_iff.mp hx
  have hlen := hb.length_le
  have he := congrArg List.length hab
  simp only [clockWord, List.length_append, List.length_ofFn] at he
  have haL : a.length ≤ L := by simp only [List.length_append] at hv; omega
  have hap : a <+: clockWord δ x M p := ⟨b, hab.symm⟩
  have ht : (clockWord δ x M p).take L = clockWord δ x L p := by
    obtain ⟨z, hz⟩ := clockWord_prefix (δ := δ) (p := p) hL x
    rw [← hz]
    exact List.take_left' (by simp [clockWord])
  refine ⟨hw, x, ha.trans ?_⟩
  rw [← ht]
  exact (List.prefix_take_iff.mpr ⟨hap, haL⟩).sublist

/-- Equality of the complete survivor sets implies equality at every shorter
schedule with the same deletion budget. -/
theorem SameAfter.shorten {M : ℕ} (h : SameAfter r δ ε M p) (hr : r ≤ L) (hL : L ≤ M) :
    SameAfter r δ ε L p := by
  intro w
  rw [observedAfter_iff_prefix hr hL, observedAfter_iff_prefix hr hL]
  refine and_congr_right fun _ ↦ exists_congr fun v ↦ ?_
  exact and_congr_left' (h v)

/-- The span of an increasing selection of ticks is at least its index span. -/
theorem lift_span {m L : ℕ} (f : Fin m ↪o Fin L) {i j : Fin m} (hij : i ≤ j) :
    (f i).val + j.val ≤ (f j).val + i.val := by
  let g (i : ℕ) : ℕ := if hi : i < m then (f ⟨i, hi⟩).val else L + i
  have hg : StrictMono g := by
    intro a b hab
    unfold g
    split_ifs with ha hb hb
    · exact f.strictMono hab
    · have he := (f ⟨a, ha⟩).isLt
      omega
    · omega
    · omega
  have he := hg.add_le_nat (j.val - i.val) i.val
  rw [Nat.sub_add_cancel hij] at he
  have hi : g i.val = (f i).val := dite_eq_left i.isLt
  have hj : g j.val = (f j).val := dite_eq_left j.isLt
  rw [hi, hj] at he
  have hij' : i.val ≤ j.val := hij
  omega

/-- A prescribed set of survivor positions can all be hits. -/
def MarkedAfter (r : ℕ) (δ : ℝ) (L p : ℕ) (marks : List (Fin (L - r))) : Prop :=
  ∃ w, ObservedAfter r δ L p w ∧ ∀ i ∈ marks, w[i.val]? = some true

/-- A marked test depends only on the survivor words. -/
theorem SameAfter.marked (h : SameAfter r δ ε L p) (marks : List (Fin (L - r))) :
    MarkedAfter r δ L p marks ↔ MarkedAfter r ε L p marks :=
  exists_congr fun w ↦ and_congr_left' (h w)

private theorem markedAfter_iff {marks : List (Fin (L - r))} :
    MarkedAfter r δ L p marks ↔
      ∃ (x : ℝ) (f : Fin (L - r) ↪o Fin L),
        ∀ i ∈ marks, signal (9 / 25) x δ p (f i).val = true := by
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨x, f, hf⟩ := (observedAfter_iff hw.1).mp hw
    refine ⟨x, f, fun i hi ↦ ?_⟩
    let j : Fin w.length := i.cast hw.1.symm
    have he : j.cast hw.1 = i := by
      apply Fin.ext
      rfl
    have hm := h i hi
    have hlt : i.val < w.length := by simpa only [hw.1] using i.isLt
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hm
    simpa only [he, List.get_eq_getElem] using (hf j).symm.trans hm
  rintro ⟨x, f, hf⟩
  let w := List.ofFn fun i : Fin (L - r) ↦ signal (9 / 25) x δ p (f i).val
  have hw : w.length = L - r := List.length_ofFn
  refine ⟨w, (observedAfter_iff hw).mpr ⟨x, f, ?_⟩, ?_⟩
  · intro i
    exact List.get_ofFn _ i
  intro i hi
  rw [List.getElem?_eq_getElem (show i.val < w.length by simp [hw]),
    Option.some.injEq]
  exact (List.getElem_ofFn _).trans (hf i hi)

private theorem hit_shift (x : ℝ) (i j : ℕ) :
    signal (9 / 25) x δ p (i + j) =
      signal (9 / 25) (x + i * (1 + δ / 8)) δ p j := by
  unfold signal
  congr 2
  push_cast
  ring

private theorem hits_shift {x : ℝ} {i j : ℕ}
    (hi : signal (9 / 25) x δ p i = true) (hj : signal (9 / 25) x δ p (i + j) = true) :
    ∃ y, signal (9 / 25) y δ p 0 = true ∧ signal (9 / 25) y δ p j = true := by
  refine ⟨x + i * (1 + δ / 8), ?_, ?_⟩
  · rwa [← hit_shift, Nat.add_zero]
  rwa [← hit_shift]

private theorem no_gap_two (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1 / 10) :
    ¬ ∃ x, signal (9 / 25) x δ 4 0 = true ∧ signal (9 / 25) x δ 4 2 = true := by
  rw [pair_iff 2 1 (by decide) (by norm_num [abs_le]; constructor <;> linarith)]
  norm_num [abs_le]
  intro h
  linarith

private theorem short_cut (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1 / 10) :
    (∃ x, signal (9 / 25) x δ 4 0 = true ∧ signal (9 / 25) x δ 4 41 = true) ↔
      δ ≤ 88 / 1025 := by
  rw [pair_iff 41 10 (by decide) (by norm_num [abs_le]; constructor <;> linarith)]
  norm_num [abs_le]
  constructor
  · intro h
    linarith [h.2]
  intro h
  constructor <;> linarith

private def marks42 : List (Fin (42 - 2)) := [0, 1, 3, 4, 6, 39]

private def lift42 : Fin (42 - 2) ↪o Fin 42 :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨i.val + (if i.val < 2 then 0 else 1) + (if i.val < 5 then 0 else 1), by
      have hi := i.isLt
      split_ifs <;> omega⟩)
    (by
      intro i j hij
      change i.val < j.val at hij
      change i.val + (if i.val < 2 then 0 else 1) + (if i.val < 5 then 0 else 1) <
        j.val + (if j.val < 2 then 0 else 1) + (if j.val < 5 then 0 else 1)
      split_ifs <;> omega)

private theorem hit_at_zero (n k : ℕ)
    (h₀ : 0 ≤ (n : ℝ) * (1 + δ / 8) / 4 - k)
    (h₁ : (n : ℝ) * (1 + δ / 8) / 4 - k ≤ 9 / 25) :
    signal (9 / 25) 0 δ 4 n = true := by
  rw [signal, bit, decide_eq_true_eq, zero_add, ← Int.fract_sub_natCast _ k]
  change Int.fract ((n : ℝ) * (1 + δ / 8) / 4 - k) ≤ 9 / 25
  rwa [Int.fract_eq_self.mpr ⟨h₀, by linarith⟩]

/-- With two losses at length forty-two, disjoint short-clock gaps detect the
extra positive cut. Each gap forces one lost index, so the outer observed
positions read the two original endpoints. -/
theorem marked_42_iff (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1 / 10) :
    MarkedAfter 2 δ 42 4 [0, 1, 3, 4, 6, 39] ↔ δ ≤ 88 / 1025 := by
  change MarkedAfter 2 δ 42 4 marks42 ↔ _
  rw [markedAfter_iff]
  constructor
  · rintro ⟨x, f, hf⟩
    have gap (i : Fin (42 - 2)) (hi : i.val + 2 < 42 - 2)
        (ha : signal (9 / 25) x δ 4 (f i).val = true)
        (hb : signal (9 / 25) x δ 4 (f ⟨i.val + 2, hi⟩).val = true) :
        (f i).val + 3 ≤ (f ⟨i.val + 2, hi⟩).val := by
      have he := lift_span f (i := i) (j := ⟨i.val + 2, hi⟩) (by
        change i.val ≤ i.val + 2
        omega)
      change (f i).val + (i.val + 2) ≤ _ at he
      by_contra! e
      have hg : (f ⟨i.val + 2, hi⟩).val = (f i).val + 2 := by omega
      rw [hg] at hb
      exact no_gap_two h₀ h₁ (hits_shift ha hb)
    have h₁₃ : (f 1).val + 3 ≤ (f 3).val :=
      gap 1 (by decide) (hf 1 (by decide)) (hf 3 (by decide))
    have h₄₆ : (f 4).val + 3 ≤ (f 6).val :=
      gap 4 (by decide) (hf 4 (by decide)) (hf 6 (by decide))
    have h₀₁ := lift_span f (i := 0) (j := 1) (by decide)
    have h₃₄ := lift_span f (i := 3) (j := 4) (by decide)
    have h₆₃₉ := lift_span f (i := 6) (j := 39) (by decide)
    change (f 0).val + 1 ≤ (f 1).val + 0 at h₀₁
    change (f 3).val + 4 ≤ (f 4).val + 3 at h₃₄
    change (f 6).val + 39 ≤ (f 39).val + 6 at h₆₃₉
    have hlast : (f 39).val < 42 := (f 39).isLt
    have he₀ : (f 0).val = 0 := by omega
    have he₃₉ : (f 39).val = 41 := by omega
    apply (short_cut h₀ h₁).mp
    refine ⟨x, ?_, ?_⟩
    · simpa only [he₀] using hf 0 (by decide)
    simpa only [he₃₉] using hf 39 (by decide)
  intro hc
  refine ⟨0, lift42, ?_⟩
  intro i hi
  simp only [marks42, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hit_at_zero 0 0 (by norm_num) (by norm_num)
  · exact hit_at_zero 1 0 (by norm_num; linarith) (by norm_num; linarith)
  · exact hit_at_zero 4 1 (by norm_num; linarith) (by norm_num; linarith)
  · exact hit_at_zero 5 1 (by norm_num; linarith) (by norm_num; linarith)
  · exact hit_at_zero 8 2 (by norm_num; linarith) (by norm_num; linarith)
  exact hit_at_zero 41 10 (by norm_num; linarith) (by norm_num; linarith)

/-- These drifts agree on all old comparisons and still differ after two
unlocated deletions at length forty-two. -/
theorem separates_42 :
    Matches (2 / 25) (9 / 100) 42 ∧ ¬ SameAfter 2 (2 / 25) (9 / 100) 42 4 := by
  refine ⟨by norm_num [Matches], fun h ↦ ?_⟩
  have he := h.marked [0, 1, 3, 4, 6, 39]
  rw [marked_42_iff (by norm_num) (by norm_num), marked_42_iff (by norm_num) (by norm_num)] at he
  norm_num at he

end TDCSG.Smoothing.DriftBands

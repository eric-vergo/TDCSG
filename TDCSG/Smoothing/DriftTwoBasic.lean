/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.DriftSurvivors
public import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Sublists

/-!
# Unlocated deletions of drift words

We use sublists to describe the surviving ticks. Exact and partial records have
the same tests at lengths up to the number of survivors.
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

open List
open SlowResonance (signal)
open DetunedLoss (phases realize row cover)

variable {δ ε : ℝ} {L p r : ℕ} {w : List Bool}

/-- The intact prefix of the calibrated clock, in chronological order. -/
noncomputable def clockWord (δ x : ℝ) (L p : ℕ) : List Bool :=
  List.ofFn fun i : Fin L ↦ signal (9 / 25) x δ p i

theorem clockWord_get {x : ℝ} (i : Fin (clockWord δ x L p).length) :
    (clockWord δ x L p).get i = signal (9 / 25) x δ p i := by
  exact (List.get_ofFn (fun k : Fin L ↦ signal (9 / 25) x δ p k) i).trans
    (congrArg (signal (9 / 25) x δ p) (Fin.val_cast _ i))

/-- A sequence of bits which occurs at increasing ticks of a single intact word. -/
def Attainable (δ : ℝ) (L p : ℕ) (w : List Bool) : Prop :=
  ∃ x : ℝ, w <+ clockWord δ x L p

/-- A record of the prescribed length after (r) unlocated deletions. -/
def ObservedAfter (r : ℕ) (δ : ℝ) (L p : ℕ) (w : List Bool) : Prop :=
  w.length = L - r ∧ Attainable δ L p w

/-- Equality of the sets of records after (r) unlocated deletions. -/
def SameAfter (r : ℕ) (δ ε : ℝ) (L p : ℕ) : Prop :=
  ∀ w : List Bool, ObservedAfter r δ L p w ↔ ObservedAfter r ε L p w

/-- A collision between distinct intact classes on the calibrated interval. -/
def Merger (r L : ℕ) : Prop :=
  r ≤ L ∧ ∃ δ ε : ℝ, |δ| ≤ 1 / 10 ∧ |ε| ≤ 1 / 10 ∧
    SameAfter r δ ε L 4 ∧ SameAfter r δ ε L 8 ∧
    ¬ (SameWords δ ε L 4 ∧ SameWords δ ε L 8)

/-- A survivor record is an increasing choice of the original tick at each position. -/
theorem observedAfter_iff (hw : w.length = L - r) :
    ObservedAfter r δ L p w ↔
      ∃ (x : ℝ) (f : Fin (L - r) ↪o Fin L),
        ∀ i : Fin w.length, w.get i = signal (9 / 25) x δ p (f (i.cast hw)).val := by
  have hlen (x : ℝ) : (clockWord δ x L p).length = L := by simp [clockWord]
  simp only [ObservedAfter, hw, true_and, Attainable,
    List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine exists_congr fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    refine ⟨((Fin.castOrderIso hw.symm).toOrderEmbedding.trans f).trans
      (Fin.castOrderIso (hlen x)).toOrderEmbedding, ?_⟩
    intro i
    change w.get i = signal (9 / 25) x δ p (f i).val
    simpa [clockWord] using hf i
  rintro ⟨f, hf⟩
  refine ⟨((Fin.castOrderIso hw).toOrderEmbedding.trans f).trans
    (Fin.castOrderIso (hlen x).symm).toOrderEmbedding, ?_⟩
  intro i
  change w.get i = (clockWord δ x L p).get ((f (i.cast hw)).cast (hlen x).symm)
  rw [clockWord_get]
  exact hf i

private theorem extend_sublist {α : Type*} {u v : List α} (h : u <+ v) {n : ℕ}
    (hu : u.length ≤ n) (hv : n ≤ v.length) :
    ∃ w : List α, u <+ w ∧ w <+ v ∧ w.length = n := by
  induction h generalizing n with
  | slnil =>
      exact ⟨[], .slnil, .slnil, by simpa using (Nat.eq_zero_of_le_zero hv).symm⟩
  | @cons l l' a h ih =>
      by_cases hn : n ≤ l'.length
      · obtain ⟨w, h₁, h₂, h₃⟩ := ih hu hn
        exact ⟨w, h₁, h₂.cons a, h₃⟩
      exact ⟨a :: l', h.cons a, .refl _, by simp at hv ⊢; omega⟩
  | @cons_cons l l' a h ih =>
      simp only [List.length_cons] at hu hv
      obtain ⟨w, h₁, h₂, h₃⟩ := ih (n := n - 1) (by omega) (by omega)
      exact ⟨a :: w, h₁.cons_cons a, h₂.cons_cons a, by simp [h₃]; omega⟩

/-- An attainable partial record can be padded to a survivor record, whenever its
length is at most the number of survivors. -/
theorem attainable_iff_exists_observedAfter (hw : w.length ≤ L - r) :
    Attainable δ L p w ↔ ∃ v, ObservedAfter r δ L p v ∧ w <+ v := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨v, huv, hv, hlen⟩ := extend_sublist h hw (by simp [clockWord])
    exact ⟨v, ⟨hlen, x, hv⟩, huv⟩
  rintro ⟨v, ⟨_, x, hv⟩, huv⟩
  exact ⟨x, huv.trans hv⟩

/-- Equality of the full survivor sets implies equality on every partial test
that fits into a survivor record. -/
theorem SameAfter.test (h : SameAfter r δ ε L p) (hw : w.length ≤ L - r) :
    Attainable δ L p w ↔ Attainable ε L p w := by
  rw [attainable_iff_exists_observedAfter hw, attainable_iff_exists_observedAfter hw]
  exact exists_congr fun v ↦ and_congr (h v) Iff.rfl

/-- Further unlocated deletions preserve equality of the survivor sets. -/
theorem SameAfter.more {s : ℕ} (h : SameAfter r δ ε L p) (hrs : r ≤ s) :
    SameAfter s δ ε L p := by
  intro w
  apply and_congr_right
  intro hw
  exact h.test (by omega)

/-- Transferring an entire clock word transfers any choice of its surviving ticks. -/
theorem SameWords.sameAfter (h : SameWords δ ε L p) : SameAfter r δ ε L p := by
  have transfer {a b : ℝ} {w : List Bool} (hab : SameWords a b L p) (hw : Attainable a L p w) :
      Attainable b L p w := by
    obtain ⟨x, hx⟩ := hw
    obtain ⟨y, hy⟩ := (hab (signal (9 / 25) x a p)).mp ⟨x, fun _ _ ↦ rfl⟩
    have he : clockWord b y L p = clockWord a x L p := by
      unfold clockWord
      congr 1
      funext i
      exact hy i i.isLt
    exact ⟨y, he ▸ hx⟩
  intro u
  exact and_congr_right fun _ ↦ ⟨transfer h, transfer fun z ↦ (h z).symm⟩

/-- The finite table of intact words at a rational rate (a/(25b)). -/
def gridWords (L p a b : ℕ) : List (List Bool) :=
  (phases p b a L).map fun x ↦ List.ofFn fun i : Fin L ↦ row p b a x i

/-- The phase table decides whether a partial record is possible. -/
theorem attainable_iff_grid {a b : ℕ} (hp : 0 < p) (hb : 0 < b)
    (hr : 1 + δ / 8 = a / (25 * (b : ℝ))) :
    Attainable δ L p w ↔ ∃ v ∈ gridWords L p a b, w <+ v := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu, he⟩ := cover hp hb hr x L
    refine ⟨_, List.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
    convert hx using 1
    unfold clockWord
    congr 1
    funext i
    exact (he i i.isLt).symm
  rintro ⟨_, hv, hw⟩
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
  refine ⟨u / (50 * (b : ℝ)), ?_⟩
  convert hw using 1
  simp [clockWord, realize hp hb hr]

/-- The full finite survivor table at the same rational rate. -/
def gridSurvivors (r L p a b : ℕ) : List (List Bool) :=
  (gridWords L p a b).flatMap (List.sublistsLen (L - r))

/-- Membership in the finite table is equivalent to being an observed record. -/
theorem observedAfter_iff_grid {a b : ℕ} (hp : 0 < p) (hb : 0 < b)
    (hr : 1 + δ / 8 = a / (25 * (b : ℝ))) :
    ObservedAfter r δ L p w ↔ w ∈ gridSurvivors r L p a b := by
  simp only [ObservedAfter, attainable_iff_grid hp hb hr, gridSurvivors,
    List.mem_flatMap, List.mem_sublistsLen]
  aesop

end TDCSG.Smoothing.DriftBands

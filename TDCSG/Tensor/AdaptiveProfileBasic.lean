/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.StripLabelsCost

/-! # Adaptive queries of labelled flattening ranks -/

@[expose] public noncomputable section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.AdaptiveProfile

open StripLabels

variable {m q : ℕ} {z : Fin m × Site → ℂ}

/-- A deterministic query policy, with the most recent rank first. -/
abbrev Strategy (z : Fin m × Site → ℂ) := List ℕ → Admissible z

/-- The history after exactly the given number of reads. -/
def transcript (next : Strategy z) (w : Word m) : ℕ → List ℕ
  | 0 => []
  | q + 1 =>
    let history := transcript next w q
    profile z w (next history) :: history

@[simp] theorem transcript_length (next : Strategy z) (w : Word m) (q : ℕ) :
    (transcript next w q).length = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [transcript, ih]

/-- Agreement on the locations visited on one input suffices for the same adaptive history. -/
theorem transcript_eq_of_agree (next : Strategy z) {u v : Word m}
    (h : ∀ i < q, profile z u (next (transcript next u i)) =
      profile z v (next (transcript next u i))) :
    transcript next u q = transcript next v q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have he := ih (fun i hi ↦ h i (hi.trans (Nat.lt_succ_self q)))
    simp only [transcript, ← he, h q (Nat.lt_succ_self q)]

/-- A bounded adaptive policy identifies the profile when its terminal transcript determines it. -/
def Extracts (z : Fin m × Site → ℂ) (q : ℕ) : Prop :=
  ∃ next : Strategy z, ∀ u v, transcript next u q = transcript next v q →
    profile z u = profile z v

/-- A profile is identified precisely when a deterministic decoder can return it. -/
theorem extracts_iff_decoder :
    Extracts z q ↔ ∃ (next : Strategy z) (decode : List ℕ → Admissible z → ℕ),
      ∀ w, decode (transcript next w q) = profile z w := by
  classical
  constructor
  · rintro ⟨next, hnext⟩
    let decode (history : List ℕ) :=
      if h : ∃ w, transcript next w q = history then profile z h.choose else fun _ ↦ 0
    refine ⟨next, decode, fun w ↦ ?_⟩
    have h : ∃ v, transcript next v q = transcript next w q := ⟨w, rfl⟩
    dsimp only [decode]
    rw [dite_eq_left h]
    exact hnext _ _ h.choose_spec
  · rintro ⟨next, decode, hd⟩
    exact ⟨next, fun u v h ↦ (hd u).symm.trans ((congrArg decode h).trans (hd v))⟩

/-- A fixed query schedule is a policy using only the length of the transcript. -/
theorem of_fixed [Nonempty (Admissible z)] (h : StripLabels.Extracts z q) :
    Extracts z q := by
  obtain ⟨p, hp⟩ := h
  let next (history : List ℕ) : Admissible z :=
    if hi : history.length < q then p ⟨history.length, hi⟩ else Classical.choice inferInstance
  have hagree (u v : Word m) (n : ℕ) (h : transcript next u n = transcript next v n) :
      ∀ i : Fin q, i.val < n → profile z u (p i) = profile z v (p i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i hi
      have he := List.cons.inj h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | hie
      · exact ih he.2 i hil
      · have hn : n < q := hie ▸ i.isLt
        have hni : (⟨n, hn⟩ : Fin q) = i := Fin.ext hie.symm
        simpa [next, hn, hni] using he.1
  exact ⟨next, fun u v h ↦ hp u v fun i ↦ hagree u v q h i i.isLt⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.AdaptiveProfile

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.OrigamiPack
public import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord

/-!
# Finite word realizations on a single rotation section

Every irrational rotation implemented by finitely many legal words realizes
all finite square gluings at the same radius. For fixed degree we can share
the section, speed and finite word set across all gluing permutations.
-/

@[expose] public section

open Set TDCSG.Family TDCSG.CriticalRadius.IntervalWalk

namespace TDCSG.Suspension.Origami

variable {d : ℕ} (O : Origami d)

/-- The selected return is a disk action on an injectively labelled section. -/
def Realized (n : ℕ) (r s : ℝ) : Prop :=
  ∃ (P : State d → ℂ) (W : Set (List Letter)), Function.Injective P ∧ W.Finite ∧
    ∀ p, ∃ w ∈ W, WordValid n r w (P p) (P p) ∧ applyWord n r w (P p) = P (O.step s p)

variable {P : ℝ → ℂ} {τ r : ℝ} {n : ℕ} {W : Set (List Letter)}

private theorem bounded_words (hW : W.Finite)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, ∃ w ∈ W,
      WordValid n r w (P t) (P t) ∧ applyWord n r w (P t) = P (Int.fract (t + τ))) (B : ℕ) :
    ∃ V : Set (List Letter), V.Finite ∧ ∀ b ≤ B, ∀ t ∈ Ico (0 : ℝ) 1, ∃ w ∈ V,
      WordValid n r w (P t) (P t) ∧ globalWord n w (P t) = P (Int.fract (t + b * τ)) := by
  induction B with
  | zero =>
    refine ⟨{[]}, finite_singleton _, fun b hb t ht ↦ ⟨[], rfl, trivial, ?_⟩⟩
    simp [Nat.eq_zero_of_le_zero hb, globalWord, Int.fract_eq_self.mpr ht]
  | succ B ih =>
    obtain ⟨V, hV, hv⟩ := ih
    refine ⟨V ∪ image2 (· ++ ·) W V, hV.union (hW.image2 _ hV), ?_⟩
    intro b hb t ht
    cases b with
    | zero =>
      obtain ⟨w, hw, he⟩ := hv 0 (Nat.zero_le _) t ht
      exact ⟨w, Or.inl hw, he⟩
    | succ b =>
      obtain ⟨u, hu, huv, hue⟩ := h t ht
      rw [applyWord_eq_globalWord_of_valid huv] at hue
      obtain ⟨v, hv, hvv, hve⟩ := hv b (Nat.le_of_succ_le_succ hb) (Int.fract (t + τ))
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      refine ⟨u ++ v, Or.inr ⟨u, hu, v, hv, rfl⟩, ?_, ?_⟩
      · rw [wordValid_append_iff, hue]
        exact ⟨huv, hvv⟩
      · rw [globalWord_append, hue, hve, Int.fract_fract_add, Nat.cast_succ, add_mul, one_mul,
          add_comm ((b : ℝ) * τ), add_assoc]

/-- Shared geometric data and a single finite word set suffice at each degree. -/
theorem realize_uniform (d : ℕ) (hP : InjOn P (Ico 0 1)) (hτ : Irrational τ) (hW : W.Finite)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, ∃ w ∈ W,
      WordValid n r w (P t) (P t) ∧ applyWord n r w (P t) = P (Int.fract (t + τ))) :
    ∃ (L s : ℝ) (V : Set (List Letter)), L ∈ Ioo 0 (1 / (d + 1 : ℝ)) ∧
      Irrational s ∧ s ∈ Ioo 0 1 ∧ Function.Injective (P ∘ pack (d := d) L) ∧ V.Finite ∧
      ∀ (O : Origami d) (p : State d), ∃ w ∈ V,
        WordValid n r w (P (pack L p)) (P (pack L p)) ∧
        applyWord n r w (P (pack L p)) = P (pack L (O.step s p)) := by
  obtain ⟨L, s, B, hL, hi, hs, he⟩ := pack_rotation d hτ
  obtain ⟨V, hV, hv⟩ := bounded_words hW h B
  refine ⟨L, s, V, hL, hi, hs, ?_, hV, ?_⟩
  · intro p q hp
    exact pack_injective hL.1 (hP (pack_mem hL p) (pack_mem hL q) hp)
  · intro O p
    obtain ⟨b, hb, he'⟩ := he O p
    obtain ⟨w, hw, hwv, hwe⟩ := hv b hb.2 _ (pack_mem hL p)
    exact ⟨w, hw, hwv, by rw [applyWord_eq_globalWord_of_valid hwv, hwe, he']⟩

theorem realize (hP : InjOn P (Ico 0 1)) (hτ : Irrational τ) (hW : W.Finite)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, ∃ w ∈ W,
      WordValid n r w (P t) (P t) ∧ applyWord n r w (P t) = P (Int.fract (t + τ))) :
    ∃ s : ℝ, Irrational s ∧ s ∈ Ioo 0 1 ∧ O.Realized n r s := by
  obtain ⟨L, s, V, _, hi, hs, hinj, hV, hv⟩ := realize_uniform d hP hτ hW h
  exact ⟨s, hi, hs, P ∘ pack L, V, hinj, hV, hv O⟩

end TDCSG.Suspension.Origami
end

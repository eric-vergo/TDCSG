/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianPlacement
import Mathlib.Data.Set.Finite.List

/-!
# Choosing among finitely many pairs of words

One realized track suffices to get an optimum for the menu. No translation
or slope hypothesis on the other entries is needed.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Set Metric

variable {n : ℕ} {a : ℝ} {M : Set (Bool → List Letter)}

theorem Tracks.nonneg {r : ℝ} {w : Bool → List Letter} {s : ℕ → Bool} {z : ℕ → ℂ}
    (H : Tracks n r w s z) : 0 ≤ r := by
  by_contra h
  apply H.2.2
  apply (finite_singleton (z 0)).subset
  rintro _ ⟨i, rfl⟩
  induction i with
  | zero => exact mem_singleton _
  | succ i ih =>
    have hv := H.1 i
    rw [H.2.1]
    cases e : w (s i) with
    | nil => exact ih
    | cons l u =>
      rw [e] at hv
      exact (h (nonneg_of_mem_closedBall hv.1)).elim

/-- One pair from a finite menu attains the minimum for every phase.
The menu may include pairs that never support any infinite track. -/
theorem minimum_menu (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (hf : M.Finite) (hne : ∃ x r, ∃ w ∈ M, ∃ z, Tracks n r w (bit a x) z) :
    ∃ w ∈ M, ∃ R : ℝ, IsAlgebraic ℚ R ∧ (R : ℂ) ^ 2 ∈ cyclotomicField n ∧
      (∀ x, ∃ z, Tracks n R w (bit a x) z) ∧
      ∀ x r, R ≤ r ↔ ∃ v ∈ M, ∃ z, Tracks n r v (bit a x) z := by
  let S := {w ∈ M | ∃ x r z, Tracks n r w (bit a x) z}
  have hs : S.Nonempty := by
    obtain ⟨x, r, w, hw, z, H⟩ := hne
    exact ⟨w, hw, x, r, z, H⟩
  have costs (w) (hw : w ∈ S) : ∃ R : ℝ, IsAlgebraic ℚ R ∧
      (R : ℂ) ^ 2 ∈ cyclotomicField n ∧ ∀ x r, R ≤ r ↔ ∃ z, Tracks n r w (bit a x) z := by
    obtain ⟨x, r, z, H⟩ := hw.2
    obtain ⟨_, d, hd, he, _⟩ := (tracks_iff_selectedCost hn ha hp ho H.nonneg w z).mp H
    obtain ⟨c, _, R, hR, hsq, eq, _, H'⟩ := minimum_tracks hn ha hp ho hd he
    have hr : 0 ≤ R := by
      rw [← eq]
      exact le_max_of_le_left (le_max_of_le_left (Continuation.wordCost_nonneg _ _ _))
    exact ⟨R, hR, hsq, fun y t ↦ ⟨fun ht ↦ (H' y t (hr.trans ht)).mp ht,
      fun ⟨u, hu⟩ ↦ (H' y t hu.nonneg).mpr ⟨u, hu⟩⟩⟩
  choose! R hR hsq h using costs
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image S R (hf.subset fun _ h ↦ h.1) hs
  refine ⟨w, hw.1, R w, hR w hw, hsq w hw, fun x ↦ (h w hw x _).mp le_rfl,
    fun x r ↦ ⟨fun hr ↦ ⟨w, hw.1, (h w hw x r).mp hr⟩, ?_⟩⟩
  rintro ⟨v, hv, z, hz⟩
  have hvs : v ∈ S := ⟨hv, x, r, z, hz⟩
  exact (hmin v hvs).trans ((h v hvs x r).mpr ⟨z, hz⟩)

/-- The displacement ratio gives at most one irrational mechanical slope per pair. -/
theorem finite_menu_slopes (hn : n ≠ 0) (hf : M.Finite) :
    {t : ℝ | Irrational t ∧ 0 < t ∧ t < 1 ∧
      ∃ x r, ∃ w ∈ M, ∃ z, Tracks n r w (bit t x) z}.Finite := by
  let d (w : Bool → List Letter) (b) := globalWord n (w b) 0
  apply (hf.image fun w ↦ (d w false / (d w false - d w true)).re).subset
  rintro t ⟨ht, hp, ho, x, r, w, hw, z, H⟩
  obtain ⟨_, h, hh, he, _⟩ := (tracks_iff_selectedCost hn ht hp ho H.nonneg w z).mp H
  refine ⟨w, hw, ?_⟩
  dsimp only [d]
  rw [(placement_offsets he).1, he]
  simp [Complex.real_smul, hh]

theorem finite_word_pairs (L : ℕ) :
    {w : Bool → List Letter | ∀ b, (w b).length ≤ L}.Finite := by
  let : Finite Letter := Set.finite_univ_iff.mp (by
    refine (finite_singleton Letter.bInv |>.insert Letter.b |>.insert Letter.aInv
      |>.insert Letter.a).subset ?_
    rintro (_ | _ | _ | _) _ <;> simp)
  exact (Set.Finite.pi (fun _ : Bool ↦ List.finite_length_le Letter L)).subset
    fun _ hw ↦ mem_pi.mpr fun b _ ↦ hw b

/-- A length budget counts each signed letter in either chronological list.
Feasibility at some phase and radius is an explicit hypothesis. -/
theorem minimum_length_budget (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a)
    (ho : a < 1) (L : ℕ)
    (hne : ∃ x r, ∃ w : Bool → List Letter, (∀ b, (w b).length ≤ L) ∧
      ∃ z, Tracks n r w (bit a x) z) :
    ∃ w : Bool → List Letter, (∀ b, (w b).length ≤ L) ∧
      ∃ R : ℝ, IsAlgebraic ℚ R ∧ (R : ℂ) ^ 2 ∈ cyclotomicField n ∧
      (∀ x, ∃ z, Tracks n R w (bit a x) z) ∧
      ∀ x r, R ≤ r ↔ ∃ v : Bool → List Letter, (∀ b, (v b).length ≤ L) ∧
        ∃ z, Tracks n r v (bit a x) z :=
  minimum_menu hn ha hp ho (finite_word_pairs L) hne

end TDCSG.CriticalRadius.Sturmian

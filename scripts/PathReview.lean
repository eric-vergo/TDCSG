/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Independent tests of cubic placements and observations on the logistic rim
-/

namespace TDCSG.PathReview

open Set

section Cubic

open CriticalRadius.Sturmian CriticalRadius.Sturmian.CubicItinerary
open Physics.SpinMask Walls.MixedSpelling Submodule Scale CubicRank Family

variable {a r s δ : ℝ} {n : ℕ} {p v : ℂ} {w : Bool × Bool → Word}

/-- One placement already forces a cubic line at the original seed and radius. -/
theorem line_at_base (hn : 3 ≤ n) (hd : n.totient = 6) (ha : Irrational a)
    (hi : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ CriticalRadius.cyclotomicField n)
    (hw : Placed n n s p v a w) (hv : ‖v‖ ≤ δ) : Line n (space n s p δ) := by
  have hn₀ : n ≠ 0 := by omega
  have mem (b : Bool × Bool) (hb : |step a b| ≤ 1) : step a b • v ∈ space n s p δ := by
    apply subset_span
    rw [mem_shifts_iff hn₀]
    refine ⟨?_, 1, 0, .one, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hv
    obtain ⟨u, hu, hu'⟩ := expand_mixed (Nat.lcm_ne_zero hn₀ hn₀) (w b)
    rw [Nat.lcm_self] at hu hu'
    have he : p + step a b • v ∈ frameEndpoints n s p 1 := by
      refine ⟨u, (hu' s p).mpr ?_, fun z ↦ by rw [hu, hw.shift]; ring⟩
      simpa using hw.active b 0 ⟨le_rfl, zero_le_one⟩
    simpa using (mem_frameEndpoints_iff_reachableFrame hn₀).mp he
  have h₁ : a • v ∈ space n s p δ :=
    mem (false, false) (by change |a| ≤ 1; rw [abs_of_pos hi.1]; exact hi.2.le)
  have h₂ : (a - 1) • v ∈ space n s p δ :=
    mem (false, true) (by change |a - 1| ≤ 1; rw [abs_le]; constructor <;> linarith [hi.1, hi.2])
  have h₃ : (a ^ 2) • v ∈ space n s p δ :=
    mem (true, false) (by
      change |a ^ 2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg a)]
      exact pow_le_one₀ hi.1.le hi.2.le)
  apply (hasTriple_iff_line hn hd ha hk).mp
  rw [sub_smul, one_smul] at h₂
  rw [pow_two, mul_smul] at h₃
  exact ⟨v, by simpa using sub_mem h₁ h₂, hw.ne, h₁, h₃⟩

/-- One fixed slope with scale bounded by the enlargement suffices at the same base. -/
theorem fixed_base_iff (hn : 3 ≤ n) (hd : n.totient = 6) (ha : Irrational a)
    (hi : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ CriticalRadius.cyclotomicField n) :
    Common n r p ↔
      ∀ ε > (0 : ℝ), ∃ v w, ‖v‖ < ε ∧ Placed n n (r + ε) p v a w := by
  refine ⟨fun h ε hε ↦ h a ha hi hk _ (lt_add_of_pos_right r hε) ε hε, fun h ↦ ?_⟩
  apply common_of_lines hn hd
  intro ε hε
  obtain ⟨v, w, hv, hw⟩ := h ε hε
  exact line_at_base hn hd ha hi hk hw hv.le

/-- On the actual sevenfold trajectory one can return every mark to zero by active
words. No finite menu can even place infinitely many marks on one rational plane. -/
theorem return_menu (hs : 1.623576155884372 < s) (hδ : 0 < δ) :
    ∃ v w, ‖v‖ < δ ∧ Placed 7 7 s 0 v alpha w ∧
      ∃ u : ℕ → Word, (∀ i, Active 7 7 s (u i) (mark alpha 0 v i) ∧
        point 7 7 (u i) (mark alpha 0 v i) = 0) ∧ (range u).Infinite ∧
      ∀ U : Set Word, U.Finite → ∀ y d e : ℂ,
        {i | ∃ t ∈ U, point 7 7 t (mark alpha 0 v i) - y ∈ span ℚ ({d, e} : Set ℂ)}.Finite := by
  obtain ⟨v, w, hv, hw⟩ := seven_alpha hs hδ
  have ret (i : ℕ) :
      ∃ t, Active 7 7 s t (mark alpha 0 v i) ∧ point 7 7 t (mark alpha 0 v i) = 0 := by
    induction i with
    | zero => exact ⟨[], trivial, by simp [point, mark, lift]⟩
    | succ i ih =>
      obtain ⟨t, ht, he⟩ := ih
      have ha : Active 7 7 s (w (choice alpha i)) (mark alpha 0 v i) :=
        hw.active _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [hw.next]
      exact ⟨t ++ undo (w (choice alpha i)), Active.append (by simpa using ht) ha.reverse,
        by simpa using he⟩
  choose u hu using ret
  have fin (U : Set Word) (hU : U.Finite) (y d e : ℂ) :
      {i | ∃ t ∈ U, point 7 7 t (mark alpha 0 v i) - y ∈ span ℚ ({d, e} : Set ℂ)}.Finite := by
    refine (hU.biUnion fun t _ ↦ hw.rank.finite_hits 7 7 t y d e).subset ?_
    rintro i ⟨t, ht, hi⟩
    exact mem_iUnion₂.mpr ⟨t, ht, hi⟩
  refine ⟨v, w, hv, hw, u, hu, ?_, fin⟩
  intro hf
  apply Set.infinite_univ (fin _ hf 0 0 0 |>.subset ?_)
  intro i _
  exact ⟨u i, mem_range_self _, by simp [(hu i).2]⟩

end Cubic

section Rim

open Smoothing.Horseshoe Smoothing.Horseshoe.Rim

variable {h : ℝ} {n : ℕ}

/-- A binary past injects into the layer. The last incoming bit can separate two sites
at time zero, although their full forward tails stay quadratically close. -/
theorem binary_pasts (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) :
    ∃ f : (ℕ → Bool) → ℂ, Function.Injective f ∧ range f ⊆ layer h ∧
      ∀ b c, (b 0 ≠ c 0 → h / 4 ≤ dist (f b) (f c)) ∧
        ∀ i : ℕ, (b 0 = c 0 ∨ 0 < i) →
          dist ((word 1 n h)^[i] (f b)) ((word 1 n h)^[i] (f c)) ≤ 134 * h ^ 2 := by
  let r (b : ℕ → Bool) (j : ℤ) := if j < 0 then b (-j - 1).toNat else false
  let p (b : ℕ → Bool) : Itinerary := ⟨_, legal_stripPath (s := 1) (by norm_num) (r b)⟩
  have hm (b : ℕ → Bool) (j : ℤ) : mark (p b) j = some (!(r b j)) := by
    cases he : r b j <;> norm_num [mark, p, stripPath, winding, he]
  obtain ⟨e, he⟩ := conjugacy hh hs
  choose z hz hr hez using fun b ↦ (he (p b)).1
  refine ⟨fun b ↦ (e (p b)).val, ?_, range_subset_iff.mpr fun b ↦ (e (p b)).property, ?_⟩
  · intro b c hbc
    have hp : p b = p c := e.injective (Subtype.ext hbc)
    funext i
    have hmark := congrArg (fun q ↦ mark q (-(i : ℤ) - 1)) hp
    have hi : -(i : ℤ) - 1 < 0 := by omega
    have ht : (-(-(i : ℤ) - 1) - 1).toNat = i := by omega
    simp only [hm, r, ite_eq_left hi, ht] at hmark
    simpa using hmark
  intro b c
  dsimp only
  rw [← hez, ← hez]
  constructor
  · intro hbc
    by_contra! hd
    have hmark := (read_of_dist_lt hh hs (hz b) (hz c) (hr b) (hr c) 0 hd).2.1
    exact hbc (by simpa [hm, r] using hmark)
  intro i hi
  rw [word_eq_cycle hn, cycle_iterate, (hz b).iterate, (hz c).iterate]
  apply dist_same_read hh hs (hz b) (hz c) (hr b) (hr c) _ rfl
  · by_cases h₀ : i = 0
    · subst i
      simp [hm, r, hi.resolve_right (by omega)]
    · simp only [hm, r, ite_eq_right (show ¬ (↑(2 * i) : ℤ) - 1 < 0 by omega)]
  · simp only [hm, r, ite_eq_right (show ¬ (↑(2 * i) : ℤ) < 0 by omega)]

/-- Two nonempty resolution windows at a common width. With no observations the
fine count fails even at a tolerance in the fine window. -/
theorem windows :
    Resolution (1 / 2000) (1 / 16000) 7 1 18 ∧
      Resolution (1 / 2000) (7 / 10) 7 1 2 ∧
      ¬ Resolution (1 / 2000) (1 / 16000) 7 0 2 := by
  constructor
  · simpa using resolution_fine (h := 1 / 2000) (n := 7) (ε := 1 / 16000) (m := 1)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide)
  have hc := resolution_coarse (h := 1 / 2000) (n := 7) (ε := 7 / 10)
    (by norm_num) (by norm_num) (by decide) (by norm_num) le_rfl
  refine ⟨by simpa using hc 1, fun hf ↦ ?_⟩
  obtain ⟨A, hA, hs, hsep⟩ := hf.1.1
  have hle : 2 ≤ 2 ^ 0 := (hc 0).1.2 ⟨A, hA, hs, by
    intro x hx y hy hne
    obtain ⟨i, hi, -⟩ := hsep hx hy hne
    omega⟩
  omega

end Rim

end TDCSG.PathReview

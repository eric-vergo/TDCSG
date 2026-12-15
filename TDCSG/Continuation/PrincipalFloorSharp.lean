/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PrincipalFloorEnvelope

/-!
# Genuine principal ties approaching the dyadic threshold
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.PrincipalFloor

open ExceptionalReading Filter Topology

variable {x y : ℝ} {n m B : ℕ}

/-- For odd against even the order is strict up to and including the limiting zero. -/
theorem odd_even (hn : 0 < n) (hm : 0 < m) (ho : ¬2 ∣ n) (he : 2 ∣ m)
    (hx : x ∈ Set.Ioc (0 : ℝ) threshold) : principal m x < principal n x := by
  have h := envelope hn hm ho he ⟨hx.1, hx.2.trans_lt threshold_mem.2⟩
  rcases hx.2.eq_or_lt with rfl | hl
  · rw [threshold_eq, sub_self] at h
    exact sub_pos.mp h
  exact sub_pos.mp ((sub_pos.mpr (below ⟨hx.1, hl⟩)).trans h)

/-- Two principal characters at levels of opposite parity cannot tie through the threshold. -/
theorem different_parity (hn : 0 < n) (hm : 0 < m) (hp : ¬(2 ∣ n ↔ 2 ∣ m))
    (hx : x ∈ Set.Ioc (0 : ℝ) threshold) : principal n x ≠ principal m x := by
  by_cases ho : 2 ∣ n
  · exact (odd_even hm hn (fun he ↦ hp (iff_of_true ho he)) ho hx).ne
  have he : 2 ∣ m := by_contra fun h ↦ hp (iff_of_false ho h)
  exact (odd_even hn hm ho he hx).ne'

/-- The complete exceptional-weight predicate for one pair of principal rows. -/
def collision (n m : ℕ) (x : ℝ) : Prop :=
  0 < n ∧ 0 < m ∧ Inequivalent (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m) ∧
    x ∈ ties (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m)

theorem collision.algebraic (h : collision n m x) : IsAlgebraic ℚ x ∧ Irrational x := by
  let : NeZero n := ⟨h.1.ne'⟩
  let : NeZero m := ⟨h.2.1.ne'⟩
  exact algebraic_irrational h.2.2.1 h.2.2.2

/-- One strict comparison above the threshold certifies an actual interior tie. -/
theorem oddLevel_crossing (hy : y ∈ Set.Ioo threshold 1)
    (h : principal (oddLevel B) y < principal 2 y) :
    ∃ x ∈ Set.Ioo threshold y, collision (oddLevel B) 2 x := by
  have hl := odd_even (oddLevel_pos B) (by decide : 0 < 2) (oddLevel_odd B)
    (dvd_refl 2) ⟨threshold_mem.1, le_rfl⟩
  obtain ⟨x, hx, he⟩ := crossing (oddLevel_pos B) (by decide : 0 < 2)
    threshold_mem.1 hy.2 hy.1 (mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr h))
  refine ⟨x, hx, oddLevel_pos B, by decide, ?_, ⟨threshold_mem.1.trans hx.1,
    hx.2.trans hy.2⟩, he⟩
  exact inequivalent_of_ne (r := y) h.ne

/-- Every sufficiently long initial product of odd primes works for the same upper cutoff. -/
theorem eventually_crossing (hy : y ∈ Set.Ioo threshold 1) :
    ∀ᶠ B : ℕ in atTop, ∃ x ∈ Set.Ioo threshold y, collision (oddLevel B) 2 x := by
  have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨threshold_mem.1.trans hy.1, hy.2⟩
  have ht : dyadic y < principal 2 y := by rw [principal_two hy']; exact above hy
  filter_upwards [(tendsto_oddLevel hy').eventually (gt_mem_nhds ht)] with B hB
  exact oddLevel_crossing hy hB

/-- The infimum over any family containing this sequence, given a strict lower bound. -/
theorem isGLB_of_crossings {s : Set ℝ} (hs : ∀ x ∈ s, threshold < x)
    (h : ∀ B x, collision (oddLevel B) 2 x → x ∈ s) : IsGLB s threshold ∧ threshold ∉ s := by
  refine ⟨⟨fun x hx ↦ (hs x hx).le, ?_⟩, fun he ↦ (hs _ he).false⟩
  intro b hb
  by_contra! hlt
  obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hlt threshold_mem.2)
  obtain ⟨B, x, hx, hc⟩ := (eventually_crossing ⟨hy, (lt_min_iff.mp hy').2⟩).exists
  exact (hb (h B x hc)).not_gt (hx.2.trans (lt_min_iff.mp hy').1)

/-- Even with the second level fixed to two, the infimum is sharp and unattained. -/
theorem oddLevel_infimum :
    let s := {x | ∃ B, collision (oddLevel B) 2 x}
    IsGLB s threshold ∧ threshold ∉ s := by
  refine isGLB_of_crossings ?_ (fun B _ h ↦ ⟨B, h⟩)
  rintro x ⟨B, h⟩
  by_contra! hx
  exact (odd_even h.1 h.2.1 (oddLevel_odd B) (dvd_refl 2)
    ⟨h.2.2.2.1.1, hx⟩).ne' h.2.2.2.2

end TDCSG.Continuation.PrincipalFloor

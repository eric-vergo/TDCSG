/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MatchingCodeVariance

/-!
# Five ordered slots cannot pass the projected qubit tests
-/

@[expose] public section

noncomputable section

namespace TDCSG.MatchingCode.Five

variable {α : Type*} {V : Code α}

local macro "perm5" p:term:max : term =>
  `(order $p (by unfold Function.Injective; decide +kernel))

private theorem cycle_zero (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c d e : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : test V σ a b c d e = test V σ b c a d e)
    (h₂ : test V σ a b c d e = test V σ c a b d e) :
    test V σ a b c d e = 0 := by
  have hc := h.cycle (σ.trans (perm5 ![2, 3, 4, 0, 1])) d e a b c hab hac hbc
  simp only [reindex, Matrix.cons_val, ← h₁, ← h₂] at hc
  funext i
  have he := congrFun hc i
  simp only [Pi.add_apply, Pi.zero_apply] at he ⊢
  linear_combination he / 3

private theorem swap (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    test V σ a b c d d = test V σ b a c d d := by
  have h₁ := h.double σ a b c d d hab hac had hbc hbd hcd
  have h₂ := h.double (σ.trans (perm5 ![0, 1, 4, 2, 3])) b a c d d
    (Ne.symm hab) hbc hbd hac had hcd
  have h₃ := h.double (σ.trans (perm5 ![0, 1, 2, 4, 3])) a b d c d
    hab had hac hbd hbc (Ne.symm hcd)
  simp only [reindex, Matrix.cons_val] at h₂ h₃
  exact h₁.trans (h₂.trans h₃)

theorem Tests.one_pair (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    test V σ a b c d d = 0 := by
  have h₁ := swap h σ a b c d hab hac had hbc hbd hcd
  have h₂ := swap h (σ.trans (perm5 ![2, 0, 1, 3, 4])) a c b d
    hac hab had (Ne.symm hbc) hcd hbd
  have h₃ := swap h (σ.trans (perm5 ![0, 2, 1, 3, 4])) b c a d
    hbc (Ne.symm hab) hbd (Ne.symm hac) hcd had
  simp only [reindex, Matrix.cons_val] at h₂ h₃
  exact cycle_zero h σ a b c d d hab hac hbc (h₁.trans h₂) (h₁.trans h₃)

theorem Tests.injective (h : Tests V) (x : Fin 5 → α) (hx : Function.Injective x) :
    V x = 0 := by
  let σ := Equiv.refl (Fin 5)
  have h₁ := h.double (σ.trans (perm5 ![0, 1, 4, 2, 3])) (x 0) (x 1) (x 3) (x 4) (x 2)
    (by simp [hx.eq_iff]) (by simp [hx.eq_iff]) (by simp [hx.eq_iff])
    (by simp [hx.eq_iff]) (by simp [hx.eq_iff]) (by simp [hx.eq_iff])
  have h₂ := h.double (σ.trans (perm5 ![4, 0, 1, 2, 3])) (x 0) (x 2) (x 4) (x 3) (x 1)
    (by simp [hx.eq_iff]) (by simp [hx.eq_iff]) (by simp [hx.eq_iff])
    (by simp [hx.eq_iff]) (by simp [hx.eq_iff]) (by simp [hx.eq_iff])
  have h₃ := h.double (σ.trans (perm5 ![0, 4, 1, 2, 3])) (x 1) (x 2) (x 4) (x 3) (x 0)
    (by simp [hx.eq_iff]) (by simp [hx.eq_iff]) (by simp [hx.eq_iff])
    (by simp [hx.eq_iff]) (by simp [hx.eq_iff]) (by simp [hx.eq_iff])
  simp only [reindex, Matrix.cons_val] at h₁ h₂ h₃
  convert cycle_zero h σ (x 0) (x 1) (x 2) (x 3) (x 4)
    (by simp [hx.eq_iff]) (by simp [hx.eq_iff]) (by simp [hx.eq_iff])
    (h₁.trans h₂) (h₁.trans h₃) using 2
  unfold test
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem repeated (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c d : α) :
    test V σ a b c d d = 0 := by
  by_cases had : a = d
  · subst a
    have he := zero_of_rank_one (h.equal (σ.trans (perm5 ![2, 0, 1, 3, 4])) b c d)
    simpa only [reindex, Matrix.cons_val] using he
  by_cases hbd : b = d
  · subst b
    have he := zero_of_rank_one (h.equal (σ.trans (perm5 ![0, 2, 1, 3, 4])) a c d)
    simpa only [reindex, Matrix.cons_val] using he
  by_cases hcd : c = d
  · subst c
    exact zero_of_rank_one (h.equal σ a b d)
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      have he := zero_of_rank_one (h.equal (σ.trans (perm5 ![2, 3, 4, 0, 1])) d d a)
      simpa only [reindex, Matrix.cons_val] using he
    have he := h.two_pairs (σ.trans (perm5 ![0, 2, 4, 1, 3])) a d c had hac (Ne.symm hcd)
    simpa only [reindex, Matrix.cons_val] using he
  by_cases hac : a = c
  · subst c
    have he := h.two_pairs (σ.trans (perm5 ![0, 4, 2, 1, 3])) a d b had hab (Ne.symm hbd)
    simpa only [reindex, Matrix.cons_val] using he
  by_cases hbc : b = c
  · subst c
    have he := h.two_pairs (σ.trans (perm5 ![4, 0, 2, 1, 3])) b d a hbd (Ne.symm hab) (Ne.symm had)
    simpa only [reindex, Matrix.cons_val] using he
  exact h.one_pair σ a b c d hab hac had hbc hbd hcd

/-- No nonzero pair of columns can pass even the selected sectors of the two-loss tests. -/
theorem obstruction (α : Type*) : Obstruction α := by
  intro V h x
  by_cases hx : Function.Injective x
  · exact h.injective x hx
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i, j, he, hn⟩ := hx
  obtain ⟨π, hp⟩ := Equiv.Perm.exists_extending_pair
    (fun b : Bool ↦ if b then (3 : Fin 5) else 4) (fun b ↦ if b then i else j)
    (by unfold Function.Injective; decide +kernel)
    (by rintro (_ | _) (_ | _) <;> simp [hn, Ne.symm hn])
  have h' : x (π 3) = x (π 4) := by
    have h₁ : π 3 = i := hp true
    have h₂ : π 4 = j := hp false
    rw [h₁, h₂, he]
  have hv : ![x (π 0), x (π 1), x (π 2), x (π 3), x (π 3)] ∘ π.symm = x := by
    funext k
    obtain ⟨l, rfl⟩ := π.surjective k
    rw [Function.comp_apply, π.symm_apply_apply]
    fin_cases l <;> first | rfl | exact h'
  exact (congrArg V hv).symm.trans (repeated h π.symm _ _ _ _)

end TDCSG.MatchingCode.Five

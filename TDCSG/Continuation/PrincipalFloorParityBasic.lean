/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ExceptionalReading

/-!
# Removing common restrictions on a pair of principal readings

To compare two levels agreeing at a prime, one may first exclude all multiples
of that prime. Strict comparison on an initial interval survives this reduction
when the original readings are restored.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.PrincipalFloor

open ExceptionalReading Filter Topology

variable {q n m p : ℕ} {x : ℝ}

/-- The first positive index where the left level keeps a digit and the right drops it,
with agreement at all earlier positive indices. -/
structure First (n m p : ℕ) : Prop where
  prime : p.Prime
  left : p.Coprime n
  right : ¬p.Coprime m
  earlier : ∀ i, 0 < i → i < p → (Nat.Coprime i n ↔ Nat.Coprime i m)

private theorem exists_index (hi : Inequivalent (1 : DirichletCharacter ℂ n)
    (1 : DirichletCharacter ℂ m)) (hn : 0 < n) (hm : 0 < m) :
    ∃ i, 0 < i ∧ ¬(Nat.Coprime i n ↔ Nat.Coprime i m) := by
  by_contra! h
  apply hi
  left
  intro i
  have he : Nat.Coprime i n ↔ Nat.Coprime i m := by
    rcases i with _ | i
    · rw [Nat.coprime_zero_left, Nat.coprime_zero_left]
      have he := h (n * m) (Nat.mul_pos hn hm)
      rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left,
        Nat.coprime_self, Nat.coprime_self] at he
      constructor
      · rintro rfl
        exact (he.mp ⟨rfl, Nat.coprime_one_right _⟩).2
      · rintro rfl
        exact (he.mpr ⟨Nat.coprime_one_right _, rfl⟩).1
    exact h _ (Nat.succ_pos i)
  have hu : IsUnit (i : ZMod n) ↔ IsUnit (i : ZMod m) := by
    rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime, he]
  by_cases ht : IsUnit (i : ZMod n)
  · rw [MulChar.one_apply ht, MulChar.one_apply (hu.mp ht)]
  rw [(1 : DirichletCharacter ℂ n).map_nonunit ht,
    (1 : DirichletCharacter ℂ m).map_nonunit (mt hu.mpr ht)]

theorem first_index (hn : 0 < n) (hm : 0 < m) (hi : Inequivalent
    (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m)) :
    ∃ p, First n m p ∨ First m n p := by
  have he := exists_index hi hn hm
  let p := Nat.find he
  obtain ⟨hp, hd⟩ := Nat.find_spec he
  have ha (i : ℕ) (hi : 0 < i) (hl : i < p) : i.Coprime n ↔ i.Coprime m :=
    by_contra fun h ↦ Nat.find_min he hl ⟨hi, h⟩
  have hs {u v : ℕ} (h : p.Coprime u) (h' : ¬p.Coprime v)
      (ha' : ∀ i, 0 < i → i < p → (Nat.Coprime i u ↔ Nat.Coprime i v)) :
      First u v p := by
    obtain ⟨q, hq, hdq, hdv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h'
    have heq : q = p := (Nat.le_of_dvd hp hdq).eq_or_lt.resolve_right fun hl ↦
      hq.coprime_iff_not_dvd.mp ((ha' q hq.pos hl).mp (h.of_dvd_left hdq)) hdv
    exact ⟨heq ▸ hq, h, h', ha'⟩
  refine ⟨p, ?_⟩
  by_cases h : p.Coprime n
  · exact Or.inl (hs h (fun h' ↦ hd (iff_of_true h h')) ha)
  exact Or.inr (hs (by_contra fun h' ↦ hd (iff_of_false h h')) h
    (fun i hi hl ↦ (ha i hi hl).symm))

theorem First.restrict (h : First n m p) (hq : q.Prime) (hl : q < p) :
    First (q * n) (q * m) p where
  prime := h.prime
  left := ((Nat.coprime_primes h.prime hq).mpr hl.ne').mul_right h.left
  right := fun hc ↦ h.right (hc.of_dvd_right (dvd_mul_left m q))
  earlier i hi hip := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, h.earlier i hi hip]

/-- Removing the multiples of a new prime amounts to subtraction at a power of the weight. -/
theorem restrict_prime (hq : q.Prime) (hn : 0 < n) (hc : Nat.Coprime q n)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    principal (q * n) x = principal n x - principal n (x ^ q) := by
  let j (i : ℕ) := (q * (i + 1)).pred
  have hj (i : ℕ) : j i + 1 = q * (i + 1) :=
    Nat.succ_pred_eq_of_pos (Nat.mul_pos hq.pos (Nat.succ_pos i))
  have hinj : Function.Injective j := by
    intro i k he
    exact Nat.succ.inj (Nat.mul_left_cancel hq.pos (by rw [← hj, ← hj, he]))
  let f (i : ℕ) := if q ∣ i + 1 ∧ (i + 1).Coprime n then x ^ (i + 1) else 0
  have hz (i : ℕ) (hi : i ∉ Set.range j) : f i = 0 := by
    have hd : ¬q ∣ i + 1 := by
      rintro ⟨_ | k, hk⟩
      · simp at hk
      exact hi ⟨k, Nat.succ.inj ((hj k).trans hk.symm)⟩
    simp [f, hd]
  have ht : HasSum f (principal n (x ^ q)) := by
    apply (hinj.hasSum_iff hz).mp
    apply (hasSum_principal hn ⟨pow_pos hx.1 _, pow_lt_one₀ hx.1.le hx.2 hq.ne_zero⟩).congr_fun
    intro i
    simp only [Function.comp_apply, f, hj, dvd_mul_right, true_and, Nat.coprime_mul_iff_left,
      and_iff_right hc, pow_mul]
  apply (hasSum_principal (Nat.mul_pos hq.pos hn) hx).unique
  apply ((hasSum_principal hn hx).sub ht).congr_fun
  intro i
  have h : (i + 1).Coprime q ↔ ¬q ∣ i + 1 := Nat.coprime_comm.trans hq.coprime_iff_not_dvd
  by_cases hd : q ∣ i + 1 <;> simp [f, Nat.coprime_mul_iff_right, h, hd]

private theorem restrict_old (hq : q.Prime) (hn : 0 < n) (hd : q ∣ n)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : principal (q * n) x = principal n x := by
  apply (hasSum_principal (Nat.mul_pos hq.pos hn) hx).unique
  apply (hasSum_principal hn hx).congr_fun
  intro i
  simp only [Nat.coprime_mul_iff_right, and_iff_right_of_imp
    (fun h : (i + 1).Coprime n ↦ h.of_dvd_right hd)]

/-- If the levels agree at a prime, strict order with its multiples deleted
implies strict order without the deletion. -/
theorem unrestrict (hq : q.Prime) (hn : 0 < n) (hm : 0 < m) (hc : q.Coprime n ↔ q.Coprime m)
    (h : ∀ y ∈ Set.Ioc (0 : ℝ) (19 / 25), principal (q * m) y < principal (q * n) y)
    (hx : x ∈ Set.Ioc (0 : ℝ) (19 / 25)) : principal m x < principal n x := by
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
  by_cases ha : q.Coprime n
  case neg =>
    have he := h x hx
    rw [restrict_old hq hn (hq.dvd_iff_not_coprime.mpr ha) hx',
      restrict_old hq hm (hq.dvd_iff_not_coprime.mpr (mt hc.mpr ha)) hx'] at he
    exact he
  let y (k : ℕ) := x ^ (q ^ k : ℕ)
  have hy (k : ℕ) : y k ∈ Set.Ioc (0 : ℝ) (19 / 25) :=
    ⟨pow_pos hx.1 _, (pow_le_of_le_one hx.1.le hx'.2.le (pow_ne_zero k hq.ne_zero)).trans hx.2⟩
  have hy' (k : ℕ) : y k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(hy k).1, (hy k).2.trans_lt (by norm_num)⟩
  let d (k : ℕ) := principal n (y k) - principal m (y k)
  have hd : StrictAnti d := by
    refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    have ht := h (y k) (hy k)
    rw [restrict_prime hq hn ha (hy' k), restrict_prime hq hm (hc.mp ha) (hy' k)] at ht
    have he : y (k + 1) = y k ^ q := by simp only [y, pow_succ q, pow_mul]
    dsimp only [d]
    rw [he]
    linarith
  have ht : Tendsto y atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx'.2).comp
      (tendsto_pow_atTop_atTop_of_one_lt hq.one_lt)
  have hd' : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ y k / (1 - y k)) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · simpa [d, Real.norm_eq_abs] using
        tail_bound (R := 0) hn hm (hy' k) (fun i hi hi' ↦ by omega)
    · simpa only [zero_div] using! ht.div (ht.const_sub 1) (by norm_num)
  have h₁ : 0 ≤ d 1 := le_of_tendsto hd'
    ((eventually_ge_atTop 1).mono fun _ hk ↦ hd.antitone hk)
  simpa [d, y] using sub_pos.mp (h₁.trans_lt (hd (by decide : 0 < 1)))

end TDCSG.Continuation.PrincipalFloor

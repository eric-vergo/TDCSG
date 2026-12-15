/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.CyclicSensor
public import TDCSG.Physics.SpinMaskGeometry

/-!
# Common words for directed cyclic sensors on tangent closed disks
-/

@[expose] public section

open Equiv Metric TDCSG.Continuation.CyclicSensor TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SensorBlocks

noncomputable section

variable {p M : ℕ} [NeZero p]

/-- The original directed register on the rim of the left disk. -/
def tick (i : ZMod p) : ℂ := leftCenter + ZMod.stdAddChar i

/-- One word transports every chosen mark to its multiplied site. -/
def Carries (D : Detector (ZMod p)ˣ M) (g : (ZMod p)ˣ) (w : Word) : Prop :=
  ∀ B, (eval p 2 1 w).1 (tick (D.mark B : ZMod p)) = tick (↑(g * D.mark B) : ZMod p)

theorem tick_injective : Function.Injective (tick : ZMod p → ℂ) :=
  fun _ _ h ↦ ZMod.injective_stdAddChar (add_left_cancel h)

@[simp] theorem tick_zero : tick (0 : ZMod p) = 0 := by simp [tick, leftCenter]

/-- Change angular registration while keeping the same stride and the same disk word. -/
def site (u : Circle) (i : ZMod p) : ℂ := leftCenter + u.val * ZMod.stdAddChar i

private theorem left (u : Circle) (i : ZMod p) (k : ℤ) :
    (diskPerm p leftCenter 1 ^ k) (site u i) = site u (i - (k : ZMod p)) := by
  have hk : 0 ≤ k % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne p)
  have hm : site u i ∈ closedBall leftCenter 1 := by
    simp [mem_closedBall, dist_eq_norm, site, ZMod.stdAddChar_apply]
  rw [zpow_eq_zpow_emod' _ (diskPerm_pow_order (NeZero.ne p) _ _),
    ← Int.toNat_of_nonneg hk, zpow_natCast, diskPerm_pow_apply_of_mem hm]
  have ha : Complex.exp (-(2 * Real.pi * Complex.I / p)) ^ (k % (p : ℤ)).toNat =
      ZMod.stdAddChar (-k : ZMod p) := by
    conv_rhs =>
      rw [← ZMod.intCast_mod k p, ← Int.toNat_of_nonneg hk, ← Int.cast_neg,
        ZMod.stdAddChar_coe]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [ha, site, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

private theorem right {z : ℂ} (hl : dist z leftCenter = 1) (hz : z ≠ 0) (k : ℤ) :
    (diskPerm 2 rightCenter 1 ^ k) z = z := by
  refine Perm.zpow_apply_eq_self_of_apply_eq_self (diskRotation_of_notMem ?_) _
  intro hm
  have hs := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hm) 2
  have ht := congrArg (· ^ 2) hl
  simp only [leftCenter, rightCenter, dist_eq_norm, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_neg,
    map_neg, map_one, mul_neg, mul_one, Complex.neg_re] at ht hs
  exact hz (Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg z]))

private theorem left_tick (i : ZMod p) (k : ℤ) :
    (diskPerm p leftCenter 1 ^ k) (tick i) = tick (i - (k : ZMod p)) := by
  simpa [site, tick] using left 1 i k

private theorem right_tick {i : ZMod p} (hi : i ≠ 0) (k : ℤ) :
    (diskPerm 2 rightCenter 1 ^ k) (tick i) = tick i :=
  right (by simp [tick, dist_eq_norm, ZMod.stdAddChar_apply])
    (fun h ↦ hi (tick_injective (h.trans tick_zero.symm))) k

private theorem park : diskPerm 2 rightCenter 1 0 = 2 := by
  rw [diskPerm_apply, diskRotation_of_mem (by simp [mem_closedBall, rightCenter]), rotation]
  norm_num [rightCenter, show -(2 * Real.pi * Complex.I / (2 : ℂ)) =
    -(Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]

omit [NeZero p] in
private theorem hold (k : ℤ) : (diskPerm p leftCenter 1 ^ k) 2 = 2 := by
  refine Perm.zpow_apply_eq_self_of_apply_eq_self (diskRotation_of_notMem ?_) _
  norm_num [mem_closedBall, dist_eq_norm, leftCenter,
    show (2 : ℂ) - -1 = 3 by norm_num]

private theorem release : diskPerm 2 rightCenter 1 2 = 0 := by
  conv_lhs => arg 2; rw [← park]
  rw [← Perm.mul_apply, ← pow_two, diskPerm_pow_order (by decide), Perm.one_apply]

/-- Send `a,b` to `c,d`. Move `a` to the contact and park it at two while adjusting
the distance in ticks to the other mark. The rightmost block acts first. -/
def pair (a b c d : ZMod p) : Word :=
  [(false, -c.val), (true, 1), (false, ((b - a) - (d - c)).val), (true, 1), (false, a.val)]

theorem pair_spec (a b c d : ZMod p) (hab : b ≠ a) (hcd : d ≠ c) :
    (eval p 2 1 (pair a b c d)).1 (tick a) = tick c ∧
    (eval p 2 1 (pair a b c d)).1 (tick b) = tick d := by
  simp only [pair, eval, Prod.fst_mul, gate_zpow_fst zero_le_one, center, Bool.false_eq_true,
    ↓reduceIte, Perm.mul_apply, Prod.fst_one, Perm.one_apply, left_tick,
    Int.cast_natCast, ZMod.natCast_zmod_val, sub_self, tick_zero]
  constructor
  · rw [zpow_one, park, hold, release, ← tick_zero (p := p), left_tick]
    simp
  · rw [right_tick (sub_ne_zero.mpr hab), left_tick, Int.cast_natCast, ZMod.natCast_zmod_val,
      sub_sub_cancel, right_tick (sub_ne_zero.mpr hcd), left_tick]
    simp

omit [NeZero p] in
private theorem marks (D : Detector (ZMod p)ˣ M) (h : D.deck.index = 2) :
    ∃ A B, (D.mark B : ZMod p) ≠ D.mark A ∧ ∀ C, C = A ∨ C = B := by
  obtain ⟨A, B, hn, hu⟩ := Nat.card_eq_two_iff.mp h
  refine ⟨A, B, fun he ↦ hn ?_, fun C ↦ ?_⟩
  · simpa only [D.mark_spec] using
      congrArg (QuotientGroup.mk' D.deck) (Units.ext he).symm
  · exact show C ∈ ({A, B} : Set _) from hu.symm ▸ Set.mem_univ C

/-- Two comparisons per acquisition, with arbitrary representatives in the two fibres. -/
theorem acquire (D : Detector (ZMod p)ˣ M) (h : D.deck.index = 2) (g : (ZMod p)ˣ) :
    ∃ w : Word, w.length = 5 ∧ Carries D g w := by
  obtain ⟨A, B, hn, hu⟩ := marks D h
  have hn' : (↑(g * D.mark B) : ZMod p) ≠ ↑(g * D.mark A) :=
    fun he ↦ hn (congrArg Units.val (mul_left_cancel (Units.ext he)))
  have hw := pair_spec _ _ _ _ hn hn'
  refine ⟨pair (p := p) ↑(D.mark A) ↑(D.mark B) ↑(g * D.mark A) ↑(g * D.mark B),
    rfl, fun C ↦ ?_⟩
  rcases hu C with rfl | rfl
  · exact hw.1
  · exact hw.2

/-- Additive advance if the right generator is suppressed. -/
def advance : Word → ZMod p
  | [] => 0
  | (true, _) :: w => advance w
  | (false, k) :: w => advance w - (k : ZMod p)

private theorem half (k : ℤ) :
    (diskPerm 2 rightCenter 1 ^ k) = 1 ∨
      (diskPerm 2 rightCenter 1 ^ k) = diskPerm 2 rightCenter 1 := by
  rw [zpow_eq_zpow_emod' _ (diskPerm_pow_order (by decide : 2 ≠ 0) _ _)]
  have h : k % (↑(2 : ℕ) : ℤ) = 0 ∨ k % (↑(2 : ℕ) : ℤ) = 1 := by omega
  rcases h with h | h <;> rw [h] <;> simp

-- Track the minimal cost of arriving at contact, parking, drifting while parked,
-- returning with an error, and leaving contact with an error.
private def State (n : ℕ) (x : ZMod p) (z : ℂ) : Prop :=
  (∃ i, z = tick (p := p) i ∧ (i = 0 → 1 ≤ n) ∧
    (i ≠ x → 4 ≤ n) ∧ (i ≠ x → i ≠ 0 → 5 ≤ n)) ∨
  (z = 2 ∧ 2 ≤ n ∧ (x ≠ 0 → 3 ≤ n))

private theorem state (a : ZMod p) (ha : a ≠ 0) (w : Word) :
    State w.length (a + advance w) ((eval p 2 1 w).1 (tick a)) := by
  induction w with
  | nil => exact .inl ⟨a, rfl, by simp [ha], by simp [advance], by simp [advance]⟩
  | cons b w ih =>
    obtain ⟨b, k⟩ := b
    cases b <;> simp only [List.length_cons, eval, Prod.fst_mul, Perm.mul_apply,
      gate_zpow_fst zero_le_one, center, Bool.false_eq_true, ↓reduceIte, advance]
    · rcases ih with ⟨i, he, _, hd, _⟩ | ⟨he, hn, _⟩
      · rw [he, left_tick, ← add_sub_assoc]
        refine .inl ⟨_, rfl, by omega, ?_, ?_⟩
        · intro h
          have := hd (fun hi ↦ h (congrArg (· - (k : ZMod p)) hi))
          omega
        · intro h _
          exact Nat.succ_le_succ (hd (fun hi ↦ h (congrArg (· - (k : ZMod p)) hi)))
      · rw [he, hold]
        exact .inr ⟨rfl, by omega, fun _ ↦ by omega⟩
    · rcases ih with ⟨i, he, hz, hd, hn⟩ | ⟨he, hn, hd⟩
      · rw [he]
        by_cases hi : i = 0
        · subst i
          rcases half k with h | h
          · rw [h, Perm.one_apply]
            exact .inl ⟨0, rfl, by omega, fun h ↦ Nat.le_succ_of_le (hd h), by simp⟩
          · rw [h, tick_zero, park]
            refine .inr ⟨rfl, Nat.succ_le_succ (hz rfl), fun hx ↦ ?_⟩
            have := hd (Ne.symm hx)
            omega
        · rw [right_tick hi]
          exact .inl ⟨i, rfl, by omega, fun h ↦ Nat.le_succ_of_le (hd h),
            fun h h' ↦ Nat.le_succ_of_le (hn h h')⟩
      · rw [he]
        rcases half k with h | h
        · rw [h, Perm.one_apply]
          exact .inr ⟨rfl, by omega, fun _ ↦ by omega⟩
        · rw [h, release]
          exact .inl ⟨0, tick_zero.symm, by omega, fun hx ↦
            Nat.succ_le_succ (hd (Ne.symm hx)), by simp⟩

private theorem short {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {w : Word}
    (hw : w.length < 5) (he : (eval p 2 1 w).1 (tick a) = tick b) :
    b = a + advance w := by
  rcases state a ha w with ⟨i, hi, _, _, hn⟩ | ⟨hi, _, _⟩
  · have := tick_injective (hi.symm.trans he)
    subst i
    exact by_contra fun h ↦ hw.not_ge (hn h hb)
  · have h : dist (tick b) leftCenter = 1 := by simp [tick, dist_eq_norm, ZMod.stdAddChar_apply]
    rw [← he, hi] at h
    norm_num [dist_eq_norm, leftCenter, show (2 : ℂ) - -1 = 3 by norm_num] at h

omit [NeZero p] in
private theorem no_shift [Fact p.Prime] {D : Detector (ZMod p)ˣ M} (h : D.deck.index = 2)
    {g : (ZMod p)ˣ} (hg : g ≠ 1) (s : ZMod p)
    (hs : ∀ B, (↑(g * D.mark B) : ZMod p) = D.mark B + s) : False := by
  obtain ⟨A, B, hn, _⟩ := marks D h
  apply hg
  apply Units.ext
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [Units.val_one, one_mul, mul_sub, ← Units.val_mul, ← Units.val_mul,
    hs B, hs A, add_sub_add_right_eq_sub]

/-- Sharp cost for two marked fibres at prime level, with the half-turn on the right. -/
theorem sharp [Fact p.Prime] (D : Detector (ZMod p)ˣ M) (h : D.deck.index = 2)
    (g : (ZMod p)ˣ) (hg : g ≠ 1) :
    (∃ w : Word, w.length = 5 ∧ Carries D g w) ∧
      ∀ w, Carries D g w → 5 ≤ w.length := by
  refine ⟨acquire D h g, fun w hw ↦ le_of_not_gt fun hs ↦ no_shift h hg (advance w) ?_⟩
  exact fun B ↦ short (D.mark B).ne_zero (g * D.mark B).ne_zero hs (hw B)

/-- An angular offset outside the tick grid makes every right block idle. -/
theorem misregistered (u : Circle) (hu : ∀ i : ZMod p, u ≠ ZMod.toCircle i)
    (w : Word) (i : ZMod p) :
    (eval p 2 1 w).1 (site u i) = site u (i + advance w) := by
  induction w with
  | nil => simp [advance]
  | cons b w ih =>
    obtain ⟨b, k⟩ := b
    cases b <;> simp only [eval, Prod.fst_mul, Perm.mul_apply,
      gate_zpow_fst zero_le_one, center, Bool.false_eq_true, ↓reduceIte, ih, advance]
    · rw [left, add_sub_assoc]
    · refine right (by simp [site, dist_eq_norm, ZMod.stdAddChar_apply]) ?_ _
      intro hz
      apply hu (-(i + advance w))
      rw [AddChar.map_neg_eq_inv, ← mul_eq_one_iff_eq_inv]
      apply Subtype.ext
      change (u : ℂ) * ZMod.stdAddChar (i + advance w) = 1
      symm
      simpa [site, leftCenter, neg_add_eq_zero] using hz

/-- Registration error at unchanged phase makes a nontrivial acquisition impossible,
even if the target ticks have the very same offset. -/
theorem registration_failure [Fact p.Prime] (D : Detector (ZMod p)ˣ M)
    (h : D.deck.index = 2) (g : (ZMod p)ˣ) (hg : g ≠ 1)
    (u : Circle) (hu : ∀ i : ZMod p, u ≠ ZMod.toCircle i) (w : Word) :
    ¬ ∀ B, (eval p 2 1 w).1 (site u (D.mark B : ZMod p)) =
      site u (↑(g * D.mark B) : ZMod p) := by
  intro hw
  refine no_shift h hg (advance w) fun B ↦ ?_
  have he := hw B
  rw [misregistered u hu] at he
  exact ZMod.injective_stdAddChar (mul_left_cancel₀ (Circle.coe_ne_zero u)
    (add_left_cancel he.symm))

open Filter Topology in
/-- Every sufficiently small nonzero angular displacement misses all the contact ticks. -/
theorem small_offsets (p : ℕ) [NeZero p] :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i : ZMod p, Circle.exp t ≠ ZMod.toCircle i := by
  refine eventually_all.mpr fun i ↦ ?_
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ (ZMod.toCircle i).val.arg := by
    by_cases h : (ZMod.toCircle i).val.arg = 0
    · rw [h]
      exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds (Ne.symm h)).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Set.Ioo (-Real.pi) Real.pi :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [ht, hn] with t ht hn
  intro he
  apply hn
  rw [← he]
  exact (Circle.arg_exp ht.1 ht.2.le).symm

end

end TDCSG.Physics.SensorBlocks

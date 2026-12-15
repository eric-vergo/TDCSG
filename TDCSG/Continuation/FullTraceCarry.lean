/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.FullTraceTests
public import TDCSG.Continuation.Twelfth

/-!
# Signed reflection for projected half-weight rows

Every primitive frequency of an even order is odd. Thus projection by
a test preserves the sign at minus one. Apply the two-sided integer
carry to each projected pair of rows.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half.FullTrace

open DigitNorm OddTrace RationalRow ThermalCover

noncomputable section

variable {N M m L : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {z : ℂ} {f : ℂ → ℤ}

private theorem neg (hm : 2 ∣ m) (hf : Test m f) (hz : z = 0 ∨ z ^ m = 1) :
    f (-z) = -f z := by
  have hz' : -z = 0 ∨ (-z) ^ m = 1 := by
    rw [neg_eq_zero, (even_iff_two_dvd.mpr hm).neg_pow]
    exact hz
  obtain ⟨ι, s, c, k, hk, he⟩ := hf.expansion
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_neg, he _ hz', he _ hz, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hc : c i = 0
  · simp [hc]
  have ho := Nat.coprime_two_right.mp ((hk i hi hc).2.of_dvd_right hm)
  rw [ho.neg_pow, mul_neg]

/-- Projected integer digits indexed from one, with the zero index retained. -/
def row (χ : DirichletCharacter ℂ N) (f : ℂ → ℤ) (i : ℕ) : ℤ :=
  f (χ i) + f (conj (χ i))

theorem cast_row (χ : DirichletCharacter ℂ N) (f : ℂ → ℤ) (i : ℕ) :
    (row χ f i : ℂ) = obs f (χ i) := by simp [row, obs]

theorem row_zero (hf : Good m f) {i : ℕ} (h : Small (χ i)) : row χ f i = 0 :=
  Int.cast_injective (α := ℂ) (by rw [cast_row, hf.obs_zero h, Int.cast_zero])

private theorem bound [NeZero N] (hf : Good m f) (χ : DirichletCharacter ℂ N) (i : ℕ) :
    |row χ f i| ≤ 1 := by
  rw [row, conj_inv (Digit.mulChar χ _)]
  by_cases h : f (χ i) = 0
  · rw [h, zero_add]; exact hf.bound _
  rw [hf.oriented _ h, add_zero]
  exact hf.bound _

private theorem reflect (hm : 2 ∣ m) (hf : Test m f) (hχ : Allowed m χ)
    (hN : N ∣ L) (i : ℕ) (hi : i ≤ L) :
    row χ f (L - i) = Twelfth.sign χ * row χ f i := by
  have hs : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  rw [row, Nat.cast_sub hi, (ZMod.natCast_eq_zero_iff _ _).mpr hN,
    zero_sub, ← neg_one_mul, map_mul]
  rcases sq_eq_one_iff.mp hs with he | he
  · simp [he, Twelfth.sign, row]
  have hc : conj (χ i) = 0 ∨ conj (χ i) ^ m = 1 := by
    rcases hχ i with h | h
    · exact .inl (by rw [h, map_zero])
    exact .inr (by rw [← map_pow, h, map_one])
  rw [he, neg_one_mul, map_neg, neg hm hf (hχ i), neg hm hf hc]
  norm_num [Twelfth.sign, he, row, neg_add, add_comm]

theorem small_zero (χ : DirichletCharacter ℂ N) : Small (χ 0) := by
  by_cases hn : N = 1
  · subst N
    right
    rw [show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, one_pow]
  exact .inl (χ.map_zero' hn)

private theorem last (hf : Good m f) (χ : DirichletCharacter ℂ N) (hN : N ∣ L) :
    row χ f L = 0 :=
  row_zero hf (by rw [(ZMod.natCast_eq_zero_iff _ _).mpr hN]; exact small_zero χ)

private theorem scaled (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (f : ℂ → ℤ) (L : ℕ) :
    (forward (row χ f) (row ψ f) L : ℂ) =
      2 ^ L * (1 / 2) * (period χ (obs f) L - period ψ (obs f) L) := by
  induction L with
  | zero => simp [forward, period, block]
  | succ L ih =>
    simp only [forward, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, cast_row, ih,
      period, block_succ]
    rw [pow_succ, div_pow, one_pow]
    field_simp
    ring

/-- Both binary carries exist on every finite prefix. -/
def Carries (x y : ℕ → ℤ) (opp : Bool) : Prop :=
  ∀ n, (∃ R, Prefix x y opp n R) ∧ ∀ i ≤ n, |forward x y i| < 2

variable [NeZero N] [NeZero M]

/-- The projected characters satisfy the two-sided carry equations with
strict bound two on the forward carry. -/
theorem prefixes (hm' : 0 < m) (hm : 2 ∣ m) (hf : Good m f)
    (hχ : Allowed m χ) (hψ : Allowed m ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) :
    Carries (row χ f) (row ψ f) (decide (χ (-1) ≠ ψ (-1))) := by
  intro n
  let L := N * M * (n + 1)
  have hn : N ∣ L := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hq : M ∣ L := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hl : n < L := Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos N) (NeZero.pos M))
  have he : period χ tr L = period ψ tr L := by
    apply mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
    rw [trace_period χ hn, trace_period ψ hq, tr, tr, Complex.add_conj, Complex.add_conj, h]
  have ht := test_period hm' hf.toTest hχ hψ he
  have hs : forward (row χ f) (row ψ f) L = 0 := by
    apply Int.cast_injective (α := ℂ)
    rw [scaled, ht, sub_self, mul_zero, Int.cast_zero]
  have ha : Twelfth.sign χ = 1 ∨ Twelfth.sign χ = -1 := by unfold Twelfth.sign; split <;> simp
  have hb : Twelfth.sign ψ = 1 ∨ Twelfth.sign ψ = -1 := by unfold Twelfth.sign; split <;> simp
  have hd : Twelfth.sign χ = Twelfth.sign ψ ↔ χ (-1) = ψ (-1) := by
    rw [← Int.cast_inj (α := ℂ), Twelfth.cast_sign, Twelfth.cast_sign]
  simpa only [ne_eq, hd, mul_one] using
    Twelfth.prefixAux (by decide : (0 : ℤ) < 1) (by decide) (bound hf χ) (bound hf ψ) hl
      (last hf χ hn) (last hf ψ hq) hs ha hb (reflect hm hf.toTest hχ hn)
      (reflect hm hf.toTest hψ hq)

variable {x y : ℕ → ℤ} {i : ℕ}

/-- Equal signs imply equality at each positive index. -/
private theorem equal (hp : Carries x y false) (i : ℕ) : x (i + 1) = y (i + 1) := by
  obtain ⟨⟨R, hr⟩, hb⟩ := hp (i + 1)
  have eq (k : ℕ) (hk : k ≤ i + 1) : forward x y k = 0 ∧ R k = 0 := by
    induction k with
    | zero => exact ⟨rfl, hr.back⟩
    | succ k ih =>
      obtain ⟨ha, hc⟩ := ih (by omega)
      have hd := hr.step (k + 1) (by omega) hk
      have he := abs_lt.mp (hb (k + 1) hk)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hd
      rw [forward] at he ⊢
      omega
  have ha := (eq i (by omega)).1
  have hb' := (eq (i + 1) le_rfl).1
  rw [forward] at hb'
  omega

private theorem start {R : ℕ → ℤ} {n : ℕ} (hr : Prefix x y true n R)
    (hi : i ≤ n) (hz : ∀ j ≤ i, x j = 0 ∧ y j = 0) :
    forward x y i = 0 ∧ R i = 0 := by
  induction i with
  | zero => exact ⟨rfl, hr.back⟩
  | succ i ih =>
    obtain ⟨hf, hb⟩ := ih (by omega) (fun j hj ↦ hz j (by omega))
    have h := hr.step (i + 1) (by omega) hi
    obtain ⟨hx, hy⟩ := hz (i + 1) le_rfl
    simp only [↓reduceIte, Nat.add_sub_cancel] at h
    rw [forward]
    omega

/-- With opposite signs the first potentially nonzero digits coincide. -/
theorem Carries.first (hp : Carries x y true) (hz : ∀ j ≤ i, x j = 0 ∧ y j = 0) :
    x (i + 1) = y (i + 1) := by
  obtain ⟨⟨R, hr⟩, hb⟩ := hp (i + 1)
  obtain ⟨hf, hs⟩ := start hr (by omega) hz
  have he := abs_lt.mp (hb (i + 1) le_rfl)
  have ha := hr.step (i + 1) (by omega) le_rfl
  simp only [↓reduceIte, Nat.add_sub_cancel] at ha
  rw [forward] at he
  omega

/-- If either of the following two pairs agrees then both current digits
vanish. The second alternative handles the jump from index two to four. -/
theorem Carries.vanish (hp : Carries x y true) (hz : ∀ j ≤ i, x j = 0 ∧ y j = 0)
    (hx : |x (i + 1)| ≤ 1) (hh : x (i + 2) = y (i + 2) ∨ x (i + 3) = y (i + 3)) :
    x (i + 1) = 0 ∧ y (i + 1) = 0 := by
  obtain ⟨⟨R, hr⟩, hb⟩ := hp (i + 3)
  obtain ⟨hf, hs⟩ := start hr (by omega) hz
  have he := abs_lt.mp (hb (i + 3) le_rfl)
  have ha := hr.step (i + 1) (by omega) (by omega)
  have hc := hr.step (i + 2) (by omega) (by omega)
  have hd := hp.first hz
  have := abs_le.mp hx
  simp only [↓reduceIte, Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega] at ha hc
  rw [forward, forward, forward, Nat.add_assoc i 1 1, Nat.add_assoc i 2 1] at he
  norm_num [hf, hd] at he
  have h₀ : x (i + 2) = y (i + 2) := by
    rcases hh with hh | hh
    · exact hh
    rw [hh] at he
    omega
  omega

theorem same_sign (hm' : 0 < m) (hm : 2 ∣ m) (hχ : Allowed m χ) (hψ : Allowed m ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re)
    (hs : χ (-1) = ψ (-1)) (i : ℕ) : Same m (χ i) (ψ i) := by
  intro f hf
  cases i with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, hf.obs_zero (small_zero χ), hf.obs_zero (small_zero ψ)]
  | succ i =>
    have hp := prefixes hm' hm hf hχ hψ h
    rw [decide_eq_false (not_not.mpr hs)] at hp
    rw [← cast_row, ← cast_row, equal hp]

theorem mixed_second (hm' : 0 < m) (hm : 2 ∣ m) (hχ : Allowed m χ) (hψ : Allowed m ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re)
    (hs : χ (-1) ≠ ψ (-1)) : Same m (χ (2 : ℕ)) (ψ (2 : ℕ)) := by
  intro f hf
  have hp := prefixes hm' hm hf hχ hψ h
  rw [decide_eq_true hs] at hp
  rw [← cast_row, ← cast_row, hp.first]
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · exact ⟨row_zero hf (by simpa using small_zero χ), row_zero hf (by simpa using small_zero ψ)⟩
  exact ⟨row_zero hf (.inr (by simp)), row_zero hf (.inr (by simp))⟩

/-- Vanishing on the previous indices and agreement at one of the next two
force the two current digits to lie in the twelfth-root alphabet with zero. -/
theorem mixed_step {q b : ℕ} (s : Split q b) (hχ : Allowed (q * b) χ) (hψ : Allowed (q * b) ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) (hs : χ (-1) ≠ ψ (-1))
    (hz : ∀ j ≤ i, Small (χ j) ∧ Small (ψ j))
    (hh : Same (q * b) (χ (i + 2 : ℕ)) (ψ (i + 2 : ℕ)) ∨
      Same (q * b) (χ (i + 3 : ℕ)) (ψ (i + 3 : ℕ))) :
    Small (χ (i + 1 : ℕ)) ∧ Small (ψ (i + 1 : ℕ)) := by
  have hm : 2 ∣ q * b := dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 4) s.four) _
  have aux (f) (hf : Good (q * b) f) :
      obs f (χ (i + 1 : ℕ)) = 0 ∧ obs f (ψ (i + 1 : ℕ)) = 0 := by
    have hp := prefixes (Nat.mul_pos s.pos s.odd.pos) hm hf hχ hψ h
    rw [decide_eq_true hs] at hp
    have eq (j : ℕ) (he : Same (q * b) (χ j) (ψ j)) : row χ f j = row ψ f j :=
      Int.cast_injective (α := ℂ) (by rw [cast_row, cast_row, he f hf])
    have ha := hp.vanish (i := i) (fun j hj ↦
      ⟨row_zero hf (hz j hj).1, row_zero hf (hz j hj).2⟩)
      (bound hf χ _) (hh.imp (eq _) (eq _))
    rw [← cast_row, ← cast_row, ha.1, ha.2, Int.cast_zero]
    exact ⟨rfl, rfl⟩
  constructor
  · by_contra hn
    obtain ⟨f, hf, he⟩ := detected s ((hχ _).resolve_left (fun h ↦ hn (.inl h))) hn
    exact one_ne_zero (he.symm.trans (aux f hf).1)
  by_contra hn
  obtain ⟨f, hf, he⟩ := detected s ((hψ _).resolve_left (fun h ↦ hn (.inl h))) hn
  exact one_ne_zero (he.symm.trans (aux f hf).2)

end

end TDCSG.Continuation.RealThermal.Half.FullTrace

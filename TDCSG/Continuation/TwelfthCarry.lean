/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TwelfthCode

/-!
# Separating a half reading into its two integer carries
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half.Twelfth

open ThermalCover RationalRow

noncomputable section

variable {N M L : ℕ} [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ M} {X Y : ℕ → ℕ} {z : ℂ}

def Trace (z : ℂ) (χ : DirichletCharacter ℂ N) (X : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, tr (χ i) = (read X i : ℂ) + (root X i : ℂ) * z

theorem independent (hz : z ^ 2 = 3) {a b c d : ℤ}
    (he : (a : ℂ) + b * z = c + d * z) : a = c ∧ b = d := by
  have hi : Irrational (Real.sqrt 3) := by
    simpa using (irrational_sqrt_natCast_iff (n := 3)).mpr (by decide +kernel)
  have hs : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb : b = d := by
    by_contra h
    have ht := hi.intCast_mul (sub_ne_zero.mpr h)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans hs.symm) with h' | h' <;> rw [h'] at he
    · apply ht.ne_int (c - a)
      apply Complex.ofReal_injective
      push_cast
      linear_combination he
    apply ht.ne_int (a - c)
    apply Complex.ofReal_injective
    push_cast
    linear_combination -he
  subst d
  exact ⟨Int.cast_injective (α := ℂ) (add_right_cancel he), rfl⟩

/-- Clearing a period of the half reading gives two integral trace coordinates. -/
theorem scaled (hx : Trace z χ X) (hN : N ∣ L) :
    (2 : ℂ) ^ L * (1 - (1 / 2 : ℂ) ^ L) * tr (kernel χ (1 / 2)) =
      (forward (read X) 0 L : ℂ) + (forward (root X) 0 L : ℂ) * z := by
  have hh := period_kernel χ hN (z := 1 / 2) (by norm_num)
  have hg := congrArg (conj : ℂ →+* ℂ) hh
  simp only [map_mul, map_sub, map_pow, map_one, block, map_sum, map_div₀, map_ofNat] at hg
  have he : (1 - (1 / 2 : ℂ) ^ L) * tr (kernel χ (1 / 2)) =
      1 / 2 * block (fun i : ℕ ↦ tr (χ (i + 1 : ℕ))) (1 / 2) L := by
    rw [tr, mul_add, ← hh, ← hg, ← mul_add]
    simp only [block, ← Finset.sum_add_distrib, ← add_mul, tr]
  rw [mul_assoc, he]
  clear hN hh hg he
  induction L with
  | zero => simp [forward, block]
  | succ L ih =>
    rw [block_succ, forward, forward]
    simp only [Pi.zero_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat, sub_zero]
    rw [pow_succ, mul_add (1 / 2), mul_add, mul_right_comm, ih, hx, div_pow, one_pow]
    field_simp
    ring

private theorem stop (hz : z ^ 2 = 3) (hx : Trace z χ X) (hy : Trace z ψ Y)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) (hN : N ∣ L) (hM : M ∣ L) :
    forward (read X) (read Y) L = 0 ∧ forward (root X) (root Y) L = 0 := by
  have he : tr (kernel χ (1 / 2)) = tr (kernel ψ (1 / 2)) := by
    rw [tr, tr, Complex.add_conj, Complex.add_conj, h]
  have hs := scaled hx hN
  rw [he, scaled hy hM] at hs
  have eq (x y : ℕ → ℤ) (l : ℕ) : forward x y l = forward x 0 l - forward y 0 l := by
    induction l with
    | zero => simp [forward]
    | succ l ih => simp [forward, ih]; ring
  obtain ⟨ha, hb⟩ := independent hz hs
  rw [eq, eq (root X), ha, hb, sub_self, sub_self]
  exact ⟨rfl, rfl⟩

def sign (χ : DirichletCharacter ℂ N) : ℤ := if χ (-1) = 1 then 1 else -1

omit [NeZero N] in
/-- The integer reflection sign is the character value at minus one. -/
theorem cast_sign (χ : DirichletCharacter ℂ N) : (sign χ : ℂ) = χ (-1) := by
  have h : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  rcases sq_eq_one_iff.mp h with h | h <;> norm_num [sign, h]

omit [NeZero N] in
private theorem reflect (hz : z ^ 2 = 3) (hx : Trace z χ X) (hN : N ∣ L)
    (i : ℕ) (hi : i ≤ L) :
    read X (L - i) = sign χ * read X i ∧ root X (L - i) = sign χ * root X i := by
  have he : (↑(L - i : ℕ) : ZMod N) = -1 * i := by
    rw [Nat.cast_sub hi, (ZMod.natCast_eq_zero_iff _ _).mpr hN]; ring
  apply independent hz
  rw [← hx, he, map_mul, tr_sign (by rw [← map_pow, neg_one_sq, map_one]), hx,
    Int.cast_mul, Int.cast_mul, cast_sign]
  ring

omit [NeZero N] in
private theorem last (hz : z ^ 2 = 3) (hx : Trace z χ X) (hN : N ∣ L) :
    read X L = (if N = 1 then 2 else 0) ∧ root X L = 0 := by
  apply independent hz
  rw [← hx, (ZMod.natCast_eq_zero_iff _ _).mpr hN]
  split
  · subst N
    rw [show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, tr_one]
    simp
  rename_i hn
  simp [χ.map_zero' hn]

omit [NeZero N] in
private theorem one (hz : z ^ 2 = 3) (hx : Trace z χ X) : read X 1 = 2 := by
  suffices read X 1 = 2 ∧ root X 1 = 0 from this.1
  apply independent hz
  rw [← hx]
  simp

theorem level_one (hz : z ^ 2 = 3) (hx : Trace z χ X) (hy : Trace z ψ Y)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) : N = 1 ↔ M = 1 := by
  let K := N * M * 2 - 2
  have hk : K + 2 = N * M * 2 := by
    have := Nat.mul_pos (NeZero.pos N) (NeZero.pos M)
    unfold K
    omega
  have hn : N ∣ K + 2 := hk.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hm : M ∣ K + 2 := hk.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hf := (stop hz hx hy h hn hm).1
  have ha := (last hz hx hn).1
  have hb := (last hz hy hm).1
  have hc := (reflect hz hx hn 1 (by omega)).1
  have hd := (reflect hz hy hm 1 (by omega)).1
  rw [show K + 2 - 1 = K + 1 by omega, one hz hx] at hc
  rw [show K + 2 - 1 = K + 1 by omega, one hz hy] at hd
  rw [forward, forward, ha, hb, hc, hd] at hf
  split at hf <;> split at hf <;> omega

/-- A common vanishing binary period with signed reflection gives a pair of carries. -/
theorem prefixAux {x y : ℕ → ℤ} {n : ℕ} {b : ℤ} (hb : 0 < b) (hb' : b ≤ 2)
    (hx : ∀ i, |x i| ≤ b) (hy : ∀ i, |y i| ≤ b) (hl : n < L)
    (h₁ : x L = 0) (h₂ : y L = 0) (hf : forward x y L = 0)
    {a c : ℤ} (ha : a = 1 ∨ a = -1) (hc : c = 1 ∨ c = -1)
    (hr : ∀ i ≤ L, x (L - i) = a * x i) (hs : ∀ i ≤ L, y (L - i) = c * y i) :
    (∃ R, Prefix x y (decide (a ≠ c)) n R) ∧ ∀ i ≤ n, |forward x y i| < 2 * b := by
  have bound (i : ℕ) (hi : i ≤ n) : |forward x y i| < 2 * b := by
    have hil : i ≤ L := by omega
    clear hi
    induction hil using Nat.decreasingInduction with
    | self => rw [hf, abs_zero]; omega
    | of_succ i hi ih =>
      rw [forward, abs_lt] at ih
      have hu := abs_le.mp (hx (i + 1))
      have hv := abs_le.mp (hy (i + 1))
      rw [abs_lt]
      omega
  have hz : forward x y (L - 1) = 0 := by
    rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), forward, Nat.sub_add_cancel (by omega),
      h₁, h₂] at hf
    omega
  refine ⟨⟨fun i ↦ -a * forward x y (L - 1 - i), ⟨by simp [hz], ?_, ?_⟩⟩, bound⟩
  · intro i hi
    have := bound i hi
    omega
  intro i hi hil
  rw [show L - 1 - (i - 1) = L - i by omega,
    show L - 1 - i = (L - i) - 1 by omega]
  have he : forward x y (L - i) =
      2 * forward x y (L - i - 1) + x (L - i) - y (L - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ L - i by omega), forward]
    rw [Nat.sub_add_cancel (by omega)]
  rw [he, hr i (by omega), hs i (by omega)]
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num <;> ring

/-- Both coordinates of a collision satisfy the integer prefix equations.
The radical carry has the smaller strict bound two. -/
theorem prefixes (hz : z ^ 2 = 3) (hx : Trace z χ X) (hy : Trace z ψ Y)
    (hN : N ≠ 1) (hM : M ≠ 1) (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re)
    (n : ℕ) :
    (∃ R, Prefix (read X) (read Y) (decide (sign χ ≠ sign ψ)) n R) ∧
    (∃ S, Prefix (root X) (root Y) (decide (sign χ ≠ sign ψ)) n S) ∧
    ∀ i ≤ n, |forward (root X) (root Y) i| < 2 := by
  let L := N * M * (n + 1)
  have h₁ : N ∣ L := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h₂ : M ∣ L := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hL : n < L := Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos N) (NeZero.pos M))
  obtain ⟨hr, hs⟩ := stop hz hx hy h h₁ h₂
  have ha : sign χ = 1 ∨ sign χ = -1 := by unfold sign; split <;> simp
  have hc : sign ψ = 1 ∨ sign ψ = -1 := by unfold sign; split <;> simp
  have hd (Z : ℕ → ℕ) (i : ℕ) : |read Z i| ≤ 2 := by
    unfold read digit
    split_ifs <;> norm_num
  have he (Z : ℕ → ℕ) (i : ℕ) : |root Z i| ≤ 1 := by
    unfold root radical
    split_ifs <;> norm_num
  obtain ⟨hu, hv⟩ := last hz hx h₁
  obtain ⟨hw, ht⟩ := last hz hy h₂
  rw [ite_eq_right hN] at hu
  rw [ite_eq_right hM] at hw
  refine ⟨(prefixAux (by decide : (0 : ℤ) < 2) le_rfl (hd X) (hd Y) hL hu hw hr ha hc
    (fun i hi ↦ (reflect hz hx h₁ i hi).1) (fun i hi ↦ (reflect hz hy h₂ i hi).1)).1, ?_⟩
  exact prefixAux (by decide : (0 : ℤ) < 1) (by decide) (he X) (he Y) hL hv ht hs ha hc
    (fun i hi ↦ (reflect hz hx h₁ i hi).2) (fun i hi ↦ (reflect hz hy h₂ i hi).2)

end

end TDCSG.Continuation.RealThermal.Half.Twelfth

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TwelfthCarry
public import TDCSG.Continuation.HalfCertificate

/-!
# Real half-weight recovery on the full twelfth-root alphabet
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half.Twelfth

open ThermalCover

variable {X Y : ℕ → ℕ}

/-- Equal parities leave no room for a first discrepancy in the radical coordinate. -/
theorem root_eq (hp : ∀ n, (∃ S, Prefix (root X) (root Y) false n S) ∧
    ∀ i ≤ n, |forward (root X) (root Y) i| < 2) (i : ℕ) :
    root X (i + 1) = root Y (i + 1) := by
  obtain ⟨⟨S, hs⟩, hb⟩ := hp (i + 1)
  have eq (k : ℕ) (hk : k ≤ i + 1) :
      forward (root X) (root Y) k = 0 ∧ S k = 0 := by
    induction k with
    | zero => exact ⟨rfl, hs.back⟩
    | succ k ih =>
      obtain ⟨ha, hc⟩ := ih (by omega)
      have hd := hs.step (k + 1) (by omega) hk
      have he := abs_lt.mp (hb (k + 1) hk)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hd
      rw [forward] at he ⊢
      omega
  have ha := (eq i (by omega)).1
  have hb' := (eq (i + 1) le_rfl).1
  rw [forward] at hb'
  omega

private def fifth (a : ℕ) := mul (mul (mul (mul a a) a) a) a

private theorem recover_digit (hx : Row X) (g i : ℕ) (hg : root X g ≠ 0) :
    root X (g * i) - root X (g ^ 5 * i) = root X g * read X i := by
  have ht : ∀ a b : Fin 13, (radical a : ℤ) - 2 ≠ 0 →
      ((radical (mul a b) : ℤ) - 2) - ((radical (mul (fifth a) b) : ℤ) - 2) =
        ((radical a : ℤ) - 2) * ((digit b : ℤ) - 2) := by decide +kernel
  rw [show g ^ 5 = g * g * g * g * g by ring]
  simp only [root, read, hx.prod]
  exact ht ⟨_, hx.mem g⟩ ⟨_, hx.mem i⟩ hg

/-- One nonzero radical coordinate determines the rational coordinate at every
index by the products with the witness and its fifth power. -/
theorem read_eq (hx : Row X) (hy : Row Y) (he : ∀ i, root X i = root Y i)
    {g : ℕ} (hg : root X g ≠ 0) (i : ℕ) : read X i = read Y i := by
  apply mul_left_cancel₀ hg
  rw [← recover_digit hx g i hg, he, he, he g, recover_digit hy g i (he g ▸ hg)]

private theorem integral {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 12) {x : ℕ → ℂ} (hx : Row X)
    (hv : ∀ i, value ζ (X i) = x i ∨ value ζ (X i) = conj (x i))
    (he : ∀ i, root X i = 0) : ∃ q, Alphabet q x := by
  suffices ∃ q : Bool, ∀ i, 12 ∣ X i * (if q then 4 else 6) by
    obtain ⟨q, hq⟩ := this
    refine ⟨q, fun i ↦ ?_⟩
    specialize hv i
    unfold value at hv
    split at hv
    · left
      rcases hv with h | h
      · exact h.symm
      simpa using congrArg (conj : ℂ →+* ℂ) h.symm
    right
    have ht := (hζ.pow_eq_one_iff_dvd _).mpr (hq i)
    rw [pow_mul] at ht
    rcases hv with h | h
    · rwa [← h]
    rw [h, ← map_pow] at ht
    simpa using congrArg (conj : ℂ →+* ℂ) ht
  by_cases h : ∀ i, 12 ∣ X i * 6
  · exact ⟨false, h⟩
  push Not at h
  obtain ⟨j, hj⟩ := h
  have ht : ∀ a b : Fin 13, ¬12 ∣ a.val * 6 → radical a = 2 → radical b = 2 →
      radical (mul a b) = 2 → 12 ∣ b.val * 4 := by decide +kernel
  have hr (i : ℕ) : radical (X i) = 2 := by
    have hh := he i
    unfold root at hh
    omega
  exact ⟨true, fun i ↦ ht ⟨_, hx.mem j⟩ ⟨_, hx.mem i⟩ hj (hr j) (hr i)
    (by simpa only [hx.prod] using hr (j * i))⟩

variable {N M : ℕ} [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ M}

omit [NeZero N] in
private theorem even_of_zero (h : χ 2 = 0) : 2 ∣ N := by
  rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even, ← Nat.coprime_two_left,
    ← ZMod.isUnit_iff_coprime]
  intro hu
  exact (hu.map χ).ne_zero (by simpa using h)

private theorem recover (hu : Allowed (fun i : ℕ ↦ χ i))
    (hv : Allowed (fun i : ℕ ↦ ψ i))
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) :
    (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  have hζ := Complex.isPrimitiveRoot_exp 12 (by decide)
  obtain ⟨X, hX, hX₁, hX₂, hx, hvx⟩ := encode hζ hu (by simp)
    (by intro i j; rw [Nat.cast_mul, map_mul])
  obtain ⟨Y, hY, hY₁, hY₂, hy, hvy⟩ := encode hζ hv (by simp)
    (by intro i j; rw [Nat.cast_mul, map_mul])
  have hl := level_one (square hζ) hx hy h
  by_cases hn : N = 1
  · have hm := hl.mp hn
    subst N M
    left
    intro i
    rw [show (i : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, map_one]
  have hm := mt hl.mpr hn
  by_cases hz : χ 2 ≠ 0 ∨ ψ 2 ≠ 0
  · have hp := prefixes (square hζ) hx hy hn hm h
    have hs : sign χ = sign ψ := by
      by_contra hs
      obtain ⟨⟨_, ha⟩, ⟨_, hb⟩, hc⟩ := hp 24
      rw [decide_eq_true hs] at ha hb
      exact obstruction hX hY ha hb hc hX₁ hY₁ (by simpa [hX₂, hY₂] using hz)
    have he (i : ℕ) : root X i = root Y i := by
      cases i with
      | zero =>
        have h₁ := hx 0
        have h₂ := hy 0
        rw [Nat.cast_zero, χ.map_zero' hn] at h₁
        rw [Nat.cast_zero, ψ.map_zero' hm] at h₂
        exact (independent (square hζ) (h₁.symm.trans h₂)).2
      | succ i => exact root_eq (fun n ↦ by simpa [hs] using (hp n).2) i
    by_cases ht : ∀ i, root X i = 0
    · obtain ⟨u, hu'⟩ := integral hζ hX hvx ht
      obtain ⟨v, hv'⟩ := integral hζ hY hvy (fun i ↦ by rw [← he, ht])
      exact (Half.kernel_eq_iff hu' hv').mp h
    push Not at ht
    obtain ⟨g, hg⟩ := ht
    have ha (i : ℕ) : tr (χ i) = tr (ψ i) := by
      rw [hx, hy, he, read_eq hX hY he hg]
    refine orientation (x := fun i ↦ χ i) (y := fun i ↦ ψ i) ha ?_
    intro i j
    rw [← map_mul, ← map_mul, ← Nat.cast_mul, ← Nat.cast_mul, ha]
  push Not at hz
  apply (RealThermal.kernel_eq_iff χ ψ (q := 1 / 2) (by norm_num) (by norm_num)
    (.inr ⟨even_of_zero hz.1, even_of_zero hz.2⟩)).mp
  simpa using h

/-- A single ungated real half-weight reading identifies the row up to global
conjugation for arbitrary twelfth-root values on support. -/
theorem kernel_eq_iff (hu : Allowed (fun i : ℕ ↦ χ i))
    (hv : Allowed (fun i : ℕ ↦ ψ i)) :
    (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  refine ⟨recover hu hv, ?_⟩
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [← (hasSum_kernel χ hh).tsum_eq, ← (hasSum_kernel ψ hh).tsum_eq]
  rintro (he | he)
  · simp only [he]
  conv_rhs => rw [← Complex.conj_re, Complex.conj_tsum]
  simp only [he, map_mul, map_pow, map_div₀, map_one, map_ofNat]

/-- The same recovery for the ordinary generating series, starting at index one. -/
theorem series_eq_iff (hu : Allowed (fun i : ℕ ↦ χ i))
    (hv : Allowed (fun i : ℕ ↦ ψ i)) :
    (∑' i : ℕ, χ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re =
      (∑' i : ℕ, ψ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re ↔
        (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [(hasSum_kernel χ hh).tsum_eq, (hasSum_kernel ψ hh).tsum_eq, kernel_eq_iff hu hv]

omit [NeZero N] in
/-- A sufficient condition on the modulus alone. -/
theorem allowed_of_totient_dvd (χ : DirichletCharacter ℂ N) (h : N.totient ∣ 12) :
    Allowed (fun i : ℕ ↦ χ i) := by
  intro i
  by_cases hu : IsUnit (i : ZMod N)
  · right
    obtain ⟨u, hu⟩ := hu
    obtain ⟨n, hn⟩ := h
    change χ i ^ 12 = 1
    rw [← hu, hn, pow_mul, ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient]
    simp
  exact .inl (χ.map_nonunit hu)

/-- All rational weights in the open unit interval. Only the midpoint requires
the restriction to twelfth roots on support. -/
theorem rational_eq_iff {q : ℚ} (hq : 0 < q) (hlt : q < 1)
    (hm : q = 1 / 2 → Allowed (fun i : ℕ ↦ χ i) ∧ Allowed (fun i : ℕ ↦ ψ i)) :
    (kernel χ q).re = (kernel ψ q).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  by_cases hd : 3 ≤ q.den
  · exact RealThermal.kernel_eq_iff _ _ hq hlt (.inl hd)
  have hn := Rat.num_pos.mpr hq
  have ha : q.num < (q.den : ℤ) := by
    exact_mod_cast (div_lt_one (by exact_mod_cast q.den_pos : (0 : ℚ) < q.den)).mp
      (q.num_div_den.trans_lt hlt)
  have he : q = 1 / 2 := by
    rw [← q.num_div_den, show q.num = 1 by omega, show q.den = 2 by omega]
    norm_num
  obtain ⟨hu, hv⟩ := hm he
  rw [he]
  simpa using kernel_eq_iff hu hv

end TDCSG.Continuation.RealThermal.Half.Twelfth

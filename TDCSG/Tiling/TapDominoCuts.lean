/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TapDominoCanonical

/-! # The unrestricted problem as a collision test on cut words -/

@[expose] public section

open TDCSG.Tensor.CrossingPower TDCSG.Tiling.ArcTest TDCSG.Tiling.ArcGrid
open TDCSG.CriticalRadius.Sturmian

namespace TDCSG.Tiling.TapDomino

variable {m p q : ℕ}

/-- Some table with twice as many distinct rows as columns occurs at this slope. -/
def Full (m p q : ℕ) : Prop :=
  ∃ T : Fin (2 * m) → Word m, Function.Injective T ∧ ∃ tap, ReadsAt T ((p : ℝ) / q) tap

private theorem reflect (hpq : p < q) (k : Fin q) (n : ℕ) :
    gridBit (q - p) q (q - 1 - k.val) n = !(gridBit p q k.val n) := by
  let a := q - 1 - k.val + n * (q - p)
  let b := k.val + n * p
  have hs : a + b = q - 1 + n * q := by
    dsimp [a, b]
    rw [Nat.mul_sub, show q - 1 - k.val + (n * q - n * p) + (k.val + n * p) =
      q - 1 - k.val + k.val + (n * q - n * p + n * p) by ring,
      Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (Nat.mul_le_mul_left _ hpq.le)]
  have hm : (a % q + b % q) % q = q - 1 := by
    rw [← Nat.add_mod, hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have ha := Nat.mod_lt a (by omega : 0 < q)
  have hb := Nat.mod_lt b (by omega : 0 < q)
  have he : a % q + b % q = q - 1 := by
    by_cases hl : a % q + b % q < q
    · rwa [Nat.mod_eq_of_lt hl] at hm
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega
  rw [Bool.eq_iff_iff]
  simp [gridBit]
  dsimp [a, b] at he
  omega

private theorem reflect_full (hpq : p < q) (hp : 0 < p) (h : Full m p q) : Full m (q - p) q := by
  obtain ⟨T, hi, tap, hr⟩ := h
  refine ⟨fun i j ↦ !(T i j), fun i l he ↦ hi (funext fun j ↦ ?_), tap,
    (readsAt_iff_gridReads (by omega)).mpr ?_⟩
  · simpa using congrFun he j
  · intro i
    obtain ⟨k, hk⟩ := (readsAt_iff_gridReads hpq).mp hr i
    refine ⟨⟨q - 1 - k.val, by omega⟩, fun j ↦ ?_⟩
    exact (reflect hpq k (tap j)).trans (congrArg Bool.not (hk j))

/-- Reflection exchanges the two complementary slopes, including at floor ties. -/
theorem full_complement (hp : 0 < p) (hpq : p < q) :
    Full m p q ↔ Full m (q - p) q := by
  refine ⟨reflect_full hpq hp, fun h ↦ ?_⟩
  simpa [Nat.sub_sub_self hpq.le] using reflect_full (by omega) (by omega) h

/-- Cut time in the canonical order. -/
def loc (e : Fin m × Fin 2) : ℕ := 2 * e.1.val + e.2.val

/-- The word at the cut of a tap or its successor. -/
def cutWord (p q : ℕ) (e : Fin m × Fin 2) (j : Fin m) : Bool :=
  gridBit p q ((q - loc e) * p) (2 * j.val)

private theorem eval_cut (hpq : p < q) (hq : 2 * m ≤ q) (e : Fin m × Fin 2) (j : Fin m) :
    bit ((p : ℝ) / q) (-(loc e * ((p : ℝ) / q))) (2 * j.val) = cutWord p q e j := by
  have hl : loc e ≤ q := by unfold loc; omega
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hf : ⌊(q : ℝ) * (-(loc e * ((p : ℝ) / q)) + p)⌋ = (↑((q - loc e) * p) : ℤ) := by
    rw [show (q : ℝ) * (-(loc e * ((p : ℝ) / q)) + p) = ↑((q - loc e) * p : ℕ) by
      rw [Nat.cast_mul, Nat.cast_sub hl]; field_simp; ring, Int.floor_natCast]
  have he := bit_eq_gridBit hpq hf (2 * j.val)
  simp only [bit, add_right_comm _ (p : ℝ), Int.floor_add_natCast, add_sub_add_right_eq_sub] at he
  exact he

/-- At a tight denominator one need only check the words at the canonical cuts. -/
theorem full_iff (hm : 0 < m) (hpq : p < q) (hq : q = 2 * m ∨ q = 2 * m + 1) :
    Full m p q ↔ Function.Injective (cutWord (m := m) p q) := by
  constructor
  · rintro ⟨T, hi, hr⟩
    obtain ⟨σ, hs⟩ := (reads_iff hm hi hpq hq).mp hr
    let U := fun i j ↦ T i (σ.symm j)
    have hu : Function.Injective U := by
      intro i l he
      apply hi
      funext j
      simpa [U] using congrFun he (σ j)
    have h : ReadsAt U ((p : ℝ) / q) (fun j ↦ 2 * j.val) := by
      intro i
      obtain ⟨x, hx⟩ := hs i
      exact ⟨x, fun j ↦ by simpa [U] using hx (σ.symm j)⟩
    intro u v he
    apply cut_words_injective hm hu h
    funext j
    change bit _ (-(loc u * ((p : ℝ) / q))) _ = bit _ (-(loc v * ((p : ℝ) / q))) _
    rw [eval_cut hpq (by omega), eval_cut hpq (by omega), he]
  · intro hi
    let σ : Fin (2 * m) ≃ Fin m × Fin 2 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
    refine ⟨cutWord p q ∘ σ, hi.comp σ.injective, fun j ↦ 2 * j.val, fun i ↦
      ⟨-(loc (σ i) * ((p : ℝ) / q)), fun j ↦ eval_cut hpq (by omega) (σ i) j⟩⟩

private def raw (p q : ℕ) (e : Fin m × Fin 2) (j : Fin m) : ℕ :=
  ((q - loc e) * p + 2 * j.val * p) % q

private theorem bound (hq : 0 < q) (e : Fin m × Fin 2) (j : Fin m) : raw p q e j < q :=
  Nat.mod_lt _ hq

private theorem raw_self (hp : 0 < p) (hpq : 2 * p ≤ q) (hq : 2 * m ≤ q) (e : Fin m × Fin 2) :
    raw p q e e.1 = if e.2.val = 0 then 0 else q - p := by
  rw [raw, ← add_mul, show q - loc e + 2 * e.1.val = q - e.2.val by unfold loc; omega]
  rcases show e.2.val = 0 ∨ e.2.val = 1 by omega with he | he
  · simp [he]
  · rw [he, ite_eq_right (by decide : ¬ (1 : ℕ) = 0), show (q - 1) * p = q - p + q * (p - 1) by
      rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
      have := Nat.mul_le_mul_left q hp
      have := Nat.mul_le_mul_right p (show 1 ≤ q by omega)
      omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem far (hp : 0 < p) (hpq : 2 * p ≤ q) (hq : 2 * m ≤ q)
    {u v : Fin m × Fin 2} (he : cutWord p q u = cutWord p q v)
    {d : ℕ} (hd : 0 < d) (hdq : d < q)
    (hs : ∀ j, raw p q u j = (raw p q v j + d) % q) : p < d := by
  have hu := raw_self hp hpq hq u
  have hv := bound (p := p) (q := q) (by omega) v u.1
  have hi : q ≤ raw p q u u.1 + p ↔ q ≤ raw p q v u.1 + p := by
    simpa only [raw, cutWord, gridBit, decide_eq_decide] using congrFun he u.1
  specialize hs u.1
  have : raw p q u u.1 = 0 ∨ raw p q u u.1 = q - p := by rw [hu]; split <;> simp
  by_cases hl : raw p q v u.1 + d < q
  · rw [Nat.mod_eq_of_lt hl] at hs
    omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
  omega

private theorem shift_raw (hq : 2 * m ≤ q) (u v : Fin m × Fin 2) (j : Fin m) :
    raw p q u j =
      (raw p q v j + ((q - loc u + loc v) * p) % q) % q := by
  have hl : loc v ≤ q := by unfold loc; omega
  rw [raw, raw, ← Nat.add_mod, show (q - loc v) * p + 2 * j.val * p +
      (q - loc u + loc v) * p = (q - loc u) * p + 2 * j.val * p + q * p by
    rw [add_mul]
    have he := congrArg (· * p) (Nat.sub_add_cancel hl)
    rw [add_mul] at he
    omega, Nat.add_mul_mod_self_left]

/-- At a short slope, a word seen at two cuts must be all zero. -/
theorem collision_zero (hp : 0 < p) (hpq : 2 * p ≤ q) (hc : p.Coprime q) (hq : 2 * m ≤ q)
    {u v : Fin m × Fin 2} (hne : u ≠ v) (he : cutWord p q u = cutWord p q v) (j : Fin m) :
    cutWord p q u j = false := by
  have hu : loc u < q := by unfold loc; omega
  have hv : loc v < q := by unfold loc; omega
  let d := ((q - loc u + loc v) * p) % q
  have hd : 0 < d := by
    by_contra! h
    have hdiv := hc.symm.dvd_of_dvd_mul_right
      (Nat.dvd_of_mod_eq_zero (show (q - loc u + loc v) * p % q = 0 by omega))
    have hh : q - loc u + loc v ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hdiv
    have hx := hh.add_right (loc u)
    rw [show q - loc u + loc v + loc u = loc v + q by omega, zero_add, Nat.ModEq,
      Nat.add_mod_right, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hu] at hx
    apply hne
    unfold loc at hx
    exact Prod.ext (by omega) (by omega)
  have hdq : d < q := Nat.mod_lt _ (by omega)
  have hs : ∀ j, raw p q u j = (raw p q v j + d) % q := shift_raw hq u v
  have ht (i) : raw p q v i = (raw p q u i + (q - d)) % q := by
    rw [hs, Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hdq.le, Nat.add_mod_right,
      Nat.mod_eq_of_lt (bound (by omega) _ _)]
  have hl := far hp hpq hq he hd hdq hs
  have hr := far hp hpq hq he.symm (by omega : 0 < q - d) (by omega) ht
  by_contra! h
  have h₁ : q ≤ raw p q u j + p := by simpa [cutWord, gridBit, raw] using h
  rw [he] at h
  have h₂ : q ≤ raw p q v j + p := by simpa [cutWord, gridBit, raw] using h
  have hv' := bound (p := p) (q := q) (by omega) v j
  specialize hs j
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
  omega

/-- A successor cut starts its own true block. -/
theorem successor_true (hp : 0 < p) (hpq : 2 * p ≤ q) (hq : 2 * m ≤ q) (i : Fin m) :
    cutWord p q (i, 1) i = true := by
  have h : raw p q (i, 1) i = q - p := by
    simpa using raw_self hp hpq hq (i, 1)
  change decide (q ≤ raw p q (i, 1) i + p) = true
  rw [decide_eq_true_eq, h]
  omega

end TDCSG.Tiling.TapDomino

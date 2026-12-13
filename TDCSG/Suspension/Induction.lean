/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Clock

/-!
# Inducing a rotation on the initial interval

For `1 = (a + σ) * τ`, the first return to `[0,τ)` of the rotations by `τ` and `-τ`
is the rotation by `-σ` and `σ`, respectively, after scaling by `τ`. The positive
return time is `a + 1` for `u < σ` and `a` otherwise, starting at `τ * u`.
The negative return time is `a` for `u + σ < 1` and `a + 1` otherwise.

`Induces.trans` multiplies the scales while preserving first-return minimality.
-/

@[expose] public section

namespace TDCSG.Suspension

/-- Rotation by `τ` reaches `y` in the target interval for the first positive time at `k`. -/
structure FirstHit (τ s x : ℝ) (k : ℕ) (y : ℝ) : Prop where
  pos : 0 < k
  mem : y ∈ Set.Ico 0 s
  hit : Int.fract (x + k * τ) = y
  before : ∀ i : ℕ, 0 < i → i < k → s ≤ Int.fract (x + i * τ)

/-- The first-return map to `[0,s)` in the coordinate `x = s * u` is rotation by `σ`. -/
structure Induces (τ s σ : ℝ) : Prop where
  scale : s ∈ Set.Ioc 0 1
  lift : ∀ u ∈ Set.Ico (0 : ℝ) 1, ∃ k, FirstHit τ s (s * u) k (s * Int.fract (u + σ))

/-- One partial quotient with nonzero remainder. -/
structure Digit (a : ℕ) (τ σ : ℝ) : Prop where
  pos : 0 < a
  small : τ ∈ Set.Ioo 0 1
  tail : σ ∈ Set.Ioo 0 1
  eq : (a + σ) * τ = 1

variable {a k : ℕ} {τ σ u x y s r ρ : ℝ}

private theorem scaled_mem (ht : 0 < τ) (hu : u ∈ Set.Ico 0 1) :
    τ * u ∈ Set.Ico 0 τ :=
  ⟨mul_nonneg ht.le hu.1, mul_lt_of_lt_one_right ht hu.2⟩

private theorem scaled_fract_mem (ht : 0 < τ) (u : ℝ) :
    τ * Int.fract u ∈ Set.Ico 0 τ :=
  scaled_mem ht ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩

private theorem early_bounds (ht : 0 < τ) {i : ℕ} (hi : 0 < i) (hik : i < k) :
    τ ≤ i * τ ∧ i * τ + τ ≤ k * τ := by
  have h₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
  exact ⟨by simpa using mul_le_mul_of_nonneg_right h₁ ht.le,
    by simpa [add_mul] using mul_le_mul_of_nonneg_right h₂ ht.le⟩

private theorem positive_hit (ht : τ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ico 0 τ)
    (hk : 0 < k) (hy : y ∈ Set.Ico 0 τ) (he : x + k * τ = y + 1) :
    FirstHit τ τ x k y := by
  refine ⟨hk, hy, ?_, fun i hi hik => ?_⟩
  · rw [he, Int.fract_add_one]
    exact Int.fract_eq_self.mpr ⟨hy.1, hy.2.trans ht.2⟩
  · obtain ⟨h₁, h₂⟩ := early_bounds ht.1 hi hik
    rw [Int.fract_eq_self.mpr ⟨by linarith [hx.1, ht.1], by linarith [hy.2]⟩]
    linarith [hx.1]

private theorem negative_hit (ht : τ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ico 0 τ)
    (hk : 0 < k) (hy : y ∈ Set.Ico 0 τ) (he : x + k * -τ = y - 1) :
    FirstHit (-τ) τ x k y := by
  refine ⟨hk, hy, ?_, fun i hi hik => ?_⟩
  · rw [he, Int.fract_sub_one]
    exact Int.fract_eq_self.mpr ⟨hy.1, hy.2.trans ht.2⟩
  · obtain ⟨h₁, h₂⟩ := early_bounds ht.1 hi hik
    rw [← Int.fract_add_one, Int.fract_eq_self.mpr
      ⟨by linarith [hy.1, ht.1], by linarith [hx.2]⟩]
    linarith [hy.1]

/-- The carry for a positive rotation is determined by the lower cut. -/
theorem Digit.forward (d : Digit a τ σ) (hu : u ∈ Set.Ico 0 1) :
    FirstHit τ τ (τ * u) (if u < σ then a + 1 else a) (τ * Int.fract (u + -σ)) := by
  refine positive_hit d.small (scaled_mem d.small.1 hu)
    (by split <;> first | exact d.pos | exact Nat.succ_pos _)
    (scaled_fract_mem d.small.1 _) ?_
  split
  next h =>
    rw [← Int.fract_add_one, Int.fract_eq_self.mpr
      ⟨by linarith [hu.1, d.tail.2], by linarith⟩, Nat.cast_add, Nat.cast_one]
    linear_combination d.eq
  next h =>
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith [hu.2, d.tail.1]⟩]
    linear_combination d.eq

/-- The carry for a negative rotation includes the upper cut itself. -/
theorem Digit.backward (d : Digit a τ σ) (hu : u ∈ Set.Ico 0 1) :
    FirstHit (-τ) τ (τ * u) (if u + σ < 1 then a else a + 1) (τ * Int.fract (u + σ)) := by
  refine negative_hit d.small (scaled_mem d.small.1 hu)
    (by split <;> first | exact d.pos | exact Nat.succ_pos _)
    (scaled_fract_mem d.small.1 _) ?_
  split
  next h =>
    rw [Int.fract_eq_self.mpr ⟨by linarith [hu.1, d.tail.1], h⟩]
    linear_combination -d.eq
  next h =>
    rw [← Int.fract_sub_one, Int.fract_eq_self.mpr
      ⟨by linarith, by linarith [hu.2, d.tail.2]⟩, Nat.cast_add, Nat.cast_one]
    linear_combination -d.eq

theorem Digit.induces (d : Digit a τ σ) : Induces τ τ (-σ) :=
  ⟨⟨d.small.1, d.small.2.le⟩, fun _ hu => ⟨_, d.forward hu⟩⟩

theorem Digit.induces_neg (d : Digit a τ σ) : Induces (-τ) τ σ :=
  ⟨⟨d.small.1, d.small.2.le⟩, fun _ hu => ⟨_, d.backward hu⟩⟩

private theorem advance (x τ : ℝ) (k i : ℕ) :
    Int.fract (x + (↑(k + i) : ℝ) * τ) =
      Int.fract (Int.fract (x + k * τ) + i * τ) := by
  rw [Int.fract_fract_add, Nat.cast_add, add_mul, add_assoc]

private theorem FirstHit.append {z : ℝ} {m : ℕ} (h : FirstHit τ s x k y)
    (hrs : r ≤ s) (hry : r ≤ y) (g : FirstHit τ r y m z) : FirstHit τ r x (k + m) z := by
  refine ⟨Nat.add_pos_left h.pos _, g.mem, by rw [advance, h.hit, g.hit], fun i hi him => ?_⟩
  rcases lt_or_ge i k with hik | hik
  · exact hrs.trans (h.before i hi hik)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [Nat.add_zero, h.hit]
  rw [advance, h.hit]
  exact g.before j hj (Nat.lt_of_add_lt_add_left him)

/-- Lift an inner first hit through every intervening visit to the outer interval. -/
theorem Induces.lift_hit (d : Induces τ s σ) (hr : r ∈ Set.Ioc 0 1) (hx : x ∈ Set.Ico 0 1)
    (g : FirstHit σ r x k y) : ∃ m, FirstHit τ (s * r) (s * x) m (s * y) := by
  have hs := d.scale.1
  have hrs := mul_le_of_le_one_right hs.le hr.2
  induction k generalizing x with
  | zero => exact False.elim (Nat.lt_irrefl _ g.pos)
  | succ k ih =>
    obtain ⟨m, h⟩ := d.lift x hx
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have he : Int.fract (x + σ) = y := by simpa using g.hit
      rw [he] at h
      refine ⟨m, h.pos, ?_, h.hit, fun i hi him => hrs.trans (h.before i hi him)⟩
      exact ⟨mul_nonneg hs.le g.mem.1, mul_lt_mul_of_pos_left g.mem.2 hs⟩
    · have h₁ : r ≤ Int.fract (x + σ) := by simpa using g.before 1 one_pos (by omega)
      have h₂ : FirstHit σ r (Int.fract (x + σ)) k y := by
        refine ⟨hk, g.mem, ?_, fun i _ hik => ?_⟩
        · have he := g.hit
          rw [Nat.add_comm, advance] at he
          simpa using he
        · have hb := g.before (1 + i) (by omega) (by omega)
          rw [advance] at hb
          simpa using hb
      obtain ⟨j, hj⟩ := ih ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h₂
      exact ⟨_, h.append hrs (mul_le_mul_of_nonneg_left h₁ hs.le) hj⟩

/-- Nested inductions multiply their spatial scales. -/
theorem Induces.trans (d : Induces τ s σ) (e : Induces σ r ρ) : Induces τ (s * r) ρ := by
  refine ⟨⟨mul_pos d.scale.1 e.scale.1, (mul_le_of_le_one_right d.scale.1.le
    e.scale.2).trans d.scale.2⟩,
    fun u hu => ?_⟩
  obtain ⟨_, h⟩ := e.lift u hu
  rw [mul_assoc, mul_assoc]
  exact d.lift_hit e.scale ⟨mul_nonneg e.scale.1.le hu.1,
    (mul_lt_of_lt_one_right e.scale.1 hu.2).trans_le e.scale.2⟩ h

end TDCSG.Suspension

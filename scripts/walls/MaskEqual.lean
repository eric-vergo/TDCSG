/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

open TDCSG.Walls Finset

-- The coefficients have arbitrary phases on an unevenly spaced support.
example {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖c z + Complex.I * c (z - 1) - c (z - 3)‖ ≤ ε)
    (x : ℂ) : ‖c x‖ ^ 3 ≤ 2 * ε * M ^ 2 := by
  have h := MaskEqual.off_progression (a := 0) (b := 1) (d := 3)
    (u := 1) (v := Complex.I) (w := -1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp) (by simp) hc hm
    (fun z ↦ by simpa [sub_eq_add_neg] using he z) x
  simpa using h

-- A noncollinear configuration also has no midpoint.
example {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖c z + c (z - 1) + c (z - Complex.I)‖ ≤ ε)
    (x : ℂ) : ‖c x‖ ^ 3 ≤ 2 * ε * M ^ 2 := by
  have h := MaskEqual.off_progression (a := 0) (b := 1) (d := Complex.I)
    (u := 1) (v := 1) (w := 1) (by norm_num)
    (fun h ↦ by norm_num at *; have := congrArg Complex.im h; norm_num at this)
    (fun h ↦ by have := congrArg Complex.im h; norm_num at this)
    (fun h ↦ by have := congrArg Complex.re h; norm_num at this)
    rfl rfl hc hm (fun z ↦ by simpa using he z) x
  simpa using h

-- The middle position gives a zero step in the cubic identity.
example {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖MaskPower.mask {0, 1, 2} (fun _ ↦ 1) c z‖ ≤ ε)
    (x : ℂ) : ‖c x‖ ^ 3 ≤ 3 * ε * M ^ 2 := by
  have h := MaskEqual.equal_bound (a := 0) (b := 1) (d := 2)
    (by norm_num) (by norm_num) (by norm_num) hc hm rfl rfl he (t := 2) (by simp) x
  simpa using h

-- Four nonzero taps at the boundary of dominance.
example {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖MaskPower.mask {0, 1, 3, 7} (fun z ↦ if z = 0 then 3 else -1) c z‖ ≤ ε)
    (x : ℂ) : 3 * ‖c x‖ ^ 3 ≤ ε * M ^ 2 := by
  have h := MaskEqual.dominant (t := 0) (s := {0, 1, 3, 7}) (by simp) hc hm
    (w := fun z ↦ if z = 0 then 3 else -1)
    (by rw [erase_insert (by norm_num)]; norm_num) he x
  simpa using h

-- A linear bound already fails for one fixed, equal-modulus, unevenly spaced mask.
example : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ‖ω ^ 2‖ = 1 ∧
    ∀ K : ℝ, 0 < K → ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧
      Summable c ∧ (∑' z, ‖c z‖) ≤ 1 ∧
      (∀ z, ‖c z + ω * c (z - 1) + ω ^ 2 * c (z - 3)‖ ≤ ε) ∧ K * ε < ‖c 0‖ := by
  obtain ⟨ω, hω, _, h⟩ := MaskEqual.equal_lower
  exact ⟨ω, hω, by rw [norm_pow, hω, one_pow], h⟩

-- If all three coincide, even a point mass can vanish from every reading.
example : ∃ (ω : ℂ) (c : ℂ → ℂ), ‖ω‖ = 1 ∧ Summable c ∧ c 0 ≠ 0 ∧
    ∀ z, c z + ω * c z + ω ^ 2 * c z = 0 := by
  obtain ⟨ω, hω, h, _⟩ := MaskEqual.equal_lower
  let c (z : ℂ) := if z = 0 then (1 : ℂ) else 0
  exact ⟨ω, c, hω, summable_of_ne_finset_zero (s := {0}) (by simp [c]), by simp [c],
    fun z ↦ by linear_combination c z * h⟩

#print axioms TDCSG.Walls.MaskEqual.moves
#print axioms TDCSG.Walls.MaskEqual.transfer
#print axioms TDCSG.Walls.MaskEqual.pair_transfer
#print axioms TDCSG.Walls.MaskEqual.dominant
#print axioms TDCSG.Walls.MaskEqual.dominant_attained
#print axioms TDCSG.Walls.MaskEqual.equal
#print axioms TDCSG.Walls.MaskEqual.off_progression
#print axioms TDCSG.Walls.MaskEqual.equal_bound
#print axioms TDCSG.Walls.MaskEqual.equal_lower

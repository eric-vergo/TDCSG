/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FoldedWalk

/-!
# Contracting sums of rotated switch blocks

A finite list of rotated copies of one closed-label block gives an infinite orbit
when its total multiplier has norm strictly between zero and one. A geometric
series bounds the disk needed by every intermediate visit.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius.SwitchSubstitution

open FoldedWalk

/-- Every rotated copy of the displacement can be replayed from an arbitrary
offset with that offset added to the radius budget. -/
def Copies (n : ℕ) (R : ℝ) (d : ℂ) : Prop :=
  ∀ (j : ℕ) (y : ℂ), ∃ w : List ℕ, FoldedWalk.WordValid n (R + ‖y‖) w y ∧
    word n w y = y + zeta n ^ j * d

/-- The sum of the rotations. The list is in reverse execution order. -/
noncomputable def mult (n : ℕ) (l : List ℕ) : ℂ := (l.map (fun j ↦ zeta n ^ j)).sum

/-- Maximum norm of the sum of the rotations preceding any one copy. -/
noncomputable def cost (n : ℕ) : List ℕ → ℝ
  | [] => 0
  | _ :: l => max ‖mult n l‖ (cost n l)

variable {n : ℕ} {R S : ℝ} {d : ℂ}

private theorem cost_nonneg (n : ℕ) (l : List ℕ) : 0 ≤ cost n l := by
  cases l with
  | nil => exact le_rfl
  | cons j l => exact (norm_nonneg _).trans (le_max_left ..)

private theorem valid_mono {l : List ℕ} {y : ℂ} (h : FoldedWalk.WordValid n R l y)
    (hrs : R ≤ S) : FoldedWalk.WordValid n S l y := by
  induction l generalizing y with
  | nil => exact le_trans h hrs
  | cons _ _ ih => exact ⟨h.1.trans hrs, ih h.2⟩

private theorem valid_append {l t : List ℕ} {y : ℂ} (h : FoldedWalk.WordValid n R l y)
    (ht : FoldedWalk.WordValid n R t (word n l y)) :
    FoldedWalk.WordValid n R (l ++ t) y ∧ word n (l ++ t) y = word n t (word n l y) := by
  induction l generalizing y with
  | nil => exact ⟨ht, rfl⟩
  | cons _ _ ih =>
    obtain ⟨hw, he⟩ := ih h.2 ht
    exact ⟨⟨h.1, hw⟩, he⟩

/-- Two switches realize a difference of roots, including the intermediate visit. -/
theorem copies_pair (n k : ℕ) :
    Copies n (max 1 ‖zeta n ^ k - 1‖) (zeta n ^ k - 1) := by
  intro j y
  refine ⟨[j, j + k], ?_, ?_⟩
  · simp only [wordValid_cons, step_apply, wordValid_nil]
    refine ⟨le_add_of_nonneg_left ((zero_le_one).trans (le_max_left ..)), ?_, ?_⟩
    · apply (norm_sub_le ..).trans
      simp only [norm_pow, zeta, Letter.norm_factor, one_pow]
      exact add_le_add_left (le_max_left ..) _
    · rw [show zeta n ^ (j + k) - (zeta n ^ j - y) =
        zeta n ^ j * (zeta n ^ k - 1) + y by rw [pow_add]; ring]
      apply (norm_add_le ..).trans
      simp only [norm_mul, norm_pow, zeta, Letter.norm_factor, one_pow, one_mul]
      exact add_le_add_left (le_max_right ..) _
  · simp only [word_cons, step_apply, word_nil, pow_add]
    ring

/-- Substitution of a list of rotations, with a charge only for offsets at
the starts of copies. -/
theorem Copies.expand (h : Copies n R d) (hR : 0 ≤ R) (l : List ℕ) :
    Copies n (R + cost n l * ‖d‖) (mult n l * d) := by
  induction l with
  | nil =>
    intro j y
    exact ⟨[], by simp [cost, hR], by simp [mult]⟩
  | cons i l ih =>
    intro j y
    obtain ⟨w, hw, he⟩ := ih j y
    obtain ⟨v, hv, hf⟩ := h (j + i) (word n w y)
    have h₁ : R + cost n l * ‖d‖ + ‖y‖ ≤ R + cost n (i :: l) * ‖d‖ + ‖y‖ := by
      rw [cost]
      gcongr
      exact le_max_right ..
    have h₂ : R + ‖word n w y‖ ≤ R + cost n (i :: l) * ‖d‖ + ‖y‖ := by
      rw [he, cost]
      have hb := norm_add_le y (zeta n ^ j * (mult n l * d))
      rw [norm_mul, norm_pow, show ‖zeta n‖ = 1 from Letter.norm_factor .., one_pow,
        one_mul, norm_mul] at hb
      linarith only [hb, mul_le_mul_of_nonneg_right
        (le_max_left ‖mult n l‖ (cost n l)) (norm_nonneg d)]
    obtain ⟨hu, hg⟩ := valid_append (valid_mono hw h₁) (valid_mono hv h₂)
    refine ⟨w ++ v, hu, ?_⟩
    rw [hg, hf, he, pow_add, show mult n (i :: l) = zeta n ^ i + mult n l by simp [mult]]
    ring

private theorem iterate_copies (h : Copies n R d) (hR : 0 ≤ R) {l : List ℕ}
    (hc : ‖mult n l‖ < 1) (m : ℕ) :
    Copies n (R + cost n l * ‖d‖ / (1 - ‖mult n l‖)) (mult n l ^ m * d) := by
  let c := mult n l
  let B := cost n l * ‖d‖ / (1 - ‖c‖)
  have hb : 0 ≤ B := div_nonneg (mul_nonneg (cost_nonneg ..) (norm_nonneg _))
    (sub_nonneg.mpr hc.le)
  have aux (i : ℕ) : Copies n (R + B * (1 - ‖c‖ ^ i)) (c ^ i * d) := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      have hi : 0 ≤ R + B * (1 - ‖c‖ ^ i) :=
        add_nonneg hR (mul_nonneg hb (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hc.le)))
      have he : B * (1 - ‖c‖) = cost n l * ‖d‖ :=
        div_mul_cancel₀ _ (sub_pos.mpr hc).ne'
      rw [pow_succ' c, mul_assoc]
      convert ih.expand hi l using 1
      rw [norm_mul, norm_pow, pow_succ]
      linear_combination ‖c‖ ^ i * he
  intro j y
  obtain ⟨w, hw, he⟩ := aux m j y
  refine ⟨w, valid_mono hw ?_, he⟩
  change R + B * (1 - ‖c‖ ^ m) + ‖y‖ ≤ R + B + ‖y‖
  linarith only [mul_nonneg hb (pow_nonneg (norm_nonneg c) m)]

/-- A contracting list and one nonzero displacement give infinitely many
distinct reachable scaled endpoints in the symmetrized orbit. -/
theorem Copies.infinite_orbit (h : Copies n R d) (hn : n ≠ 0) (hR : 0 ≤ R) (hd : d ≠ 0)
    {l : List ℕ} (hp : 0 < ‖mult n l‖) (hc : ‖mult n l‖ < 1) :
    let r := 2 * (R + cost n l * ‖d‖ / (1 - ‖mult n l‖))
    (orbit n n r r leftCenter).Infinite := by
  intro r
  let f (i : ℕ) := physical (mult n l ^ i * d)
  have hmem : range f ⊆ symmetrizedOrbit n r leftCenter := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw, he⟩ := iterate_copies h hR hc i 0 0
    simp only [pow_zero, one_mul, zero_add] at he
    rw [norm_zero, add_zero] at hw
    change physical (mult n l ^ i * d) ∈ _
    rw [← he]
    refine word_mem_symmetrizedOrbit hn ?_ ?_
    · simpa only [r, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using hw
    · rw [show physical 0 = leftCenter by simp [physical, leftCenter]]
      exact mem_iUnion₂.mpr ⟨_, mem_insert _ _, mem_orbit_self ..⟩
  have hi : Function.Injective f := by
    intro i j hij
    have he : mult n l ^ i * d = mult n l ^ j * d := by
      unfold f physical at hij
      linear_combination (1 / 2 : ℂ) * hij
    have he' := congrArg norm (mul_right_cancel₀ hd he)
    rw [norm_pow, norm_pow] at he'
    exact (pow_right_strictAnti₀ hp hc).injective he'
  intro hf
  exact infinite_range_of_injective hi ((finite_symmetrizedOrbit hn hf).subset hmem)

end TDCSG.CriticalRadius.SwitchSubstitution

end

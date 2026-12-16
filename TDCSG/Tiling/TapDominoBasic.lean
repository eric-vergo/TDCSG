/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.ArcGridSpan
import all TDCSG.Tiling.PatternSynthesisBasic

/-! # Distinct cuts forced by a maximal mechanical table -/

@[expose] public section

open TDCSG.CriticalRadius.Sturmian TDCSG.Tensor.CrossingPower
open TDCSG.Tiling.ArcTest TDCSG.Tiling.ArcGrid TDCSG.Tiling.PatternSynthesis

namespace TDCSG.Tiling.TapDomino

variable {m p q B : ℕ} {a : ℝ} {tap : Fin m → ℕ} {T : Fin (2 * m) → Word m}

/-- Each tap contributes its time and its immediate successor. -/
def edge (tap : Fin m → ℕ) (e : Fin m × Fin 2) : ℕ := tap e.1 + e.2.val

/-- Every reading is attained at the phase of a cut, including ties. -/
theorem read_at_cut (hm : 0 < m) (a x : ℝ) (tap : Fin m → ℕ) :
    ∃ e, ∀ j, bit a (-(edge tap e * a)) (tap j) = bit a x (tap j) := by
  classical
  let e₀ : Fin m × Fin 2 := (⟨0, hm⟩, 0)
  let c := edge tap e₀ * a
  let cut := fun e ↦ Int.fract (-(edge tap e * a - c))
  let u := Int.fract (x + c)
  let S := Finset.univ.filter fun e ↦ cut e ≤ u
  have h₀ : cut e₀ = 0 := by simp [cut, c]
  have hS : e₀ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h₀.symm ▸ Int.fract_nonneg (x + c)⟩
  obtain ⟨e, he, hmax⟩ := S.exists_max_image cut ⟨e₀, hS⟩
  have hf (d : Fin m × Fin 2) :
      ⌊u - c + edge tap d * a⌋ = ⌊cut e - c + edge tap d * a⌋ := by
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, add_sub_assoc, add_sub_assoc]
    exact same_floor (Int.fract_nonneg _) (Finset.mem_filter.mp he).2 (Int.fract_lt_one _)
      fun hd ↦ hmax d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  refine ⟨e, fun j ↦ ?_⟩
  rw [normalize x a c, normalize (-(edge tap e * a)) a c,
    show -(edge tap e * a) + c = -(edge tap e * a - c) by ring]
  change bit a (cut e - c) (tap j) = bit a (u - c) (tap j)
  have h₁ := hf (j, 1)
  have h₂ := hf (j, 0)
  simp only [edge, Fin.val_one, Fin.val_zero, add_zero] at h₁ h₂
  rw [bit, bit, h₁, h₂]

/-- Maximality forces different readings at all the indexed endpoints. -/
theorem cut_words_injective (hm : 0 < m) (hi : Function.Injective T) (h : ReadsAt T a tap) :
    Function.Injective (fun e j ↦ bit a (-(edge tap e * a)) (tap j)) := by
  let f := fun e j ↦ bit a (-(edge tap e * a)) (tap j)
  have hl (i) : ∃ e, f e = T i := by
    obtain ⟨x, hx⟩ := h i
    obtain ⟨e, he⟩ := read_at_cut hm a x tap
    exact ⟨e, funext fun j ↦ (he j).trans (hx j)⟩
  choose s hs using hl
  have hinj : Function.Injective s := fun i k he ↦
    hi ((hs i).symm.trans ((congrArg f he).trans (hs k)))
  have hb := (Fintype.bijective_iff_injective_and_card s).mpr ⟨hinj, by simp [Nat.mul_comm]⟩
  intro e d
  obtain ⟨i, rfl⟩ := hb.2 e
  obtain ⟨k, rfl⟩ := hb.2 d
  exact fun he ↦ congrArg s (hi ((hs i).symm.trans (he.trans (hs k))))

/-- No two tap or successor times give the same phase cut modulo one. -/
theorem cuts_injective (hm : 0 < m) (hi : Function.Injective T) (h : ReadsAt T a tap) :
    Function.Injective (fun e ↦ Int.fract (-(edge tap e * a))) := by
  intro e d he
  apply cut_words_injective hm hi h
  funext j
  dsimp only at he ⊢
  have hn (y) : bit a y (tap j) = bit a (Int.fract y) (tap j) := by
    simpa using normalize y a 0 (tap j)
  rw [hn, hn (-(edge tap d * a)), he]

/-- All real slopes obey the same lower bound, with no phase ordering assumed. -/
theorem span_ge (hm : 0 < m) (hi : Function.Injective T) (h : ReadsAt T a tap)
    (hs : SpanLE tap B) : 2 * m - 2 ≤ B := by
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_min_image tap ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f (e : Fin m × Fin 2) : Fin (B + 2) :=
    ⟨edge tap e - tap k, by unfold edge; have := hs e.1 k; omega⟩
  have hf : Function.Injective f := by
    intro e d he
    have he' : edge tap e - tap k = edge tap d - tap k := congrArg Fin.val he
    have hd (u) : tap k ≤ edge tap u :=
      (hk u.1 (Finset.mem_univ _)).trans (Nat.le_add_right _ _)
    have h₁ := hd e
    have h₂ := hd d
    apply cuts_injective hm hi h
    dsimp only
    rw [show edge tap e = edge tap d by omega]
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  omega

/-- Rational readings require disjoint cyclic dominoes even for an unreduced denominator. -/
theorem residues_injective (hm : 0 < m) (hi : Function.Injective T) (hq : 0 < q)
    (h : ReadsAt T ((p : ℝ) / q) tap) :
    Function.Injective (fun e ↦ edge tap e % q) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have he (n : ℕ) :
      Int.fract (-(n * ((p : ℝ) / q))) = Int.fract (-(↑(n % q) * ((p : ℝ) / q))) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨-(↑(n / q : ℕ) * (p : ℤ)), ?_⟩
    have en : (↑(n % q) : ℝ) + q * ↑(n / q) = n := by exact_mod_cast Nat.mod_add_div n q
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]
    rw [← en]
    field_simp
    ring
  intro e d hed
  apply cuts_injective hm hi h
  dsimp only at hed ⊢
  rw [he, he (edge tap d), hed]

end TDCSG.Tiling.TapDomino

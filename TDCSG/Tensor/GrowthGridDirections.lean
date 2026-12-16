/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.GrowthGridCount
public import TDCSG.Tensor.CapacitySynthesisBasic
import Mathlib.Data.Finset.Sort

/-! # A movable bank from a pair of opposite lattice squares -/

@[expose] public noncomputable section

open Finset

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthGrid

variable {N w : ℕ} {u v : ℂ}

/-- The lattice point in the chosen basis. -/
def point (u v : ℂ) (p : ℕ × ℕ) : ℂ := p.1 • u + p.2 • v

private theorem right (hu : 0 ≤ u.re) (hv : 0 ≤ v.re)
    (hd : u.re * v.im - u.im * v.re ≠ 0) {p : ℕ × ℕ} (hp : p ∈ box N) :
    0 < (point u v p).re := by
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  have ha' : 0 < (p.1 : ℝ) := by exact_mod_cast (mem_Icc.mp ha).1
  have hb' : 0 < (p.2 : ℝ) := by exact_mod_cast (mem_Icc.mp hb).1
  simp only [point, nsmul_eq_mul, Complex.add_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  rcases hu.eq_or_lt with h | h
  · have h' : 0 < v.re := hv.lt_of_ne (fun he ↦ hd (by rw [← h, ← he]; ring))
    positivity
  · positivity

private theorem reduced {a b c d : ℕ} (ha : 0 < a)
    (h : Nat.Coprime a b) (h' : Nat.Coprime c d) (he : a * d = b * c) :
    a = c ∧ b = d := by
  have hac : a ∣ c := h.dvd_of_dvd_mul_left (he ▸ dvd_mul_right a d)
  have hca : c ∣ a := h'.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left c b)
  obtain rfl := Nat.dvd_antisymm hac hca
  rw [mul_comm b] at he
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left ha he).symm⟩

private theorem distinct (hu : 0 ≤ u.re) (hv : 0 ≤ v.re)
    (hd : u.re * v.im - u.im * v.re ≠ 0) :
    Set.InjOn (fun p ↦ (point u v p).im / (point u v p).re) (primitivePairs N) := by
  intro p hp q hq he
  obtain ⟨hp, hp'⟩ := mem_filter.mp hp
  obtain ⟨hq, hq'⟩ := mem_filter.mp hq
  have hx := (div_eq_div_iff (right hu hv hd hp).ne' (right hu hv hd hq).ne').mp he
  have hy : ((p.1 : ℝ) * q.2 - p.2 * q.1) * (u.re * v.im - u.im * v.re) = 0 := by
    simp only [point, nsmul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hx
    linear_combination -hx
  have ht : p.1 * q.2 = p.2 * q.1 := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hd)
  have hr := reduced (mem_Icc.mp (mem_product.mp hp).1).1 hp' hq' ht
  exact Prod.ext hr.1 hr.2

/-- Sort by slope after placing the square in the open right half-plane. -/
private theorem directions (hu : 0 ≤ u.re) (hv : 0 ≤ v.re)
    (hd : u.re * v.im - u.im * v.re ≠ 0) (hc : 8 * w ≤ N ^ 2) :
    ∃ f : Fin (2 * w) → ℕ × ℕ, (∀ i, f i ∈ box N) ∧
      StrictMono fun i ↦ (point u v (f i)).im / (point u v (f i)).re := by
  let slope := fun p ↦ (point u v p).im / (point u v p).re
  let s := (primitivePairs N).image slope
  have hs : 2 * w ≤ s.card := by
    unfold s slope
    rw [card_image_of_injOn (distinct hu hv hd)]
    have := primitive_count N
    omega
  let e := s.orderEmbOfFin rfl
  have H (i : Fin (2 * w)) : ∃ p ∈ primitivePairs N, slope p = e (i.castLE hs) :=
    mem_image.mp (s.orderEmbOfFin_mem rfl _)
  choose f hf hf' using H
  refine ⟨f, fun i ↦ (mem_filter.mp (hf i)).1, ?_⟩
  intro i j hij
  change slope (f i) < slope (f j)
  rw [hf', hf']
  exact e.strictMono (Fin.strictMono_castLE hs hij)

/-- A right-facing square and its negative supply all switch orders at the given width. -/
theorem bank_of_box {S : Set ℂ} (hu : 0 ≤ u.re) (hv : 0 ≤ v.re)
    (hd : u.re * v.im - u.im * v.re ≠ 0)
    (hs : ∀ p ∈ box N, point u v p ∈ S ∧ -point u v p ∈ S)
    (hw : 0 < w) (hc : 8 * w ≤ N ^ 2) : Bank S w := by
  obtain ⟨f, hf, hsl⟩ := directions hu hv hd hc
  let p := fun i ↦ point u v (f i)
  let a := fun x : Fin (2 * w) × Bool ↦ if x.2 then -p x.1 else p x.1
  refine ⟨a, ?_, fun e v₀ ↦ ?_⟩
  · rintro ⟨i, _ | _⟩
    · exact (hs _ (hf i)).1
    · exact (hs _ (hf i)).2
  have he : a ∘ linkLabel e v₀ = antipodal e v₀ p := by
    funext x
    simp [a, linkLabel, antipodal]
  rw [he]
  exact (stable_antipodal hw e v₀ (fun i ↦ right hu hv hd (hf i)) hsl).movable

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthGrid

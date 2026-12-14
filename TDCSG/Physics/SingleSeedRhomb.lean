/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SingleSeed
import TDCSG.CriticalRadius.Five.Labels
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# A scale obstruction for rhombs from the origin

For an orbit starting at zero, the four corners of a rhomb in fivefold directions
must have the same affine class. In particular, halving a golden-deflated
module unit gives a side that cannot occur in any such rhomb.
-/

@[expose] public section

open Set
open scoped goldenRatio

namespace TDCSG.Five

open Cyc

local notation "E" => embed pointE
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

private theorem zeta_mem_adjoin : zeta ∈ O := Algebra.subset_adjoin (mem_singleton zeta)

private theorem dir_mem_adjoin (i : Fin 5) : dir i ∈ O := pow_mem zeta_mem_adjoin _

private theorem pointE_mem_adjoin : E ∈ O := by
  have he : E = zeta - zeta ^ 2 := by simp [embed, pointE, sub_eq_add_neg]
  rw [he]
  exact sub_mem zeta_mem_adjoin (pow_mem zeta_mem_adjoin _)

private theorem half_not_mem_adjoin : (1 / 2 : ℂ) ∉ O := by
  intro hx
  have hζ : IsIntegral ℤ zeta := by
    refine ⟨Polynomial.X ^ 5 - Polynomial.C 1, Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [zeta_pow_five]
  have hI : O ≤ integralClosure ℤ ℂ := Algebra.adjoin_le fun x hx ↦ by
    rw [mem_singleton_iff.mp hx]
    exact hζ
  have h : IsIntegral ℤ (((1 / 2 : ℚ) : ℂ)) := by
    push_cast
    exact hI hx
  obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.integer_of_integral (isIntegral_ratCast_iff.mp h)
  have he : (2 : ℚ) * n = 1 := by
    change (n : ℚ) = 1 / 2 at hn
    rw [hn]
    norm_num
  have he' : 2 * n = 1 := by exact_mod_cast he
  omega

private noncomputable def translationModule : AddSubgroup ℂ where
  carrier := {v | ∃ x ∈ O, v = 2 * E * x}
  zero_mem' := ⟨0, zero_mem _, by rw [mul_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, by rw [mul_add]⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, neg_mem hx, by rw [mul_neg]⟩

private theorem mul_mem_translationModule {d w : ℂ} (hw : w ∈ O) (hd : d ∈ translationModule) :
    w * d ∈ translationModule := by
  obtain ⟨x, hx, rfl⟩ := hd
  exact ⟨w * x, mul_mem hw hx, by ring⟩

private theorem twice_affine_diff_mem {i j : Fin 5} {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O)
    {b c : ℂ} (hb : b = dir i - 1 + 2 * E * x) (hc : c = dir j - 1 + 2 * E * y) :
    2 * (b - c) ∈ translationModule := by
  have hd (i : Fin 5) : ∃ a ∈ O, dir i - 1 = E * a := by
    let g := ∑ k ∈ Finset.range (i : ℕ), zeta ^ k
    have hg : g ∈ O := sum_mem fun k _ ↦ pow_mem zeta_mem_adjoin _
    refine ⟨-(zeta ^ 4 * g), neg_mem (mul_mem (pow_mem zeta_mem_adjoin _) hg), ?_⟩
    have hE : E = zeta * (1 - zeta) := by simp [embed, pointE]; ring
    have hunit : zeta * zeta ^ 4 = 1 := by rw [← pow_succ', zeta_pow_five]
    rw [dir, ← geom_sum_mul, ← show ∑ k ∈ Finset.range (i : ℕ), zeta ^ k = g from rfl, hE]
    calc
      g * (zeta - 1) = (zeta * zeta ^ 4) * g * (zeta - 1) := by rw [hunit, one_mul]
      _ = zeta * (1 - zeta) * -(zeta ^ 4 * g) := by ring
  obtain ⟨a, ha, hia⟩ := hd i
  obtain ⟨f, hf, hjf⟩ := hd j
  refine ⟨a - f + 2 * (x - y),
    add_mem (sub_mem ha hf) (mul_mem (ofNat_mem _ _) (sub_mem hx hy)), ?_⟩
  rw [hb, hc, hia, hjf]
  ring

private theorem same_class_diff {i : Fin 5} {x y b c : ℂ} (hx : x ∈ O) (hy : y ∈ O)
    (hb : b = dir i - 1 + 2 * E * x) (hc : c = dir i - 1 + 2 * E * y) :
    b - c ∈ translationModule :=
  ⟨x - y, sub_mem hx hy, by rw [hb, hc]; ring⟩

private theorem some_phase_eq {a b c d : Fin 5} {x : ℂ} (hx : x ∈ O)
    (h : dir a - dir b - dir c + dir d = 2 * x) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  by_contra! hne
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  let S : Finset (Fin 5) := {a, b, c, d}
  have hS : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  obtain ⟨m, hm⟩ : ∃ m, m ∉ S := by
    by_contra! h
    have he : S = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    simp [he] at hS
  have hfull : insert m S = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_insert_of_notMem hm, hS]
  have hs : ∑ i : Fin 5, dir i = 0 := by simpa [dir, Fin.sum_univ_five] using one_add_zeta_add
  rw [← hfull, Finset.sum_insert hm] at hs
  have hsum : ∑ i ∈ S, dir i = dir a + (dir b + (dir c + dir d)) := by
    simp [S, Finset.sum_insert, hab, hac, had, hbc, hbd, hcd]
  rw [hsum] at hs
  have hf : -dir m = 2 * (x + dir b + dir c) := by linear_combination -hs + h
  have hu : dir m * dir (-m) = 1 := by rw [← dir_add, add_neg_cancel, dir_zero]
  have he : (1 / 2 : ℂ) = -dir (-m) * (x + dir b + dir c) := by
    linear_combination -(dir (-m) / 2) * hf - hu / 2
  exact half_not_mem_adjoin (he ▸ mul_mem (neg_mem (dir_mem_adjoin _))
    (add_mem (add_mem hx (dir_mem_adjoin _)) (dir_mem_adjoin _)))

private theorem exists_inv_one_add_dir {j : Fin 5} (hj : j ≠ 0) :
    ∃ v ∈ O, v * (1 + dir j) = 1 := by
  have hne : dir j ≠ 1 := by
    intro he
    apply hj
    apply Fin.ext
    exact isPrimitiveRoot_zeta.pow_inj j.isLt (by decide : (0 : ℕ) < 5) (by simpa [dir] using he)
  have hpow : dir j ^ 5 = 1 := by rw [dir, ← pow_mul, mul_comm, pow_mul, zeta_pow_five, one_pow]
  have hsum := geom_sum_mul (dir j) 5
  rw [hpow, sub_self, mul_eq_zero] at hsum
  have hsum' := hsum.resolve_right (sub_ne_zero.mpr hne)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one] at hsum'
  refine ⟨-dir j - dir j ^ 3,
    sub_mem (neg_mem (dir_mem_adjoin j)) (pow_mem (dir_mem_adjoin j) _), ?_⟩
  linear_combination -hsum'

/-- The five affine classes of the zero seed are pairwise disjoint. -/
theorem affine_classes_zero_ne {i j : Fin 5} (hij : i ≠ j) {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O) :
    dir i - 1 + 2 * E * x ≠ dir j - 1 + 2 * E * y := by
  intro he
  obtain ⟨v, hv, hvinv⟩ := exists_inv_one_add_dir (sub_ne_zero.mpr hij)
  let a := dir (-j) * (E * (y - x)) + 1
  have ha : a ∈ O := add_mem (mul_mem (dir_mem_adjoin _) (mul_mem pointE_mem_adjoin
    (sub_mem hy hx))) (one_mem _)
  have hd : dir i - dir j = 2 * (E * (y - x)) := by linear_combination he
  have hsum : 1 + dir (i - j) = 2 * a := by
    rw [sub_eq_add_neg, dir_add]
    have hj : dir j * dir (-j) = 1 := by rw [← dir_add, add_neg_cancel, dir_zero]
    unfold a
    linear_combination dir (-j) * hd + hj
  have hhalf : (1 / 2 : ℂ) = v * a := by linear_combination v * hsum / 2 - hvinv / 2
  exact half_not_mem_adjoin (hhalf ▸ mul_mem hv ha)

/-- If all four corners are in the orbit of zero, both rhomb edges belong to the
translation module. The factor `±ζ^j` allows either orientation of each side. -/
theorem rhomb_edges_of_mem_orbit_zero {r : ℝ} {z d : ℂ} {j : Fin 5} (hj : j ≠ 0)
    {e : ℂ} (he : e = dir j * d ∨ e = -(dir j * d))
    (h₀ : z ∈ orbit 5 5 r r 0) (h₁ : z + d ∈ orbit 5 5 r r 0)
    (h₂ : z + e ∈ orbit 5 5 r r 0) (h₃ : z + d + e ∈ orbit 5 5 r r 0) :
    (∃ x ∈ O, d = 2 * E * x) ∧ ∃ y ∈ O, e = 2 * E * y := by
  obtain ⟨i₀, a, ha, hza⟩ := exists_affine_of_mem_orbit_zero h₀
  obtain ⟨i₁, b, hb, hzb⟩ := exists_affine_of_mem_orbit_zero h₁
  obtain ⟨i₂, c, hc, hzc⟩ := exists_affine_of_mem_orbit_zero h₂
  obtain ⟨i₃, f, hf, hzf⟩ := exists_affine_of_mem_orbit_zero h₃
  have hpoly : dir i₀ - dir i₁ - dir i₂ + dir i₃ = 2 * (E * (b + c - a - f)) := by
    simp only [dir]
    linear_combination -hza + hzb + hzc - hzf
  have hpair := some_phase_eq (mul_mem pointE_mem_adjoin (sub_mem (sub_mem (add_mem hb hc) ha) hf))
    hpoly
  have htwice : 2 * d ∈ translationModule := by
    convert twice_affine_diff_mem hb ha hzb hza using 1
    ring
  obtain ⟨v, hv, hvinv⟩ := exists_inv_one_add_dir hj
  have hrot (hd : d ∈ translationModule) : dir j * d ∈ translationModule :=
    mul_mem_translationModule (dir_mem_adjoin j) hd
  have hfrome (he' : e ∈ translationModule) : d ∈ translationModule := by
    have hrd : dir j * d ∈ translationModule := by
      rcases he with rfl | rfl
      · exact he'
      · simpa using translationModule.neg_mem he'
    have hh := mul_mem_translationModule (dir_mem_adjoin (-j)) hrd
    rwa [← mul_assoc, ← dir_add, neg_add_cancel, dir_zero, one_mul] at hh
  have hdiag (h : d + e ∈ translationModule ∨ d - e ∈ translationModule) :
      d ∈ translationModule := by
    have hadd : d + dir j * d ∈ translationModule := by
      rcases he with rfl | rfl <;> rcases h with h | h
      · exact h
      · convert translationModule.sub_mem htwice h using 1
        ring
      · convert translationModule.sub_mem htwice h using 1
        ring
      · simpa only [sub_neg_eq_add] using h
    rw [← one_add_mul] at hadd
    have hh := mul_mem_translationModule hv hadd
    rwa [← mul_assoc, hvinv, one_mul] at hh
  have hd : d ∈ translationModule := by
    rcases hpair with hij | hij | hij | hij | hij | hij
    · subst i₁
      convert same_class_diff hb ha hzb hza using 1
      ring
    · subst i₂
      apply hfrome
      convert same_class_diff hc ha hzc hza using 1
      ring
    · subst i₃
      apply hdiag ∘ Or.inl
      convert same_class_diff hf ha hzf hza using 1
      ring
    · subst i₂
      apply hdiag ∘ Or.inr
      convert same_class_diff hb hc hzb hzc using 1
      ring
    · subst i₃
      apply hfrome
      convert same_class_diff hf hb hzf hzb using 1
      ring
    · subst i₃
      convert same_class_diff hf hc hzf hzc using 1
      ring
  refine ⟨hd, ?_⟩
  rcases he with rfl | rfl
  · exact hrot hd
  · exact translationModule.neg_mem (hrot hd)

/-- Half of a golden-deflated edge cannot occur in an orbit rhomb at any radius.
The base edge may point along any of the ten oriented directions. -/
theorem half_chordScale_rhomb_not_subset_orbit_zero {r : ℝ} (k : ℕ) (i : Fin 5)
    (forward : Bool) {z : ℂ} {j : Fin 5} (hj : j ≠ 0) {e : ℂ} :
    let d := if forward then dir i * (chordScale k / 2) else -(dir i * (chordScale k / 2))
    e = dir j * d ∨ e = -(dir j * d) →
      ¬ ({z, z + d, z + e, z + d + e} : Set ℂ) ⊆ orbit 5 5 r r 0 := by
  dsimp only
  intro he h
  have hd : (if forward then dir i * (chordScale k / 2) else -(dir i * (chordScale k / 2))) ∈
      translationModule := (rhomb_edges_of_mem_orbit_zero (z := z) hj he (h (by simp))
        (h (by simp)) (h (by simp)) (h (by simp))).1
  have hdir : dir i * (chordScale k / 2) ∈ translationModule := by
    cases forward
    · exact translationModule.neg_mem_iff.mp hd
    · exact hd
  have hscaleMem := mul_mem_translationModule (dir_mem_adjoin (-i)) hdir
  rw [← mul_assoc, ← dir_add, neg_add_cancel, dir_zero, one_mul] at hscaleMem
  obtain ⟨x, hx, hscale⟩ := hscaleMem
  have hφ : (φ : ℂ) ∈ O := by
    rw [← neg_neg (φ : ℂ), ← zeta_sq_add_zeta_cube]
    exact neg_mem (add_mem (pow_mem zeta_mem_adjoin _) (pow_mem zeta_mem_adjoin _))
  have hunit : (φ : ℂ) * ((φ - 1 : ℝ) : ℂ) = 1 := by
    norm_cast
    linear_combination Real.goldenRatio_sq
  have hE : 2 * E ≠ 0 := mul_ne_zero two_ne_zero embed_pointE_ne_zero
  have hhalf : (1 / 2 : ℂ) = (φ : ℂ) ^ k * x := by
    apply mul_left_cancel₀ hE
    rw [← mul_left_comm ((φ : ℂ) ^ k), ← hscale, chordScale]
    calc
      2 * E * (1 / 2) = ((φ : ℂ) * ((φ - 1 : ℝ) : ℂ)) ^ k * (2 * E) / 2 := by
        rw [hunit, one_pow, one_mul]
        ring
      _ = (φ : ℂ) ^ k * (((↑(φ - 1 : ℝ)) ^ k * (2 * E)) / 2) := by rw [mul_pow]; ring
  exact half_not_mem_adjoin (hhalf ▸ mul_mem (pow_mem hφ _) hx)

end TDCSG.Five

end

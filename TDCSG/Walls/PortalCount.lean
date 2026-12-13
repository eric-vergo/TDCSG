/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Portal
import TDCSG.CriticalRadius.Five
import TDCSG.Physics.Lattice
import Mathlib.Order.Interval.Set.Card

/-!
# Counting points near critical cuts

* A universal constant `C` bounds the cardinality of `portalStrip x lo hi M` by
  `C * (hi - lo + 2).toNat * (M + 2)`.
* For every positive integer `H` there is a single positive tolerance `ε` such that
  `portalBad x ε lo hi M` has at most `80 * (M / H + 1)` points, for all centres,
  levels and budgets.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

local notation "R" => criticalRadius 5

private def differences (H : ℕ) : Set Label :=
  {a | weight a = 0 ∧ a 0 = 0 ∧ |a 1| ≤ (H : ℤ) ∧ ‖proj a‖ ≤ 3}

private theorem neighbour_bound {a : Label} (hw : weight a = 0) (hp : ‖proj a‖ ≤ 3)
    {H : ℕ} (i : Fin 5) (hi : |a i| ≤ (H : ℤ)) :
    |a (i + 1) + a (i - 1)| ≤ 3 + 2 * (H : ℤ) := by
  have hh : |(a i : ℝ)| ≤ H := by exact_mod_cast hi
  have hc : 1 ≤ φ - 1 / 2 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have he := re_proj_mul_conj_dir a hw i
  have hproj : |(proj a * conj (dir i)).re| ≤ 3 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_dir, mul_one]
    exact hp
  have hs : |(a (i + 1) : ℝ) + a (i - 1)| ≤ 3 + 2 * (H : ℝ) := by
    refine (le_mul_of_one_le_left (abs_nonneg _) hc).trans ?_
    rw [← abs_of_nonneg (show 0 ≤ φ - 1 / 2 by linarith), ← abs_mul,
      eq_sub_of_add_eq' he.symm]
    refine (abs_sub _ _).trans (add_le_add hproj ?_)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + φ / 2 by linarith)]
    exact mul_le_mul (by linarith [Real.goldenRatio_lt_two]) hh (abs_nonneg _) (by norm_num)
  exact_mod_cast hs

/-- Two bounded coordinates and bounded physical projection leave only finitely many
possibilities at weight zero. The argument uses two adjacent directions. -/
private theorem finite_differences (H : ℕ) : (differences H).Finite := by
  let B : ℤ := 6 + 6 * H
  refine (Finite.pi (ι := Fin 5) (fun _ ↦ finite_Icc (-B) B)).subset ?_
  rintro a ⟨hw, h₀, h₁, hp⟩ i _
  have h₄ : |a 1 + a 4| ≤ 3 + 2 * (H : ℤ) :=
    neighbour_bound hw hp 0 (by rw [h₀, abs_zero]; omega)
  have h₂ : |a 2 + a 0| ≤ 3 + 2 * (H : ℤ) := neighbour_bound hw hp 1 h₁
  rw [weight_apply, Fin.sum_univ_five] at hw
  rw [abs_le] at h₁ h₂ h₄
  rw [mem_Icc]
  unfold B
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> constructor <;>
    linarith [Int.natCast_nonneg H]

private theorem separated (H : ℕ) :
    ∃ ε > (0 : ℝ), ∀ a : Label, weight a = 0 → a 0 = 0 → |a 1| ≤ (H : ℤ) →
      ‖proj a‖ < 2 * ε → a = 0 := by
  let D := (proj '' differences H) \ {0}
  have hD : D.Finite := ((finite_differences H).image _).sdiff
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp hD.isClosed.isOpen_compl 0 (by simp [D])
  refine ⟨min δ 3 / 2, by positivity, fun a hw ha hb hp ↦ ?_⟩
  have hl : ‖proj a‖ < min δ 3 := by linarith
  apply eq_of_weight_proj (hw.trans (map_zero _).symm)
  rw [map_zero]
  by_contra hn
  have hm : proj a ∈ ball (0 : ℂ) δ := by
    rw [mem_ball, dist_zero_right]
    exact (lt_min_iff.mp hl).1
  exact h hm ⟨⟨a, ⟨hw, ha, hb, (lt_min_iff.mp hl).2.le⟩, rfl⟩, hn⟩

private theorem count_of_cover {α β : Type*} {S : Set α} {T : Set β} (ht : T.Finite)
    (f : β → α) (hc : S ⊆ f '' T) {B : ℕ} (hb : T.ncard ≤ B) :
    S.Finite ∧ S.ncard ≤ B :=
  ⟨(ht.image f).subset hc, (ncard_le_ncard hc (ht.image f)).trans ((ncard_image_le ht).trans hb)⟩

private noncomputable def pick (p : Label → Prop) : Label := by
  classical
  exact if h : ∃ a, p a then h.choose else 0

private theorem pick_spec {p : Label → Prop} {a : Label} (h : p a) : p (pick p) := by
  have he : ∃ a, p a := ⟨a, h⟩
  rw [pick, dite_eq_left he]
  exact he.choose_spec

private theorem strip_difference {x : ℂ} {a b : Label} (hw : weight a = weight b)
    (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) (ha : InWindow R x a) (hb : InWindow R x b) :
    a - b ∈ differences 0 := by
  refine ⟨by rw [map_sub, hw, sub_self], by rw [Pi.sub_apply, h₀, sub_self],
    by simp [h₁], ?_⟩
  have hR : R ≤ 3 := by
    rw [criticalRadius_five]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩
  rw [map_sub, ← sub_sub_sub_cancel_right _ _ x]
  unfold InWindow at ha hb
  exact (norm_sub_le ..).trans (by linarith)

/-- A uniform linear bound in each of the two coordinate ranges. -/
theorem portalStrip_bound :
    ∃ C : ℕ, ∀ (x : ℂ) (lo hi : ℤ) (M : ℕ), (portalStrip x lo hi M).Finite ∧
      (portalStrip x lo hi M).ncard ≤ C * (hi - lo + 2).toNat * (M + 2) := by
  classical
  refine ⟨40 * (differences 0).ncard, fun x lo hi M ↦ ?_⟩
  let P (w m l : ℤ) (a : Label) := weight a = w ∧ a 0 = m ∧ a 1 = l ∧ InWindow R x a
  let f (t : ℂ × Fin 5 × ℤ × ℤ × ℤ × Label) :=
    let (c, j, w, m, l, d) := t
    c + 2 * (x - proj (d + pick (P w m l))) / dir j
  have ht := ((finite_singleton rightCenter).insert leftCenter).prod
    ((finite_univ (α := Fin 5)).prod (((finite_singleton (1 : ℤ)).insert 0).prod
      ((finite_Icc lo (hi + 1)).prod ((finite_Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1)).prod
        (finite_differences 0)))))
  refine count_of_cover ht f ?_ ?_
  · rintro _ ⟨c, hc, j, a, hw, ha, hl, hh, hb, rfl⟩
    let b := pick (P (weight a) (a 0) (a 1))
    have hp : P (weight a) (a 0) (a 1) b := pick_spec (a := a) ⟨rfl, rfl, rfl, ha⟩
    obtain ⟨hw', hm', hj', hb'⟩ := hp
    refine ⟨(c, j, weight a, a 0, a 1, a - b),
      ⟨hc, mem_univ _, hw, ⟨hl, hh⟩, abs_le.mp hb,
        strip_difference hw'.symm hm'.symm hj'.symm ha hb'⟩, ?_⟩
    change c + 2 * (x - proj (a - b + b)) / dir j = _
    rw [sub_add_cancel]
  · have hc : ({leftCenter, rightCenter} : Set ℂ).ncard ≤ 2 :=
      (ncard_insert_le _ _).trans (by simp)
    have hw : ({0, 1} : Set ℤ).ncard ≤ 2 := (ncard_insert_le _ _).trans (by simp)
    have hM : ((M : ℤ) + 1 + 1 - -(M + 1 : ℤ)).toNat ≤ 2 * (M + 2) := by omega
    simp only [ncard_prod, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, ncard_Icc,
      Int.card_Icc, show hi + 1 + 1 - lo = hi - lo + 2 by omega]
    calc
      _ ≤ 2 * (5 * (2 * ((hi - lo + 2).toNat * (2 * (M + 2) * (differences 0).ncard)))) := by
        gcongr
      _ = _ := by ring


private theorem close_of_bucket {a b : ℤ} {H : ℕ} (hH : 0 < H)
    (hs : decide (0 ≤ a) = decide (0 ≤ b)) (he : a.natAbs / H = b.natAbs / H) :
    |a - b| ≤ (H : ℤ) := by
  have ha := Nat.div_mul_le_self a.natAbs H
  have ha' := Nat.lt_div_mul_add hH (a := a.natAbs)
  have hb := Nat.div_mul_le_self b.natAbs H
  have hb' := Nat.lt_div_mul_add hH (a := b.natAbs)
  rw [he] at ha ha'
  rw [abs_le]
  by_cases h : 0 ≤ a <;> simp [h] at hs <;> omega

/-- Within a sufficiently small tolerance there is at most one portal label per
level, tip, sign and block of `H` consecutive absolute second coordinates. -/
theorem portalBad_bound (H : ℕ) (hH : 0 < H) :
    ∃ ε > (0 : ℝ), ∀ (x : ℂ) (lo hi : ℤ) (M : ℕ), (portalBad x ε lo hi M).Finite ∧
      (portalBad x ε lo hi M).ncard ≤ 80 * (M / H + 1) := by
  classical
  obtain ⟨ε, hε, hsep⟩ := separated H
  refine ⟨ε, hε, fun x lo hi M ↦ ?_⟩
  let P (m : ℤ) (i : Fin 4) (s : Bool) (q : ℕ) (a : Label) :=
    weight a = 0 ∧ a 0 = m ∧ ‖proj a - (x + portalOffset i)‖ < ε ∧
      decide (0 ≤ a 1) = s ∧ (a 1).natAbs / H = q
  let f (t : ℤ × Fin 4 × Fin 5 × Bool × ℕ) :=
    let (m, i, j, s, q) := t
    leftCenter + 2 * (x - proj (pick (P m i s q))) / dir j
  have ht := ((finite_singleton hi).insert lo).prod ((finite_univ (α := Fin 4)).prod
    ((finite_univ (α := Fin 5)).prod ((finite_univ (α := Bool)).prod
      (finite_Icc (0 : ℕ) (M / H)))))
  refine count_of_cover ht f ?_ ?_
  · rintro _ ⟨a, j, ha, hM, rfl⟩
    obtain ⟨m, hm, hw, h₀, i, hd⟩ : ∃ m ∈ ({lo, hi} : Set ℤ), IsPortal x ε m a := by
      rcases ha with h | h
      · exact ⟨lo, Or.inl rfl, h⟩
      · exact ⟨hi, Or.inr rfl, h⟩
    let s := decide (0 ≤ a 1)
    let q := (a 1).natAbs / H
    let b := pick (P m i s q)
    have hp : P m i s q b := pick_spec (a := a) ⟨hw, h₀, hd, rfl, rfl⟩
    obtain ⟨hw', h₀', hd', hs, hq⟩ := hp
    have he : b - a = 0 := by
      refine hsep _ (by rw [map_sub, hw, hw', sub_self]) (by rw [Pi.sub_apply, h₀, h₀', sub_self])
        (close_of_bucket hH hs hq) ?_
      rw [map_sub, ← sub_sub_sub_cancel_right _ _ (x + portalOffset i)]
      exact (norm_sub_le ..).trans_lt (by linarith)
    have hab : (a 1).natAbs ≤ M := by rw [abs_le] at hM; omega
    refine ⟨(m, i, j, s, q), ⟨hm, mem_univ _, mem_univ _, mem_univ _,
      Nat.zero_le _, Nat.div_le_div_right hab⟩, ?_⟩
    change leftCenter + 2 * (x - proj b) / dir j = _
    rw [sub_eq_zero.mp he]
  · have hc : ({lo, hi} : Set ℤ).ncard ≤ 2 := (ncard_insert_le _ _).trans (by simp)
    simp only [ncard_prod, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_bool, ncard_Icc, Nat.card_Icc, tsub_zero]
    calc
      _ ≤ 2 * (4 * (5 * (2 * (M / H + 1)))) := by gcongr
      _ = _ := by ring

end TDCSG.Five.Label

end

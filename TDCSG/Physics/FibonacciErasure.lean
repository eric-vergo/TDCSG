/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Fibonacci
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Finite erasures in the golden rotation

* Equality of records after any finite deletion determines the half-open intercept.
* In the product closure of these records, erasing positions -1 and 0 already
  identifies two distinct words, obtained by taking opposite sides of the seam.
-/

@[expose] public section

namespace TDCSG.Physics.Fibonacci

open Set Suspension Filter Topology

noncomputable section

private theorem hits (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ k : ℕ, Int.fract (x + k * alpha) ∈ Ioo a b := by
  have hd : DenseRange (fun k : ℕ ↦ k • (alpha : Suspension.Circle)) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using alpha_irrational
  let e := Homeomorph.addLeft (x : Suspension.Circle)
  have ho : IsOpenMap ((↑) : ℝ → Suspension.Circle) := QuotientAddGroup.isOpenMap_coe
  obtain ⟨k, t, ht, he⟩ := (e.surjective.denseRange.comp hd e.continuous).exists_mem_open
    (ho _ isOpen_Ioo) ((nonempty_Ioo.mpr hab).image _)
  change (t : Suspension.Circle) = (x : Suspension.Circle) + k • (alpha : Suspension.Circle) at he
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_add,
    ← AddCircle.coe_fract (x + k * alpha)] at he
  have h : t = Int.fract (x + k * alpha) := by
    apply AddCircle.injOn_coe_Ico 1 0 _ _ he
    · rw [zero_add]
      exact ⟨ha.trans ht.1.le, ht.2.trans_le hb⟩
    · rw [zero_add]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact ⟨k, h ▸ ht⟩

/-- Different intercepts give different bits arbitrarily far in the future. -/
theorem separate {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) (hxy : x < y)
    (N : ℤ) : ∃ k > N, lower x k = 0 ∧ lower y k = 1 := by
  have ha := alpha_mem_Ioo
  obtain ⟨m, hm⟩ := hits (x + (N + 1 : ℝ) * alpha)
    (le_max_left 0 (1 - alpha - (y - x)))
    (show min (1 - alpha) (1 - (y - x)) ≤ 1 from
      (min_le_left _ _).trans (by linarith [ha.1]))
    (max_lt (lt_min (by linarith [ha.2]) (by linarith [hx.1, hy.2]))
      (lt_min (by linarith) (by linarith [ha.1])))
  let k : ℤ := N + 1 + m
  rw [show x + (N + 1 : ℝ) * alpha + m * alpha = x + k * alpha by
    dsimp [k]; push_cast; ring] at hm
  obtain ⟨hl, hu⟩ := hm
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hl
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp hu
  unfold Int.fract at h₁ h₂ h₃ h₄
  let z := ⌊x + k * alpha⌋
  have hX : ⌊x + ((k : ℝ) + 1) * alpha⌋ = z := by
    rw [Int.floor_eq_iff]
    dsimp [z]
    constructor <;> linarith [ha.1]
  have hY : ⌊y + k * alpha⌋ = z := by
    rw [Int.floor_eq_iff]
    dsimp [z]
    constructor <;> linarith
  have hY' : ⌊y + ((k : ℝ) + 1) * alpha⌋ = z + 1 := by
    rw [Int.floor_eq_iff, Int.cast_add, Int.cast_one]
    dsimp [z]
    constructor <;> linarith [ha.2]
  exact ⟨k, by dsimp [k]; omega, by simp [lower, hX, z], by rw [lower, hY', hY]; omega⟩

theorem recover {E : Set ℤ} (hE : E.Finite) {x y : ℝ}
    (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) (h : EqOn (lower x) (lower y) Eᶜ) : x = y := by
  obtain ⟨N, hN⟩ := hE.bddAbove
  have he (k : ℤ) (hk : N < k) : lower x k = lower y k :=
    h (show k ∉ E from fun hk' => hk.not_ge (hN hk'))
  rcases lt_trichotomy x y with hlt | heq | hgt
  · obtain ⟨k, hk, h₁, h₂⟩ := separate hx hy hlt N
    have := he k hk
    omega
  · exact heq
  · obtain ⟨k, hk, h₁, h₂⟩ := separate hy hx hgt N
    have := he k hk
    omega

/-- The left limit at the seam. -/
def upper (k : ℤ) : ℤ := ⌈((k : ℝ) + 1) * alpha⌉ - ⌈k * alpha⌉

/-- Closure in the topology of agreement on finite windows. -/
def hull : Set (ℤ → ℤ) := closure (lower '' Ico 0 1)

private theorem left_floor (t : ℝ) : ∀ᶠ x in 𝓝[<] (1 : ℝ), ⌊x + t⌋ = ⌈t⌉ := by
  filter_upwards [Ioo_mem_nhdsLT (show (⌈t⌉ : ℝ) - t < 1 by
    linarith [Int.ceil_lt_add_one t])] with x hx
  rw [Int.floor_eq_iff]
  exact ⟨by linarith [hx.1], by linarith [hx.2, Int.le_ceil t]⟩

theorem upper_mem : upper ∈ hull := by
  have h : Tendsto lower (𝓝[<] (1 : ℝ)) (𝓝 upper) := by
    rw [tendsto_pi_nhds]
    intro k
    apply Filter.EventuallyEq.tendsto
    filter_upwards [left_floor (((k : ℝ) + 1) * alpha), left_floor (k * alpha)] with x h₁ h₂
    rw [lower, h₁, h₂, upper]
  apply mem_closure_of_tendsto h
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  exact ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩

private theorem ceil_mul {k : ℤ} (hk : k ≠ 0) : ⌈k * alpha⌉ = ⌊k * alpha⌋ + 1 := by
  rw [Int.ceil_eq_iff, Int.cast_add, Int.cast_one, add_sub_cancel_right]
  exact ⟨(Int.floor_le _).lt_of_ne ((alpha_irrational.intCast_mul hk).ne_int _).symm,
    (Int.lt_floor_add_one _).le⟩

theorem seam (k : ℤ) : lower 0 k ≠ upper k ↔ k = -1 ∨ k = 0 := by
  by_cases hk : k = 0
  · have h := ceil_mul (k := 1) (by decide)
    simp at h
    simp [lower, upper, hk, h]
  by_cases hk' : k = -1
  · have h := ceil_mul (k := -1) (by decide)
    simp at h
    simp [lower, upper, hk', h]
  have h := ceil_mul (k := k + 1) (by omega)
  push_cast at h
  simp [lower, upper, hk, hk', h, ceil_mul hk]

/-- Even just the forward disk lengths recover the intercept after finite erasure. -/
theorem record_recover {E : Set ℕ} (hE : E.Finite) {x y : ℝ}
    (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) (h : EqOn (record x) (record y) Eᶜ) : x = y := by
  obtain ⟨N, hN⟩ := hE.bddAbove
  have he (k : ℤ) (hk : (N : ℤ) < k) : lower x k = 1 ↔ lower y k = 1 := by
    have hne : k.toNat ∉ E := fun hk' => by have := hN hk'; omega
    have hcast : (k.toNat : ℤ) = k := by omega
    have hbit : record x k.toNat = record y k.toNat := h hne
    rw [← hcast, ← record_eq hx, ← record_eq hy, hbit]
  rcases lt_trichotomy x y with hlt | heq | hgt
  · obtain ⟨k, hk, h₁, h₂⟩ := separate hx hy hlt N
    have := (he k hk).mpr h₂
    omega
  · exact heq
  · obtain ⟨k, hk, h₁, h₂⟩ := separate hy hx hgt N
    have := (he k hk).mp h₂
    omega

/-- Two different limit words become indistinguishable on the retained sites. -/
theorem seam_erasure :
    ∃ u ∈ hull, ∃ v ∈ hull, u ≠ v ∧ EqOn u v ({-1, 0} : Set ℤ)ᶜ := by
  refine ⟨lower 0, subset_closure ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩, upper, upper_mem, ?_, ?_⟩
  · exact fun h => (seam 0).mpr (Or.inr rfl) (congrFun h 0)
  · intro k hk
    by_contra h
    exact hk ((seam k).mp h)

end

end TDCSG.Physics.Fibonacci

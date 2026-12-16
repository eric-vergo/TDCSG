/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.GrowthSynthesisSeed
public import TDCSG.Tensor.GrowthUpper
import TDCSG.Monotonicity
import TDCSG.Finiteness

/-! # Sharp polynomial degrees for the capacity of two disks -/

@[expose] public section

open TDCSG.Supercritical

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Growth

variable {m n d k : ℕ} {z : ℂ} {r : ℝ} {S : Set ℂ}

/-- Restrict the test to codes of minimum width. -/
def Tight (A : Set ℂ) (k : ℕ) : Prop := Fits A (2 * k) k

/-- A common polynomial bound on all nontrivial dimensions admitted by the test
`P`, with the seed allowed to vary in `S`. -/
def Bound (m n : ℕ) (S : Set ℂ) (P : Set ℂ → ℕ → Prop) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ S, ∀ r : ℝ, 0 ≤ r → ∀ k : ℕ, 2 ≤ k →
    P (orbit m n r r z) k → (k : ℝ) ≤ C * (1 + r) ^ d

private theorem unfolded (hn : 2 ≤ n) (hl : ¬(n ∣ 4 ∨ n ∣ 6)) (p : ℂ) :
    ∃ s : ℝ, 0 ≤ s ∧ p ∈ overlap s ∧ (orbit n n s s p).Infinite := by
  have hn' : 3 ≤ n := by
    by_contra! h
    obtain rfl : n = 2 := by omega
    exact hl (by decide)
  have hd : Supercritical.Admissible n n :=
    ⟨hn', hn', by simpa only [lcm_mem_iff, and_self] using hl⟩
  let s := max (max (dist p leftCenter) (dist p rightCenter)) (CriticalRadius.FixedLens.value n n p)
  have hp := le_max_left (max (dist p leftCenter) (dist p rightCenter))
    (CriticalRadius.FixedLens.value n n p)
  have h₁ : dist p leftCenter ≤ s := le_max_left _ _ |>.trans hp
  have h₂ : dist p rightCenter ≤ s := le_max_right _ _ |>.trans hp
  exact ⟨s, dist_nonneg.trans h₁, ⟨Metric.mem_closedBall.mpr h₁, Metric.mem_closedBall.mpr h₂⟩,
    ((seed_iff hd).mpr (le_max_right _ _)).infinite⟩

/-- Even with a half turn, one sufficiently large radius works for every dimension
at the prescribed seed. The threshold may depend on the seed. -/
theorem eventually_infinite (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hl : m.lcm n ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) (z : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, (orbit m n r r z).Infinite := by
  suffices ∃ s, (orbit m n s s z).Infinite by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, pos_of_infinite hs, fun _ h ↦ hs.mono (orbit_mono m n h h z)⟩
  rcases hm.eq_or_lt with rfl | hm
  · obtain ⟨s, hs, hp, hi⟩ := unfolded hn (by
      simpa only [lcm_mem_iff, show 2 ∣ 4 by decide, show 2 ∣ 6 by decide, true_and] using hl)
      ((z + 1) / 2)
    have he := (left_halfTurn_iff hp (h := 2 * s) (by positivity) (by nlinarith)).mpr hi
    rw [show 2 * ((z + 1) / 2) - 1 = z by ring] at he
    exact ⟨_, he⟩
  rcases hn.eq_or_lt with rfl | hn
  · obtain ⟨s, hs, hp, hi⟩ := unfolded hm.le (by
      simpa only [lcm_mem_iff, show 2 ∣ 4 by decide, show 2 ∣ 6 by decide, and_true] using hl)
      ((1 - z) / 2)
    have he := (right_halfTurn_iff hp (h := 2 * s) (by positivity) (by nlinarith)).mpr hi
    rw [show 1 - 2 * ((1 - z) / 2) = z by ring] at he
    exact ⟨_, he⟩
  exact ⟨_, ((seed_iff (x := z) (a := m) (b := n) ⟨hm, hn, hl⟩).mpr le_rfl).infinite⟩

/-- An upper bound over all register widths applies at minimum width. -/
theorem Bound.tight (h : Bound m n S Carries d) : Bound m n S Tight d := by
  obtain ⟨C, hc, h⟩ := h
  exact ⟨C, hc, fun z hz r hr k hk hf ↦ h z hz r hr k hk ⟨_, hf⟩⟩

private theorem necessary (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Bound m n S Tight d) (hz : z ∈ S) :
    m.lcm n ∈ ({1, 2, 3, 4, 6} : Finset ℕ) ∧
      (if m = 2 ∧ n = 2 then (if z.im = 0 then 0 else 1) else 2) ≤ d := by
  obtain ⟨C, hc, hb⟩ := h
  specialize hb z hz
  constructor
  · by_contra hl
    obtain ⟨r, hr, hi⟩ := eventually_infinite hm hn hl z
    obtain ⟨k, hk⟩ := exists_nat_gt (C * (1 + r) ^ d + 2)
    have hk' : 2 ≤ k := by
      have : 2 ≤ (k : ℝ) := by linarith [show 0 < C * (1 + r) ^ d by positivity]
      exact_mod_cast this
    have hf := (fits_iff (hi r le_rfl) hk').mpr le_rfl
    linarith [hb r hr.le k hk' hf]
  split
  next h =>
    obtain ⟨rfl, rfl⟩ := h
    split
    · omega
    next hy =>
      by_contra! hd
      obtain rfl : d = 0 := by omega
      obtain ⟨k, hk⟩ := exists_nat_gt (C + 2)
      have hk' : 2 ≤ k := by exact_mod_cast (show 2 ≤ (k : ℝ) by linarith)
      have h := hb _ (by positivity) k hk' (half hy le_rfl hk')
      rw [pow_zero, mul_one] at h
      linarith
  next h =>
    have hl : 3 ≤ m.lcm n := by
      have := Nat.le_lcm_left m (show 0 < n by omega)
      have := Nat.le_lcm_right n (show 0 < m by omega)
      omega
    by_contra! hd
    obtain ⟨t, ht⟩ := exists_nat_gt (C * (‖z‖ + 85) + 2)
    have ht' : 2 ≤ (t : ℝ) := by linarith [show 0 < C * (‖z‖ + 85) by positivity]
    have ht'' : 2 ≤ t := by exact_mod_cast ht'
    let r := ‖z‖ + 64 * t + 20
    have hr : 0 ≤ r := by unfold r; positivity
    have hf := hb r hr (t ^ 2) (by nlinarith) (square hm hn hl le_rfl ht'')
    push_cast at hf
    have hp : (1 + r) ^ d ≤ (1 + r) ^ 1 :=
      pow_le_pow_right₀ (by linarith : 1 ≤ 1 + r) (by omega)
    rw [pow_one] at hp
    have h₁ : 1 + r ≤ (‖z‖ + 85) * t := by
      unfold r
      nlinarith [norm_nonneg z]
    have h₂ := hf.trans (mul_le_mul_of_nonneg_left (hp.trans h₁) hc.le)
    nlinarith [mul_lt_mul_of_pos_right ht (show 0 < (t : ℝ) by linarith)]

private theorem upper (hl : m.lcm n ∈ ({1, 2, 3, 4, 6} : Finset ℕ))
    (hd : (if m = 2 ∧ n = 2 then (if z.im = 0 then 0 else 1) else 2) ≤ d)
    (hr : 0 ≤ r) (hk : 2 ≤ k) (hf : Carries (orbit m n r r z) k) :
    (k : ℝ) ≤ 25 / 3 * (1 + r) ^ d := by
  have hb : 1 ≤ 1 + r := by linarith
  split at hd
  next h =>
    obtain ⟨rfl, rfl⟩ := h
    split at hd
    next h => exact (real h hk hf).elim
    have hp := pow_le_pow_right₀ hb hd
    rw [pow_one] at hp
    linarith [GrowthHalf.radius_lt_of_carries hk hf]
  obtain ⟨_, hf⟩ := hf
  exact (GrowthUpper.fits_le hl hr hk hf).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hd) (by norm_num))

/-- For any seed set the pointwise degree test implies a uniform bound,
with the same constant even if the seed set is unbounded. -/
theorem bound_iff (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Bound m n S Carries d ↔ ∀ z ∈ S,
      m.lcm n ∈ ({1, 2, 3, 4, 6} : Finset ℕ) ∧
      (if m = 2 ∧ n = 2 then (if z.im = 0 then 0 else 1) else 2) ≤ d :=
  ⟨fun h _ ↦ necessary hm hn h.tight,
    fun h ↦ ⟨25 / 3, by norm_num, fun z hz _ hr _ ↦ upper (h z hz).1 (h z hz).2 hr⟩⟩

/-- The optimal-width examples already detect every failure of a polynomial bound. -/
theorem tight_iff (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Bound m n S Tight d ↔ Bound m n S Carries d :=
  ⟨fun h ↦ (bound_iff hm hn).mpr fun _ ↦ necessary hm hn h, Bound.tight⟩

/-- Fixed-seed classification. The constant degree at two half turns for a real
seed records the absence of any dimension at least two. -/
theorem fixed_iff (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Bound m n {z} Carries d ↔ m.lcm n ∈ ({1, 2, 3, 4, 6} : Finset ℕ) ∧
      (if m = 2 ∧ n = 2 then (if z.im = 0 then 0 else 1) else 2) ≤ d := by
  simp [bound_iff hm hn]

/-- With arbitrary seeds, the only linear case is the pair of half turns. -/
theorem uniform_iff (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Bound m n Set.univ Carries d ↔ m.lcm n ∈ ({1, 2, 3, 4, 6} : Finset ℕ) ∧
      (if m = 2 ∧ n = 2 then 1 else 2) ≤ d := by
  rw [bound_iff hm hn]
  constructor
  · intro h
    simpa using h Complex.I (Set.mem_univ _)
  rintro ⟨hl, hd⟩ z _
  exact ⟨hl, by split_ifs at * <;> omega⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Growth

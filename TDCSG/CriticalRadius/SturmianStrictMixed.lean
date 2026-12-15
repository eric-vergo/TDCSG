/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianStrict
public import TDCSG.CriticalRadius.SturmianPlacementMixed
public import TDCSG.CriticalRadius.OrbitDimensionRay
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Strict mechanical tracks with unequal orders

Expansion preserves each closed test at every radius. To place the resulting
strict track in the mixed open orbit, replay the original signed powers.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Set Metric Equiv Continuation Physics.SpinMask Walls.MixedSpelling OrbitDimension

variable {m n : ℕ} {a x r : ℝ} {w : Bool → Word} {z : ℕ → ℂ}

private theorem MixedTracks.expand {b : ℕ → Bool} (hN : m.lcm n ≠ 0)
    (H : MixedTracks m n r w b z) :
    ∃ v : Bool → List Letter, Tracks (m.lcm n) r v b z ∧
      (∀ s c y, Tracks (m.lcm n) s v c y → MixedTracks m n s w c y) ∧
      ∀ s i p, WordValid (m.lcm n) s (v i) p p ↔ Active m n s (w i) p := by
  choose v he hv using fun i ↦ expand_mixed hN (w i)
  have valid (i) := (hv _ _ _).mpr (H.1 i)
  refine ⟨v, ⟨valid, fun i ↦ ?_, H.2.2⟩, ?_, fun _ _ _ ↦ hv _ _ _⟩
  · rw [H.2.1, IntervalWalk.applyWord_eq_globalWord_of_valid (valid i), he]
  · rintro s c y ⟨h₁, h₂, h₃⟩
    refine ⟨fun i ↦ (hv _ _ _).mp (h₁ i), fun i ↦ ?_, h₃⟩
    rw [h₂, IntervalWalk.applyWord_eq_globalWord_of_valid (h₁ i), he]

/-- A mixed word needing the full radius must start at a branch endpoint. -/
theorem MixedTracks.contact_phase (hN : m.lcm n ≠ 0) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (H : MixedTracks m n r w (bit a x) z) (i : ℕ)
    (hi : ¬ ∃ s < r, Active m n s (w (bit a x i)) (z i)) :
    Int.fract (x + i * a) = 0 ∨ Int.fract (x + i * a) = 1 - a := by
  obtain ⟨v, h, _, hv⟩ := H.expand hN
  apply h.contact_phase hN ha hp ho i
  refine le_antisymm ((wordCost_le_iff h.pos.le).mpr (h.1 i)) (le_of_not_gt fun lt ↦ ?_)
  exact hi ⟨_, lt, (hv _ _ _).mp ((wordCost_le_iff (wordCost_nonneg _ _ _)).mp le_rfl)⟩

/-- Apart from at most two consecutive returns each selected word works
at a smaller radius, with the radius allowed to depend on the return. -/
theorem MixedTracks.contacts (hN : m.lcm n ≠ 0) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (H : MixedTracks m n r w (bit a x) z) :
    ∃ j : ℕ, ∀ i : ℕ, i ≠ j → i + 1 ≠ j → ∃ s < r, Active m n s (w (bit a x i)) (z i) := by
  obtain ⟨v, h, _, hv⟩ := H.expand hN
  obtain ⟨j, hj⟩ := h.contacts hN ha hp ho
  refine ⟨j, fun i h₁ h₂ ↦ ?_⟩
  have hi := ((wordCost_le_iff h.pos.le).mpr (h.1 i)).lt_of_ne
    (fun e ↦ (hj i e).elim h₁ h₂)
  exact ⟨_, hi, (hv _ _ _).mp ((wordCost_le_iff (wordCost_nonneg _ _ _)).mp le_rfl)⟩

private theorem active_mem_orbit (hN : m.lcm n ≠ 0) {p : ℂ} {u : Word}
    (hu : Active m n r u p) : point m n u p ∈ orbit m n r r p := by
  induction u with
  | nil => exact mem_orbit_self _ _ _ _ _
  | cons block u ih =>
    obtain ⟨b, k⟩ := block
    have hd : order m n b ∣ m.lcm n := by
      cases b
      · exact Nat.dvd_lcm_left _ _
      · exact Nat.dvd_lcm_right _ _
    have hn := ne_zero_of_dvd_ne_zero hN hd
    let : NeZero (order m n b) := ⟨hn⟩
    have he : root (order m n b) ^ order m n b = 1 := (isPrimitiveRoot_factor hn).pow_eq_one
    have hpow : (root (order m n b) ^ k) ^ order m n b = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]
    obtain ⟨j, _, hj⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hpow
    let c := Physics.SpinMask.center b
    have hg : diskPerm (order m n b) c r ∈ GG m n r r := by
      cases b
      · exact permA_mem_GG _ _ _ _
      · exact permB_mem_GG _ _ _ _
    have h := apply_mem_orbit (pow_mem hg j) (ih hu.1)
    have hp : point m n u p ∈ closedBall c r := mem_closedBall.mpr hu.2
    rw [Perm.coe_pow, show ⇑(diskPerm (order m n b) c r) =
      diskRotation (order m n b) c r from rfl, iterate_diskRotation_of_mem hp,
      iterate_rotation] at h
    rw [point, rot, ← hj]
    exact h

/-- The original mixed generators reach every return point at smaller radii. -/
theorem MixedTracks.mem_openOrbit {b : ℕ → Bool} (hN : m.lcm n ≠ 0)
    (H : MixedTracks m n r w b z) (hs : ∀ i, ∃ s < r, Active m n s (w (b i)) (z i))
    (i : ℕ) : z i ∈ openOrbit m n r r (z 0) := by
  induction i with
  | zero =>
    exact ⟨_, sub_lt_self r zero_lt_one, _, sub_lt_self r zero_lt_one, mem_orbit_self _ _ _ _ _⟩
  | succ i ih =>
    obtain ⟨s, hs', hv⟩ := hs i
    obtain ⟨t, ht, u, hu, hi⟩ := ih
    refine ⟨_, max_lt ht hs', _, max_lt hu hs', ?_⟩
    rw [H.2.1, ← orbit_eq_of_mem (orbit_mono m n (le_max_left t s) (le_max_left u s) _ hi)]
    exact orbit_mono m n (le_max_right _ _) (le_max_right _ _) _ (active_mem_orbit hN hv)

/-- Rephasing preserves both signed lists and gives an infinite open orbit
for the original orders, with strict tests even for zero powers. -/
theorem MixedTracks.rephase_strict (hN : m.lcm n ≠ 0) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (H : MixedTracks m n r w (bit a x) z) :
    ∃ y, MixedTracks m n r w (bit a a) y ∧
      (∀ i, ∃ s < r, Active m n s (w (bit a a i)) (y i)) ∧
      (openOrbit m n r r (y 0)).Infinite := by
  obtain ⟨v, h, lift, hv⟩ := H.expand hN
  obtain ⟨y, hy, hs, _⟩ := h.rephase_strict hN ha hp ho
  have H' := lift _ _ _ hy
  have h' (i) : ∃ s < r, Active m n s (w (bit a a i)) (y i) :=
    ⟨_, hs i, (hv _ _ _).mp ((wordCost_le_iff (wordCost_nonneg _ _ _)).mp le_rfl)⟩
  exact ⟨y, H', h', H'.2.2.mono (range_subset_iff.mpr (H'.mem_openOrbit hN h'))⟩

/-- A uniform bound on the selected blocks of a tail replays the full track. -/
theorem MixedTracks.of_tail_bound (hN : m.lcm n ≠ 0) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (H : MixedTracks m n r w (bit a x) z) (N : ℕ) (s : ℝ)
    (hs : ∀ i ≥ N, Active m n s (w (bit a x i)) (z i)) : MixedTracks m n s w (bit a x) z := by
  obtain ⟨v, h, lift, hv⟩ := H.expand hN
  have ht := h.of_tail_bound hN ha hp ho N (max s 0) fun i hi ↦
    (wordCost_le_iff (le_max_right _ _)).mpr
      (((hv _ _ _).mpr (hs i hi)).mono (le_max_left _ _))
  have hpos : 0 < s := (lt_max_iff.mp ht.pos).resolve_right (lt_irrefl _)
  rw [max_eq_left hpos.le] at ht
  exact lift _ _ _ ht

theorem MixedTracks.no_clearance (hN : m.lcm n ≠ 0) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (H : MixedTracks m n r w (bit a x) z)
    (hmin : ∀ s, MixedTracks m n s w (bit a x) z → r ≤ s)
    (N : ℕ) {s : ℝ} (hs : s < r) : ∃ i ≥ N, ¬ Active m n s (w (bit a x i)) (z i) := by
  by_contra! h
  exact hs.not_ge (hmin s (H.of_tail_bound hN ha hp ho N s h))

end TDCSG.CriticalRadius.Sturmian

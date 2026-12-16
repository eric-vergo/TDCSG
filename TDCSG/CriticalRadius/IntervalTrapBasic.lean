/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianPlacementMixed
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Family.WordCover

/-!
# Finite interval translations in the mixed disk orbit

Each closed cell has one spelling. The cells may overlap, as may their
images. A nonempty itinerary with zero total displacement is the only
possible obstruction to injectivity of the sequence of return sites.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalTrap

open Set Metric Family Physics.SpinMask Walls.MixedSpelling

/-- No nonempty list of available steps has zero sum. -/
def Escapes {ι : Type*} (d : ι → ℝ) : Prop :=
  ∀ l : List ι, l ≠ [] → (l.map d).sum ≠ 0

/-- The cells cover the whole segment and map into it. Only endpoint tests are required. -/
structure Certificate {ι : Type*} (m n : ℕ) (r : ℝ) (c v : ℂ) (L : ℝ)
    (a b d : ι → ℝ) (w : ι → Word) : Prop where
  pos : 0 < L
  ne : v ≠ 0
  inside : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ L
  cover : ∀ x ∈ Icc 0 L, ∃ i, x ∈ Icc (a i) (b i)
  lands : ∀ i, 0 ≤ a i + d i ∧ b i + d i ≤ L
  shift : ∀ i z, point m n (w i) z = z + d i • v
  left : ∀ i, Active m n r (w i) (c + a i • v)
  right : ∀ i, Active m n r (w i) (c + b i • v)

variable {ι : Type*} {m n : ℕ} {r L x : ℝ} {c v : ℂ} {a b d : ι → ℝ} {w : ι → Word}

/-- A common increasing additive coordinate suffices. No continuity is assumed. -/
theorem escapes_of_positive (P : ℝ →+ ℝ) (h : ∀ i, 0 < P (d i)) : Escapes d := by
  intro l hl he
  have hp : 0 < P (l.map d).sum := by
    rw [map_list_sum, List.map_map]
    refine List.sum_pos _ ?_ (by simpa using hl)
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact h i
  rw [he, map_zero] at hp
  exact lt_irrefl _ hp

/-- Replay the literal signed blocks on the two physical disks. -/
theorem mem_orbit_of_active (hN : m.lcm n ≠ 0) {p : ℂ} {u : Word}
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
    let q := Physics.SpinMask.center b
    have hg : diskPerm (order m n b) q r ∈ GG m n r r := by
      cases b
      · exact permA_mem_GG _ _ _ _
      · exact permB_mem_GG _ _ _ _
    have h := apply_mem_orbit (pow_mem hg j) (ih hu.1)
    have hp : point m n u p ∈ closedBall q r := mem_closedBall.mpr hu.2
    rw [Equiv.Perm.coe_pow, show ⇑(diskPerm (order m n b) q r) =
      diskRotation (order m n b) q r from rfl, iterate_diskRotation_of_mem hp,
      iterate_rotation] at h
    rw [point, rot, ← hj]
    exact h

/-- Every branch is active throughout its closed cell. -/
theorem Certificate.active (H : Certificate m n r c v L a b d w) (hN : m.lcm n ≠ 0)
    (i : ι) (hx : x ∈ Icc (a i) (b i)) : Active m n r (w i) (c + x • v) := by
  obtain ⟨u, _, hu⟩ := Sturmian.expand_mixed hN (w i)
  obtain ⟨F, _, hf⟩ := IntervalWalk.exists_word_support hN u
  have left := (hf _ _ _).mp ((hu _ _).mpr (H.left i))
  have right := (hf _ _ _).mp ((hu _ _).mpr (H.right i))
  apply (hu _ _).mp
  apply wordValid_self_of_mem_segment ((hf _ _ _).mpr ⟨left.1, right.1⟩)
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℝ c + (LinearMap.toSpanSingleton ℝ ℂ v).toAffineMap
  change f x ∈ segment ℝ (f (a i)) (f (b i))
  rw [← image_segment, segment_eq_Icc (H.inside i).2.1]
  exact mem_image_of_mem _ hx

/-- Under the zero-sum exclusion, every one-sided itinerary is injective. -/
theorem Escapes.injective (he : Escapes d) {z : ℕ → ℝ}
    (h : ∀ j, ∃ i, z (j + 1) = z j + d i) : Function.Injective z := by
  have move (j k : ℕ) : ∃ l : List ι, l ≠ [] ∧ z (j + k + 1) = z j + (l.map d).sum := by
    induction k with
    | zero =>
      obtain ⟨i, hi⟩ := h j
      exact ⟨[i], by simp, by simpa using hi⟩
    | succ k ih =>
      obtain ⟨l, _, hl⟩ := ih
      obtain ⟨i, hi⟩ := h (j + k + 1)
      refine ⟨i :: l, by simp, ?_⟩
      rw [← Nat.add_assoc, hi, hl, List.map_cons, List.sum_cons]
      ring
  have distinct {j k : ℕ} (hjk : j < k) : z j ≠ z k := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    obtain ⟨l, hl, hz⟩ := move j u
    intro eq
    exact he l hl (by linarith)
  intro j k eq
  exact le_antisymm (le_of_not_gt fun hk ↦ distinct hk eq.symm)
    (le_of_not_gt fun hj ↦ distinct hj eq)

/-- Every starting point, including seams and both endpoints, has infinite orbit. -/
theorem Certificate.infinite_orbit (H : Certificate m n r c v L a b d w)
    (hN : m.lcm n ≠ 0) (he : Escapes d) (hx : x ∈ Icc 0 L) :
    (orbit m n r r (c + x • v)).Infinite := by
  choose f hf using fun y : Icc (0 : ℝ) L ↦ H.cover y y.property
  have land (y : Icc (0 : ℝ) L) : y.val + d (f y) ∈ Icc 0 L :=
    ⟨(H.lands _).1.trans (add_le_add_left (hf y).1 _),
      (add_le_add_left (hf y).2 _).trans (H.lands _).2⟩
  let next (y : Icc (0 : ℝ) L) : Icc (0 : ℝ) L := ⟨_, land y⟩
  let z (j : ℕ) := next^[j] ⟨x, hx⟩
  have step (j : ℕ) : (z (j + 1)).val = (z j).val + d (f (z j)) := by
    unfold z
    rw [Function.iterate_succ_apply']
  have inj := he.injective (z := fun j ↦ (z j).val) fun j ↦ ⟨_, step j⟩
  have hinj : Function.Injective (fun j ↦ c + (z j).val • v) :=
    fun _ _ eq ↦ inj (smul_left_injective ℝ H.ne (add_left_cancel eq))
  apply (infinite_range_of_injective hinj).mono
  apply range_subset_iff.mpr
  intro j
  induction j with
  | zero => exact mem_orbit_self _ _ _ _ _
  | succ j ih =>
    have hm := mem_orbit_of_active hN (H.active hN _ (hf (z j)))
    rw [H.shift, add_assoc, ← add_smul] at hm
    rw [← orbit_eq_of_mem ih, step]
    exact hm

end TDCSG.CriticalRadius.IntervalTrap

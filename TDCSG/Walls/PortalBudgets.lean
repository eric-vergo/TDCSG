/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PortalCount
public import TDCSG.Walls.PortalLevel

/-!
# Uniform budgets for the two critical cuts

Given a positive edge budget `B` and arbitrary multiplicities `J, W`, choose positive
`n < N` before the centre `x` is known. There are two levels at distances at least
`B * n` on opposite sides of zero. With coordinate budget `3 * B * N`, the bad set
costs strictly less than `n` after multiplication by `J * W`, and the strip plus
one point costs strictly less than `N * (N - n)` after multiplication by `J`.
-/

@[expose] public section

namespace TDCSG.Five.Label

private theorem cut_width {lo hi : ℤ} {B n K : ℕ} (hB : 0 < B) (hK : K < n)
    (hlo : |lo - -(((B : ℤ) + 2) * n)| ≤ K)
    (hhi : |hi - ((B : ℤ) + 2) * n| ≤ K) :
    lo ≤ -2 ∧ 2 ≤ hi ∧ (B : ℤ) * n ≤ min (-lo) hi ∧
      (hi - lo + 2).toNat ≤ (2 * B + 8) * n := by
  have hb : (1 : ℤ) ≤ B := by omega
  have hn : (K : ℤ) + 1 ≤ n := by omega
  have hn' : (1 : ℤ) ≤ n := by omega
  have hbn : (1 : ℤ) ≤ (B : ℤ) * n := one_le_mul_of_one_le_of_one_le hb hn'
  rw [abs_le] at hlo hhi
  rw [le_min_iff, Int.toNat_le]
  push_cast
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩ <;> linarith

private theorem small_portals {B L H K n N J W d : ℕ}
    (hH : J * W * 80 * (3 * B * L + 1) < H)
    (hn : n = H * (K + 1)) (hN : N = L * n)
    (hd : d ≤ 80 * (3 * B * N / H + 1)) :
    J * W * d < n := by
  have hp : 0 < H := by omega
  have he : 3 * B * N / H = 3 * B * L * (K + 1) := by
    rw [hN, hn, show 3 * B * (L * (H * (K + 1))) = H * (3 * B * L * (K + 1)) by ring,
      Nat.mul_div_cancel_left _ hp]
  rw [he] at hd
  calc
    J * W * d ≤ J * W * (80 * ((3 * B * L + 1) * (K + 1))) := by
      apply Nat.mul_le_mul_left
      refine hd.trans (Nat.mul_le_mul_left _ ?_)
      rw [add_mul, one_mul]
      omega
    _ = J * W * 80 * (3 * B * L + 1) * (K + 1) := by ring
    _ < H * (K + 1) := Nat.mul_lt_mul_of_pos_right hH (by omega)
    _ = n := hn.symm

private theorem small_strip {B L C n N J d w : ℕ}
    (hL : J * (1 + C * (2 * B + 8) * (3 * B + 2)) + 1 < L)
    (hn : 0 < n) (hN : N = L * n) (hw : w ≤ (2 * B + 8) * n)
    (hd : d ≤ C * w * (3 * B * N + 2)) :
    J * (d + 1) < N * (N - n) := by
  have hL' : 0 < L := by omega
  have hN' : 0 < N := hN.symm ▸ Nat.mul_pos hL' hn
  have hM : 3 * B * N + 2 ≤ (3 * B + 2) * N := by rw [add_mul]; omega
  have hp : 0 < n * N := Nat.mul_pos hn hN'
  have hd' : d + 1 ≤ (1 + C * (2 * B + 8) * (3 * B + 2)) * (n * N) := by
    calc
      _ ≤ C * ((2 * B + 8) * n) * ((3 * B + 2) * N) + n * N :=
        Nat.add_le_add (hd.trans (by gcongr)) hp
      _ = _ := by ring
  rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
  calc
    _ ≤ J * ((1 + C * (2 * B + 8) * (3 * B + 2)) * (n * N)) + N * n := by gcongr
    _ = (J * (1 + C * (2 * B + 8) * (3 * B + 2)) + 1) * (n * N) := by ring
    _ < L * (n * N) := Nat.mul_lt_mul_of_pos_right hL hp
    _ = N * N := by rw [← mul_assoc, ← hN]

/-- Simultaneous sparse portal cuts and a small strip, uniformly in the seed. -/
theorem exists_portal_budgets (B J W : ℕ) (hB : 0 < B) :
    ∃ n N : ℕ, 0 < n ∧ n < N ∧ ∀ x : ℂ, ∃ ε : ℝ, ∃ lo hi : ℤ,
      PortalLevel x ε lo ∧ PortalLevel x ε hi ∧ lo ≤ -2 ∧ 2 ≤ hi ∧
      (B : ℤ) * n ≤ min (-lo) hi ∧
      (portalBad x ε lo hi (3 * B * N)).Finite ∧
      J * W * (portalBad x ε lo hi (3 * B * N)).ncard < n ∧
      (portalStrip x lo hi (3 * B * N)).Finite ∧
      J * ((portalStrip x lo hi (3 * B * N)).ncard + 1) < N * (N - n) := by
  obtain ⟨C, hC⟩ := portalStrip_bound
  let L := 3 + J * (1 + C * (2 * B + 8) * (3 * B + 2))
  let H := 1 + J * W * 80 * (3 * B * L + 1)
  have hH : 0 < H := by unfold H; omega
  obtain ⟨ε, hε, hbad⟩ := portalBad_bound H hH
  obtain ⟨K, hK⟩ := exists_portalLevel hε
  let n := H * (K + 1)
  let N := L * n
  have hKn : K < n := by
    unfold n
    exact Nat.le_mul_of_pos_left _ hH
  have hn : 0 < n := by omega
  have hN : n < N := lt_mul_of_one_lt_left hn (by unfold L; omega)
  refine ⟨n, N, hn, hN, fun x ↦ ?_⟩
  obtain ⟨lo, hlo, hl⟩ := hK x (-(((B : ℤ) + 2) * n))
  obtain ⟨hi, hhi, hh⟩ := hK x (((B : ℤ) + 2) * n)
  obtain ⟨hl', hh', hm, hw⟩ := cut_width hB hKn hlo hhi
  obtain ⟨hbf, hb⟩ := hbad x lo hi (3 * B * N)
  obtain ⟨hsf, hs⟩ := hC x lo hi (3 * B * N)
  refine ⟨ε, lo, hi, hl, hh, hl', hh', hm, hbf, ?_, hsf, ?_⟩
  · exact small_portals (L := L) (K := K) (by unfold H; omega) rfl rfl hb
  · exact small_strip (L := L) (by unfold L; omega) hn rfl hw hs

end TDCSG.Five.Label

end

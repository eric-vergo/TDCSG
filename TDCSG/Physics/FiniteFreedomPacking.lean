/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.FiniteFreedomFrame
import Mathlib.Algebra.Polynomial.Roots

/-!
# Packing signed disk records

At equal slopes the seed drops out of the endpoint difference. Two embeddings
give its physical modulus. The other embeddings cost a power of the block count.
-/

@[expose] public noncomputable section

open Complex Metric Polynomial Equiv TDCSG.Family TDCSG.Physics.SpinMask
open TDCSG.Walls.MixedSpelling TDCSG.CriticalRadius

namespace TDCSG.Physics.SpinWrap

variable {m n P B d : ℕ} {r R : ℝ} {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- Distinct endpoints with equal slope have a gap independent of the seed. -/
theorem block_gap (hP : 3 ≤ P) {x y z a : ℂ}
    (hy : CyclotomicSize P (2 * B) (y - a * x))
    (hz : CyclotomicSize P (2 * B) (z - a * x)) (hne : y ≠ z) :
    1 ≤ ‖y - z‖ * (4 * (B : ℝ) + 1) ^ (P.totient / 2 - 1) := by
  have h := (hy.sub hz).mono (show 2 * (B : ℝ) + 2 * B ≤ 4 * B + 1 by linarith)
  rw [sub_sub_sub_cancel_right] at h
  exact h.one_le_mul_pow hP (sub_ne_zero.mpr hne)

/-- Coordinate grid bound per site. The radius is measured about any chosen origin. -/
def siteBound (P : ℕ) (R : ℝ) (B : ℕ) : ℝ :=
  (1 + 4 * R * (4 * (B : ℝ) + 1) ^ (P.totient / 2 - 1)) ^ 2

/-- Removing the constant term inside the square gives a power of degree φ(P) − 2. -/
theorem siteBound_le (hP : 3 ≤ P) (hR : 0 ≤ R) (B : ℕ) :
    siteBound P R B ≤ (1 + 4 * R) ^ 2 * (4 * (B : ℝ) + 1) ^ (P.totient - 2) := by
  obtain ⟨t, ht⟩ := Nat.totient_even hP
  rw [siteBound, show P.totient - 2 = (P.totient / 2 - 1) * 2 by omega,
    pow_mul, ← mul_pow]
  gcongr
  rw [add_mul, one_mul]
  exact add_le_add_left (one_le_pow₀ (by simp)) _

private theorem pack (hP : 3 ≤ P) (hd : d ≠ 0) (hR : 0 ≤ R)
    (o x : σ → ℂ) (y a s : ι → σ → ℂ) (ha : ∀ i j, a i j ^ d = 1)
    (hs : ∀ i k j, a i j = a k j → s i j = s k j)
    (hy : ∀ i j, ‖y i j - o j‖ ≤ R)
    (hb : ∀ i j, CyclotomicSize P (2 * B) (y i j - s i j * x j))
    (hinj : ∀ i k, (∀ j, a i j = a k j ∧ y i j = y k j) → i = k) :
    (Fintype.card ι : ℝ) ≤ (d * siteBound P R B) ^ Fintype.card σ := by
  classical
  let L := (4 * (B : ℝ) + 1) ^ (P.totient / 2 - 1)
  have hL₀ : 0 < L := by unfold L; positivity
  let idx (u : ℝ) := ⌊(u + R) * (2 * L)⌋₊
  let J := Finset.range (⌊4 * R * L⌋₊ + 1)
  let T := nthRootsFinset d (1 : ℂ) ×ˢ (J ×ˢ J)
  have mem {u : ℝ} (hu : |u| ≤ R) : idx u ∈ J := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
    linarith [mul_le_mul_of_nonneg_right (le_trans (le_abs_self u) hu) hL₀.le]
  have close {u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R)
      (he : idx u = idx v) : |u - v| * (2 * L) < 1 := by
    have interval (w : ℝ) (hw : |w| ≤ R) :
        (idx w : ℝ) ≤ (w + R) * (2 * L) ∧
        (w + R) * (2 * L) < (idx w : ℝ) + 1 :=
      ⟨Nat.floor_le (mul_nonneg (by linarith [abs_le.mp hw]) (by positivity)),
        Nat.lt_floor_add_one _⟩
    have hu' := interval u hu
    rw [he] at hu'
    rw [← abs_of_pos (show 0 < 2 * L by positivity), ← abs_mul, abs_lt]
    constructor <;> linarith only [hu', interval v hv]
  let code (i : ι) (j : σ) : T :=
    ⟨(a i j, idx (y i j - o j).re, idx (y i j - o j).im),
      Finset.mem_product.mpr ⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hd) _).mpr (ha i j),
        Finset.mem_product.mpr ⟨mem ((abs_re_le_norm _).trans (hy i j)),
          mem ((abs_im_le_norm _).trans (hy i j))⟩⟩⟩
  have hc : Function.Injective code := by
    intro i k he
    apply hinj i k
    intro j
    obtain ⟨he', hxy⟩ := Prod.mk.inj (congrArg Subtype.val (congrFun he j))
    refine ⟨he', ?_⟩
    by_contra hne
    have hk := hb k j
    rw [← hs i k j he'] at hk
    have hg := block_gap hP (hb i j) hk hne
    have hr := close ((abs_re_le_norm _).trans (hy i j))
      ((abs_re_le_norm _).trans (hy k j)) (Prod.mk.inj hxy).1
    have hi := close ((abs_im_le_norm _).trans (hy i j))
      ((abs_im_le_norm _).trans (hy k j)) (Prod.mk.inj hxy).2
    have hn := norm_le_abs_re_add_abs_im ((y i j - o j) - (y k j - o j))
    rw [sub_re, sub_im, sub_sub_sub_cancel_right] at hn
    exact hg.not_gt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn hL₀.le)
      (by linarith only [hr, hi]))
  have ht : (T.card : ℝ) ≤ d * siteBound P R B := by
    simp only [T, J, Finset.card_product, Finset.card_range,
      (isPrimitiveRoot_factor hd).card_nthRootsFinset, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [siteBound, ← sq, add_comm (1 : ℝ)]
    gcongr
    linarith [Nat.floor_le (show 0 ≤ 4 * R * L by positivity)]
  have h := Fintype.card_le_of_injective code hc
  rw [Fintype.card_fun, Fintype.card_coe] at h
  exact le_trans (by exact_mod_cast h : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) ^ Fintype.card σ)
    (pow_le_pow_left₀ (by positivity) ht _)

private def origin (r : ℝ) (x : ℂ) : ℂ := if ‖x‖ ≤ r + 1 then 0 else x

private theorem bounded (hP : 3 ≤ m.lcm n) (hr : 0 < r) (x : ℂ) {w : Word}
    (hw : w.length ≤ B) :
    let y := (eval m n r w).1 x
    ∃ p : ℂ, (p ^ 2) ^ (m.lcm n) = 1 ∧
      CyclotomicSize (m.lcm n) (2 * B) (y - p ^ 2 * x) ∧
      (∀ v, (eval m n r w).2 (frame x v) = frame y (scale p v)) ∧
      ‖y - origin r x‖ ≤ r + 1 := by
  obtain ⟨p, hp, hb, hf, hy⟩ := block_frame (by omega : m.lcm n ≠ 0) hr x w
  refine ⟨p, hp, hb.mono (by gcongr), hf, ?_⟩
  dsimp only [origin]
  by_cases hx : ‖x‖ ≤ r + 1
  · simpa [hx] using hy
  · rw [ite_eq_right hx] at hy ⊢
    rw [hy, sub_self, norm_zero]
    positivity

/-- One label per slope suffices for the plane, also for simultaneous probes. -/
theorem endpoint_bound (hP : 3 ≤ m.lcm n) (hr : 0 < r)
    (x : σ → ℂ) (w : ι → Word) (hw : ∀ i, (w i).length ≤ B)
    (hinj : Function.Injective (fun i j ↦ (eval m n r (w i)).1 (x j))) :
    (Fintype.card ι : ℝ) ≤
      ((m.lcm n : ℝ) * siteBound (m.lcm n) (r + 1) B) ^ Fintype.card σ := by
  choose p hp hb _ hy using fun i j ↦ bounded hP hr (x j) (hw i)
  exact pack hP (by omega : m.lcm n ≠ 0) (by positivity)
    (origin r ∘ x) x _ (fun i j ↦ p i j ^ 2) _ hp (fun _ _ _ h ↦ h)
    hy hb (fun _ _ he ↦ hinj (funext fun j ↦ (he j).2))

/-- The whole input-output function on each fibre costs only one extra sign bit. -/
theorem fibre_bound (hP : 3 ≤ m.lcm n) (hr : 0 < r)
    (x : σ → ℂ) (w : ι → Word) (hw : ∀ i, (w i).length ≤ B)
    (hinj : Function.Injective (fun i j v ↦ (eval m n r (w i)).2 (frame (x j) v))) :
    (Fintype.card ι : ℝ) ≤
      (2 * (m.lcm n : ℝ) * siteBound (m.lcm n) (r + 1) B) ^ Fintype.card σ := by
  choose p hp hb hf hy using fun i j ↦ bounded hP hr (x j) (hw i)
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul]
  refine pack hP (by omega : 2 * m.lcm n ≠ 0) (by positivity)
    (origin r ∘ x) x _ p (fun i j ↦ p i j ^ 2)
    (fun i j ↦ by rw [pow_mul, hp]) (fun _ _ _ h ↦ congrArg (· ^ 2) h) hy hb ?_
  intro i k he
  apply hinj
  funext j v
  dsimp only
  rw [hf, hf, (he j).1, (he j).2]

/-- A prescribed moving-frame identity forces phase one. Only the target
radius matters and the slope factor disappears. -/
theorem matching_bound (hP : 3 ≤ m.lcm n) (hr : 0 < r) (hR : 0 ≤ R)
    (x : ℂ) (w : ι → Word) (hw : ∀ i, (w i).length ≤ B)
    (y : ι → ℂ) (hy : ∀ i, ‖y i‖ ≤ R) (hinj : Function.Injective y)
    (hf : ∀ i v, (eval m n r (w i)).2 (frame x v) = frame (y i) v) :
    (Fintype.card ι : ℝ) ≤ siteBound (m.lcm n) R B := by
  have hb (i : ι) : CyclotomicSize (m.lcm n) (2 * B) (y i - (1 : ℂ) * x) := by
    obtain ⟨p, _, hb, ht, _⟩ := bounded hP hr x (hw i)
    have he := (ht ![1, 0]).symm.trans (hf i _)
    have hi : (eval m n r (w i)).1 x = y i := congrArg Prod.fst he
    have hp : p = 1 := by
      simpa [frame, scale, affineFrame, spinPhaseMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using congrArg (fun z : SpinBundle ↦ z.2 0) he
    simpa [hp, hi] using hb
  simpa using pack hP (by decide : 1 ≠ (0 : ℕ)) hR (fun _ : Unit ↦ 0) (fun _ ↦ x)
    (fun i _ ↦ y i) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (by simp) (by simp)
    (fun i _ ↦ by simpa using hy i) (fun i _ ↦ hb i)
    (fun _ _ he ↦ hinj (he ()).2)

end TDCSG.Physics.SpinWrap

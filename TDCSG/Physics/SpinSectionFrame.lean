/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinSectionBasic

/-! # Squared phase potentials on a tree -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)} {S : Finset ι} {a : Turn ι} {p : Perm ι} {s : ι → ℂˣ}

/-- The squared phase of each step is the ratio of the squared site frames. -/
def Frame (T : Set (Turn ι)) (d : ι → ℂˣ) : Prop :=
  ∀ a ∈ T, ∀ i, (a.phase i * d i) ^ 2 = d (a.p i) ^ 2

private theorem Turn.independent {j : ι} (hj : j ∈ a.p.support) {m n : ℕ}
    (h : (a.p ^ m) j = (a.p ^ n) j) : (a.z ^ m) ^ 2 = (a.z ^ n) ^ 2 := by
  wlog hmn : m ≤ n generalizing m n
  · exact (this h.symm (le_of_not_ge hmn)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, Perm.mul_apply] at h
  have hk := (a.cycle.pow_eq_one_iff' (Perm.mem_support.mp hj)).mpr
    ((a.p ^ m).injective h.symm)
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hk
  rw [a.cycle.orderOf] at hd
  obtain ⟨l, rfl⟩ := hd
  rw [pow_add, mul_pow, pow_mul, a.lap, ← pow_mul (-1 : ℂˣ), mul_comm l, pow_mul]
  simp

private theorem Turn.frame (a : Turn ι) : ∃ d : ι → ℂˣ, Frame {a} d := by
  obtain ⟨j, hj, _⟩ := a.cycle
  have h (i : ι) : ∃ n : ℕ, i ∈ a.p.support → (a.p ^ n) j = i := by
    by_cases hi : i ∈ a.p.support
    · obtain ⟨n, _, hn⟩ := (a.cycle.sameCycle hj (Perm.mem_support.mp hi)).exists_pow_eq'
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose n hn using h
  refine ⟨fun i ↦ a.z ^ n i, ?_⟩
  rintro b (rfl : b = a) i
  by_cases hi : i ∈ b.p.support
  · rw [phase, ite_eq_left hi, ← pow_succ']
    apply Turn.independent (Perm.mem_support.mpr hj)
    rw [pow_succ', Perm.mul_apply, hn i hi, hn _ (Perm.apply_mem_support.mpr hi)]
  · simp [phase, hi, Perm.notMem_support.mp hi]

/-- A single attachment imposes just one value on the new frame. -/
theorem Tree.frame (h : Tree S T) : ∃ d : ι → ℂˣ, Frame T d := by
  induction h with
  | first a => exact a.frame
  | @attach S T h a j hj ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, he⟩ := a.frame
    let c := d j / e j
    let f (i : ι) := if i ∈ S then d i else e i * c
    have hnew (i : ι) (hi : i ∈ a.p.support) : f i = e i * c := by
      by_cases hS : i ∈ S
      · have hij := Finset.mem_inter.mpr ⟨hS, hi⟩
        rw [hj, Finset.mem_singleton] at hij
        subst i
        simp [f, c, hS]
      · exact ite_eq_right hS
    refine ⟨f, ?_⟩
    rintro b (rfl | hb) i
    · by_cases hi : i ∈ b.p.support
      · rw [hnew _ hi, hnew _ (Perm.apply_mem_support.mpr hi), ← mul_assoc, mul_pow,
          he b rfl, mul_pow]
      · simp [Turn.phase, hi, Perm.notMem_support.mp hi]
    · by_cases hi : i ∈ b.p.support
      · rw [show f i = d i from ite_eq_left (h.support_subset hb hi),
          show f (b.p i) = d (b.p i) from
            ite_eq_left (h.support_subset hb (Perm.apply_mem_support.mpr hi)), hd b hb]
      · simp [Turn.phase, hi, Perm.notMem_support.mp hi]

/-- The same frame law holds on every signed word. -/
theorem Reach.frame (h : Reach T p s) {d : ι → ℂˣ} (hd : Frame T d) (i : ι) :
    (s i * d i) ^ 2 = d (p i) ^ 2 := by
  induction h generalizing i with
  | one => simp
  | step ha => exact hd _ ha i
  | @mul p q s t _ _ ih ik =>
    rw [Perm.mul_apply, mul_assoc, mul_pow, ik, ← mul_pow, ih]
  | @inv p s _ ih =>
    have h := ih (p⁻¹ i)
    rw [Perm.inv_def, p.apply_symm_apply] at h
    rw [Perm.inv_def, mul_pow, ← h, mul_pow, inv_pow, inv_mul_cancel_left]

end TDCSG.Physics.SpinSection

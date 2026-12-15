/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinWrap
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# Finite motions and count residues for the moving spin frame

The input sites belong to a correction class intersected with a patch.
Arbitrary words may leave this set. Their phase on a spin line has bounded
order even when some blocks miss the site.
-/

@[expose] public noncomputable section

open Metric Set Equiv Filter
open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.Supercritical
open TDCSG.Physics.SpinWrap

namespace TDCSG.Physics.SurplusMemory

variable {m n : ℕ} {r t q : ℝ} {s : Word} {a : ℂ}

/-- The input alphabet, with the correction class specified by an arbitrary base site. -/
def sites (m n : ℕ) (q : ℝ) (z : ℂ) : Set ℂ :=
  {x ∈ ball (0 : ℂ) q | parameter m z x ∈ translations m n}

/-- There are always unused letters for the finite injection experiment. -/
theorem infinite_sites (h : Admissible m n) (hq : 0 < q) (z : ℂ) :
    (sites m n q z).Infinite := by
  intro hf
  have hd := dense_class (root_ne_one h.left_le) (dense_translations h) z
  obtain ⟨x, hx', hx⟩ := ((Set.Finite.countable hf).dense_compl ℝ).inter_open_nonempty _
    isOpen_ball (nonempty_ball.mpr hq : (ball (0 : ℂ) q).Nonempty)
  obtain ⟨y, hy, hy', hny⟩ := hd.inter_nhds_nonempty (inter_mem (isOpen_ball.mem_nhds hx')
    ((Set.Finite.isClosed hf).isOpen_compl.mem_nhds hx))
  exact hny ⟨hy', hy⟩

/-- Any two finite embeddings, including overlapping lists, are related by a single
literal word. No assertion about its action outside the source list is required. -/
theorem joint_matching (h : Admissible m n) (hp : Patch m n r t q s a) (hq : 0 < q)
    {z : ℂ} {ι : Type*} [Finite ι] (X Y : ι ↪ sites m n q z) :
    ∃ w : Word, ∀ i v, (eval m n r w).2 (frame (X i) v) = frame (Y i) v := by
  obtain ⟨w, hw, _⟩ := finite_matching h.left_le h.right_le (root_ne_one h.left_le)
    (dense_translations h) hp hq (finite_univ (α := ι))
    (Subtype.val_injective.comp X.injective) (Subtype.val_injective.comp Y.injective)
    finite_empty (empty_subset _) (by
      intro i _
      refine ⟨⟨(X i).property.1, notMem_empty _⟩, ⟨(Y i).property.1, notMem_empty _⟩, ?_⟩
      change parameter m (X i) (Y i) ∈ translations m n
      rw [show parameter m (X i) (Y i) =
        parameter m z (Y i) - parameter m z (X i) by unfold parameter; ring]
      exact (translations m n).sub_mem (Y i).property.2 (X i).property.2)
  exact ⟨w, fun i ↦ hw i (mem_univ _)⟩

/-- An explicit working alphabet for every admissible pair of even orders. -/
theorem even_matching (h : Admissible m n) (he : Even m) (hf : Even n) (hr : 128 ≤ r)
    {z : ℂ} {ι : Type*} [Finite ι] (X Y : ι ↪ sites m n (1 / 10) z) :
    ∃ w : Word, ∀ i v, (eval m n r w).2 (frame (X i) v) = frame (Y i) v :=
  joint_matching h (even_patch (by have := h.left_le; obtain ⟨k, hk⟩ := he; omega)
    (by have := h.right_le; obtain ⟨k, hk⟩ := hf; omega) he hf hr) (by norm_num) X Y

private theorem idle {b : Bool} {x : ℂ} (hr : 0 < r)
    (h : ¬dist x (center b) ≤ r) (k : ℤ) (v : SpinFiber) :
    (gate m n r b ^ k).2 (frame x v) = frame x v := by
  rw [gate_zpow_snd]
  apply Perm.zpow_apply_eq_self_of_apply_eq_self
  have hnot : x ∉ closedBall (center b) r := mem_closedBall.not.mpr h
  simp only [gate, frame, spinLiftGenerator, spinBundlePerm_apply, spinPerm_encode _ _ hr.le]
  rw [diskPerm_apply, diskRotation_of_notMem hnot,
    spinMatrix_of_notMem (by rwa [norm_encode_sq _ hr.le]), Matrix.one_mulVec]

private theorem block_order (h : Admissible m n) {L : ℕ} (hm : 2 * m ∣ L) (hn : 2 * n ∣ L)
    (b : Bool) (k : ℤ) : (halfPhase (order m n b) ^ k) ^ L = 1 := by
  have hd : 2 * order m n b ∣ L := by cases b <;> assumption
  have hp : order m n b ≠ 0 := by
    have := h.left_le
    have := h.right_le
    cases b <;> simp [order] <;> omega
  obtain ⟨u, rfl⟩ := hd
  rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, pow_mul,
    Nat.mul_comm 2, pow_mul, halfPhase_order hp]
  simp

/-- Every signed word has a single bounded-order phase at each site, including
sites on the rims. The endpoint is the actual plane permutation. -/
theorem word_phase_of_dvd (h : Admissible m n) (hr : 0 < r)
    {L : ℕ} (hm : 2 * m ∣ L) (hn : 2 * n ∣ L) (w : Word) (z : ℂ) :
    ∃ p : ℂ, p ^ L = 1 ∧ ∀ v,
      (eval m n r w).2 (frame z v) = frame ((eval m n r w).1 z) (scale p v) := by
  suffices ∃ y p : ℂ, p ^ L = 1 ∧
      ∀ v, (eval m n r w).2 (frame z v) = frame y (scale p v) by
    obtain ⟨y, p, hp, hv⟩ := this
    have he := eval_fst (N := m) (M := n) (R := r) w (frame z 0)
    rw [hv] at he
    exact ⟨p, hp, fun v ↦ (hv v).trans (congrArg (fun x ↦ frame x (scale p v)) he)⟩
  induction w with
  | nil => exact ⟨z, 1, one_pow _, by simp⟩
  | cons b w ih =>
    obtain ⟨b, k⟩ := b
    obtain ⟨x, p, hp, hv⟩ := ih
    by_cases hx : dist x (center b) ≤ r
    · refine ⟨rot m n b k x, halfPhase (order m n b) ^ k * p, ?_, fun v ↦ ?_⟩
      · rw [mul_pow, block_order h hm hn, hp, one_mul]
      rw [eval, Prod.snd_mul, Perm.mul_apply, hv, power hr hx, scale_mul]
    · exact ⟨x, p, hp, fun v ↦ by rw [eval, Prod.snd_mul, Perm.mul_apply, hv, idle hr hx]⟩

/-- One common exponent without computing the least common multiple. -/
theorem word_phase (h : Admissible m n) (hr : 0 < r) (w : Word) (z : ℂ) :
    ∃ p : ℂ, p ^ (2 * m * n) = 1 ∧ ∀ v,
      (eval m n r w).2 (frame z v) = frame ((eval m n r w).1 z) (scale p v) :=
  word_phase_of_dvd h hr (dvd_mul_right _ _) ⟨m, by ring⟩ w z

/-- The logical action is scalar for the entire residue class of occupations. -/
theorem sector_phase {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (w : ι → α) (p : α → ℂ) {L : ℕ} (hp : ∀ a, p a ^ L = 1)
    (hw : ∀ a, Nat.ModEq L (Fintype.card {i // w i = a}) 1) :
    ∏ i, p (w i) = ∏ a, p a := by
  rw [← Fintype.prod_fiberwise w (fun i ↦ p (w i))]
  apply Finset.prod_congr rfl
  intro a _
  have he (i : {i // w i = a}) : p (w i) = p a := congrArg p i.property
  simp only [he, Finset.prod_const, Finset.card_univ,
    pow_eq_pow_of_modEq (hw a) (hp a), pow_one]

end TDCSG.Physics.SurplusMemory

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinWrapEven
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Finite permutations and absence of a group law at fixed orders

Place the vertices of a finite collection of paths of the free group in one
correction class. For each generator match all its prescribed edges simultaneously.
The resulting substitution may depend on the finite collection.
-/

@[expose] public noncomputable section

open Metric Set Filter Topology Equiv
open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.Supercritical

namespace TDCSG.Physics.SpinWrap

variable {m n : ℕ} {r t : ℝ} {x y d a : ℂ} {s : Word}

variable {q : ℝ} {α : Type*}

/-- The correction class of zero in any positive ball contains every countable register. -/
theorem register (h : Admissible m n) (hq : 0 < q) (ι : Type*) [Countable ι] :
    ∃ X : ι ↪ ℂ, (∀ i, X i ∈ ball 0 q) ∧ ∀ i j,
      parameter m (X i) (X j) ∈ translations m n := by
  let D := {y | parameter m 0 y ∈ translations m n}
  have hd : Dense D := dense_class (root_ne_one h.left_le) (dense_translations h) 0
  have hi : (D ∩ ball 0 q).Infinite := by
    intro hf
    change (D ∩ ball 0 q).Finite at hf
    obtain ⟨z, hz, hz'⟩ := ((Set.Finite.countable hf).dense_compl ℝ).inter_open_nonempty _
      isOpen_ball (nonempty_ball.mpr hq : (ball (0 : ℂ) q).Nonempty)
    obtain ⟨y, hy, hy', hny⟩ := hd.inter_nhds_nonempty (inter_mem (isOpen_ball.mem_nhds hz)
      ((Set.Finite.isClosed hf).isOpen_compl.mem_nhds hz'))
    exact hny ⟨hy, hy'⟩
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let e := Set.Infinite.natEmbedding _ hi
  refine ⟨(⟨f, hf⟩ : ι ↪ ℕ).trans (e.trans (Function.Embedding.subtype _)),
    fun i ↦ (e (f i)).property.2, fun i j ↦ ?_⟩
  change parameter m (e (f i)).val (e (f j)).val ∈ translations m n
  rw [show parameter m (e (f i)).val (e (f j)).val =
    parameter m 0 (e (f j)).val - parameter m 0 (e (f i)).val by unfold parameter; ring]
  exact (translations m n).sub_mem (e (f j)).property.1 (e (f i)).property.1

/-- One fixed system has working sets of any finite size with all permutations available. -/
theorem every_size (h : Admissible m n) (he : Even m) (hf : Even n) (hr : 128 ≤ r)
    (k : ℕ) : ∃ X : Fin k ↪ ℂ, (∀ i, X i ∈ ball 0 (1 / 10)) ∧
      ∀ σ : Perm (Fin k), ∃ w : Word, ∀ i v, (eval m n r w).2 (frame (X i) v) =
        frame (X (σ i)) v := by
  have hp := even_patch (m := m) (n := n) (by have := h.left_le; obtain ⟨k, hk⟩ := he; omega)
    (by have := h.right_le; obtain ⟨k, hk⟩ := hf; omega) he hf hr
  obtain ⟨X, hx, hc⟩ := register h (by norm_num : (0 : ℝ) < 1 / 10) (Fin k)
  exact ⟨X, hx, permutations h hp (by norm_num) X.injective hx hc⟩

private theorem path (w b : FreeGroup α) :
    ∃ S : Set (FreeGroup α), S.Finite ∧ ∀ {β : Type} (X : FreeGroup α → β) (p : α → Perm β),
      (∀ i z, z ∈ S → p i (X z) = X (FreeGroup.of i * z)) →
        FreeGroup.lift p w (X b) = X (w * b) := by
  induction w using FreeGroup.induction_on generalizing b with
  | one => exact ⟨∅, finite_empty, by simp⟩
  | of i =>
    exact ⟨{b}, finite_singleton _, fun X p h ↦ by rw [FreeGroup.lift_apply_of, h i b rfl]⟩
  | inv_of i _ =>
    refine ⟨{(FreeGroup.of i)⁻¹ * b}, finite_singleton _, fun X p h ↦ ?_⟩
    rw [map_inv, FreeGroup.lift_apply_of, Perm.inv_eq_iff_eq, h _ _ rfl, mul_inv_cancel_left]
  | mul u v hu hv =>
    obtain ⟨A, ha, ha'⟩ := hu (v * b)
    obtain ⟨B, hb, hb'⟩ := hv b
    refine ⟨A ∪ B, ha.union hb, fun X p h ↦ ?_⟩
    rw [map_mul, Perm.mul_apply, hb' X p (fun i z hz ↦ h i z (.inr hz)),
      ha' X p (fun i z hz ↦ h i z (.inl hz)), mul_assoc]

/-- Simultaneously separate any finite set of formal words at a single site. The
plane endpoints are distinct, with trivial spin transport in their moving frames. -/
theorem distinguish [Countable α] (h : Admissible m n) (hp : Patch m n r t q s a)
    (hq : 0 < q) {W : Set (FreeGroup α)} (hW : W.Finite) :
    ∃ (u : α → Word) (X : FreeGroup α ↪ ℂ), (∀ w, X w ∈ ball 0 q) ∧ ∀ w ∈ W,
      (FreeGroup.lift (fun i ↦ (eval m n r (u i)).1) w) (X 1) = X w ∧
      ∀ v, (FreeGroup.lift (fun i ↦ (eval m n r (u i)).2) w) (frame (X 1) v) =
        frame (X w) v := by
  classical
  have hsurj : Function.Surjective (FreeGroup.mk (α := α)) := by
    intro w
    exact Quot.inductionOn w fun l ↦ ⟨l, rfl⟩
  let _ : Countable (FreeGroup α) := Function.Surjective.countable hsurj
  obtain ⟨X, hx, hc⟩ := register h hq (FreeGroup α)
  choose S hfin hs using fun w : FreeGroup α ↦ path w 1
  have hI := hW.biUnion fun w _ ↦ hfin w
  have hmatch (i : α) : ∃ u : Word, ∀ z ∈ ⋃ w ∈ W, S w, ∀ v,
      (eval m n r u).2 (frame (X z) v) = frame (X (FreeGroup.of i * z)) v := by
    obtain ⟨u, hu, _⟩ := finite_matching h.left_le h.right_le (root_ne_one h.left_le)
      (dense_translations h) hp hq hI X.injective
      (X.injective.comp (mul_right_injective (FreeGroup.of i))) finite_empty (empty_subset _)
      (fun z _ ↦ ⟨⟨hx z, notMem_empty _⟩, ⟨hx _, notMem_empty _⟩, hc z _⟩)
    exact ⟨u, hu⟩
  choose u hu using hmatch
  refine ⟨u, X, hx, fun w hw ↦ ?_⟩
  have hg (i : α) (z : FreeGroup α) (hz : z ∈ S w) :=
    hu i z (mem_iUnion₂.mpr ⟨w, hw, hz⟩)
  constructor
  · rw [hs w X _ (fun i z hz ↦ ?_), mul_one]
    have h' := congrArg Prod.fst (hg i z hz 0)
    rw [eval_fst] at h'
    exact h'
  · intro v
    rw [hs w (fun z ↦ frame (X z) v) _ (fun i z hz ↦ hg i z hz v), mul_one]

/-- The actual planar disk action obeys no nontrivial group law, already at fixed
even admissible orders and fixed radius at least 128. -/
theorem no_law [Countable α] (h : Admissible m n) (he : Even m) (hf : Even n)
    (hr : 128 ≤ r) {w : FreeGroup α} (hw : w ≠ 1) :
    ∃ u : α → Word, FreeGroup.lift (fun i ↦ (eval m n r (u i)).1) w ≠ 1 := by
  have hp := even_patch (m := m) (n := n) (by have := h.left_le; obtain ⟨k, hk⟩ := he; omega)
    (by have := h.right_le; obtain ⟨k, hk⟩ := hf; omega) he hf hr
  obtain ⟨u, X, _, h'⟩ := distinguish h hp (by norm_num) (finite_singleton w)
  refine ⟨u, fun heq ↦ ?_⟩
  have ha := (h' w rfl).1
  rw [heq, Perm.one_apply] at ha
  exact hw (X.injective ha.symm)

end TDCSG.Physics.SpinWrap

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Boundary
public import TDCSG.Family.IsolationContacts
import TDCSG.Family.WordIsolation
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Set.Finite.List

/-!
# Exact word isolation

FinitelyIsolated n r p ↔ one positive word isolates p ↔ positive words of uniformly
bounded length localize p to arbitrary precision. For n ≠ 0 and 0 < r this implies
algebraicity of r. The boundary of a validity domain lies on its prefix circles.
-/

@[expose] public section

open Metric Set TDCSG.Family
open scoped Real

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ}

/-- Three genuine contacts suffice for exact isolation. Their open disks have no
common point, while their closed disks meet precisely at the seed. -/
theorem exists_three_contacts_of_finitelyIsolated (hn : n ≠ 0) (hr : 0 < r)
    (hp : FinitelyIsolated n r p) :
    ∃ I : Finset (frameContactCenters n r p), I.card ≤ 3 ∧
      ¬ (⋂ a ∈ I, ball (a : ℂ) r).Nonempty ∧
      ∀ q : ℂ, (∀ a ∈ I, q ∈ closedBall (a : ℂ) r) → q = p := by
  classical
  let B := frameContactCenters n r p
  let : Fintype B := (finite_frameContactCenters hn : B.Finite).fintype
  have huniq := (finitelyIsolated_iff_unique_enclosing_frameContactCenters hn).1 hp
  have hne : B.Nonempty := by
    by_contra h
    have he := huniq (p + 1) (by
      change B ⊆ _
      rw [not_nonempty_iff_eq_empty.mp h]
      exact empty_subset _)
    simp at he
  have hI : ∃ I : Finset B, I.card ≤ 3 ∧ ¬ (⋂ a ∈ I, ball (a : ℂ) r).Nonempty := by
    by_contra! h
    obtain ⟨q, hq⟩ := Convex.helly_theorem' (𝕜 := ℝ) (s := Finset.univ)
      (F := fun a : B ↦ ball (a : ℂ) r) (fun _ _ ↦ convex_ball _ _)
      (fun I _ hI ↦ h I (by simpa only [Complex.finrank_real_complex] using hI))
    have hball (a : B) : q ∈ ball (a : ℂ) r := mem_iInter₂.1 hq a (Finset.mem_univ _)
    obtain rfl := huniq q fun a ha ↦
      mem_closedBall_comm.1 (ball_subset_closedBall (hball ⟨a, ha⟩))
    obtain ⟨a, ha⟩ := hne
    exact (mem_ball'.1 (hball ⟨a, ha⟩)).ne (mem_sphere.1 ha.2)
  obtain ⟨I, hcard, hempty⟩ := hI
  refine ⟨I, hcard, hempty, fun q hq ↦ ?_⟩
  by_contra hne
  have hdist : 0 < dist p q := dist_pos.2 (Ne.symm hne)
  have hs : √(r ^ 2 - dist p q ^ 2 / 4) < r :=
    (Real.sqrt_lt' hr).2 (sub_lt_self _ (by positivity))
  apply hempty
  refine ⟨(p + q) / 2, mem_iInter₂.2 fun a ha ↦ closedBall_subset_ball hs ?_⟩
  exact midpoint_mem_smaller_closedBall
    (mem_closedBall_comm.1 (sphere_subset_closedBall a.property.2)) (hq a ha)

/-- Finitely many signed disk tests can be replaced by at most three positive paths
ending at boundary contacts. -/
theorem exists_three_words_of_finitelyIsolated (hn : n ≠ 0) (hr : 0 < r)
    (hp : FinitelyIsolated n r p) :
    ∃ W : Finset (List Letter), W.card ≤ 3 ∧ (∀ w ∈ W, WordValid n r w p p) ∧
      ∀ q : ℂ, (∀ w ∈ W, WordValid n r w q q) → q = p := by
  obtain ⟨I, hI, -, huniq⟩ := exists_three_contacts_of_finitelyIsolated hn hr hp
  choose w hw htest using fun a : frameContactCenters n r p ↦
    exists_word_of_frameTestCenter hn a.property.1
  refine ⟨I.image w, Finset.card_image_le.trans hI, ?_, fun q hq ↦ huniq q fun a ha ↦ ?_⟩
  · intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    exact hw a
  · exact htest a _ _ (hq _ (Finset.mem_image_of_mem w ha))

/-- Exact finite isolation is equivalent to one positive returning word with a singleton
validity domain. -/
theorem finitelyIsolated_iff_returning_word (hn : n ≠ 0) (hr : 0 < r) :
    FinitelyIsolated n r p ↔ ∃ w : List Letter, (∀ z, globalWord n w z = z) ∧
      WordValid n r w p p ∧ ∀ q, WordValid n r w q q → q = p := by
  constructor
  · intro hp
    obtain ⟨W, -, hW, huniq⟩ := exists_three_words_of_finitelyIsolated hn hr hp
    obtain ⟨w, -, he, hw⟩ := exists_returning_word W
    exact ⟨w, he n, (hw _ _ _).2 hW, fun q hq ↦ huniq q ((hw _ _ _).1 hq)⟩
  · rintro ⟨w, -, hp, huniq⟩
    obtain ⟨T, hT⟩ := exists_wordTests n r w 1
    exact ⟨T, fun q hq ↦ huniq q ((hT q).2 fun t ht ↦ (hq t ht).1 ((hT p).1 hp t ht))⟩

/-- Even the complete table of yes and no answers up to a fixed length isolates only
finitely isolated seeds. Conversely one finite length suffices for each such seed. -/
theorem finitelyIsolated_iff_bounded_word_signature (hn : n ≠ 0) (hr : 0 < r) :
    FinitelyIsolated n r p ↔ ∃ L : ℕ, ∀ q : ℂ, (∀ w : List Letter, w.length ≤ L →
      (WordValid n r w p p ↔ WordValid n r w q q)) → q = p := by
  classical
  constructor
  · intro hp
    obtain ⟨w, -, hw, huniq⟩ := (finitelyIsolated_iff_returning_word hn hr).1 hp
    exact ⟨w.length, fun q hq ↦ huniq q ((hq w le_rfl).1 hw)⟩
  · rintro ⟨L, hL⟩
    let : Finite Letter := Finite.of_surjective
      (fun i : Fin 4 ↦ ![Letter.a, .aInv, .b, .bInv] i) (by
        intro l
        cases l
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
    let W := (List.finite_length_le Letter L).toFinset
    choose T hT using fun w ↦ exists_wordTests n r w 1
    refine ⟨W.biUnion T, fun q hq ↦ hL q fun w hw ↦ ?_⟩
    have hwW : w ∈ W := (Set.Finite.mem_toFinset _).2 hw
    refine (hT w p).trans (Iff.trans ?_ (hT w q).symm)
    exact forall_congr' fun t ↦ forall_congr' fun ht ↦ hq t (Finset.mem_biUnion.2 ⟨w, hwW, ht⟩)

/-- Word length may stay bounded at all precisions exactly for finitely isolated seeds.
There is no identity-action requirement on the approximating words. -/
theorem finitelyIsolated_iff_bounded_word_length (hn : n ≠ 0) (hr : 0 < r) :
    FinitelyIsolated n r p ↔ ∃ L : ℕ, ∀ ε : ℝ, 0 < ε → ∃ w : List Letter, w.length ≤ L ∧
      WordValid n r w p p ∧ ∀ q, WordValid n r w q q → q ∈ ball p ε := by
  constructor
  · intro hp
    obtain ⟨w, -, hw, hu⟩ := (finitelyIsolated_iff_returning_word hn hr).1 hp
    exact ⟨w.length, fun _ hε ↦ ⟨w, le_rfl, hw, fun q hq ↦ hu q hq ▸ mem_ball_self hε⟩⟩
  · rintro ⟨L, hL⟩
    refine (finitelyIsolated_iff_bounded_word_signature hn hr).2 ⟨L, fun q hq ↦ ?_⟩
    by_contra hne
    obtain ⟨v, hv, hp, hu⟩ := hL _ (dist_pos.2 hne)
    exact lt_irrefl _ (mem_ball.1 (hu q ((hq v hv).1 hp)))

/-- Outside the rotation field, even the best positive word of bounded length fails at
some positive precision. The same holds when the squared radius is outside the field. -/
theorem exists_precision_defeating_short_words (hn : n ≠ 0) (hr : 0 < r)
    (h : p ∉ cyclotomicField n ∨ (r : ℂ) ^ 2 ∉ cyclotomicField n) (L : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : List Letter, w.length ≤ L → WordValid n r w p p →
      ∃ q, WordValid n r w q q ∧ ε ≤ dist q p := by
  have hnot : ¬ FinitelyIsolated n r p := by
    intro hp
    obtain ⟨ha, hb⟩ := mem_cyclotomicField_and_sq_of_finitelyIsolated hn hp
    exact h.elim (fun h ↦ h ha) (fun h ↦ h hb)
  rw [finitelyIsolated_iff_bounded_word_length hn hr] at hnot
  simp only [mem_ball] at hnot
  push Not at hnot
  exact hnot L

private theorem dist_globalWord (n : ℕ) (w : List Letter) (p q : ℂ) :
    dist (globalWord n w p) (globalWord n w q) = dist p q := by
  induction w generalizing p q with
  | nil => rfl
  | cons l w ih =>
    rw [globalWord, globalWord, ih, dist_eq_norm, dist_eq_norm,
      show l.glob n p - l.glob n q = l.factor n * (p - q) by simp only [Letter.glob]; ring,
      norm_mul, l.norm_factor, one_mul]

/-- Each letter contributes its disk center pulled back through the preceding prefix.
Repeated centers count only once. The same centers work at every radius. -/
theorem exists_prefix_centers (n : ℕ) (w : List Letter) :
    ∃ D : Finset ℂ, D.card ≤ w.length ∧
      (∀ a ∈ D, ∃ (u : List Letter) (l : Letter) (v : List Letter),
        w = u ++ l :: v ∧ a = globalWord n (u.reverse.map inverseLetter) l.center) ∧
      ∀ (r : ℝ) (q : ℂ), WordValid n r w q q ↔ ∀ a ∈ D, q ∈ closedBall a r := by
  classical
  induction w using List.reverseRecOn with
  | nil => exact ⟨∅, by simp, by simp, by simp [WordValid]⟩
  | append_singleton w l ih =>
    obtain ⟨D, hD, hprefix, hv⟩ := ih
    let a := globalWord n (w.reverse.map inverseLetter) l.center
    refine ⟨insert a D, ?_, ?_, ?_⟩
    · rw [List.length_append]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hD 1)
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨w, l, [], rfl, rfl⟩
      · obtain ⟨u, k, v, rfl, he⟩ := hprefix b hb
        exact ⟨u, k, v ++ [l], by simp, he⟩
    · intro r q
      rw [wordValid_snoc_self_iff, hv, Finset.forall_mem_insert, and_comm, mem_closedBall,
        ← dist_globalWord n (w.reverse.map inverseLetter) (globalWord n w q) l.center,
        globalWord_reverse_inverse]
      rfl

/-- The frontier consists exactly of the parts of the prefix circles satisfying all
other disk constraints. This includes isolated points. -/
theorem exists_prefix_circles_frontier (n : ℕ) (w : List Letter) :
    ∃ D : Finset ℂ, D.card ≤ w.length ∧
      (∀ a ∈ D, ∃ (u : List Letter) (l : Letter) (v : List Letter),
        w = u ++ l :: v ∧ a = globalWord n (u.reverse.map inverseLetter) l.center) ∧
      ∀ r : ℝ, 0 < r → frontier {q : ℂ | WordValid n r w q q} =
        (⋂ a ∈ D, closedBall a r) ∩ ⋃ a ∈ D, sphere a r := by
  obtain ⟨D, hd, hprefix, hv⟩ := exists_prefix_centers n w
  refine ⟨D, hd, hprefix, fun r hr ↦ ?_⟩
  have he : {q : ℂ | WordValid n r w q q} = ⋂ a ∈ D, closedBall a r := by
    ext q
    exact (hv r q).trans mem_iInter₂.symm
  have hc : IsClosed (⋂ a ∈ D, closedBall a r) :=
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closedBall
  have ho : IsOpen (⋂ a ∈ D, ball a r) := isOpen_biInter_finset fun _ _ ↦ isOpen_ball
  rw [he, frontier, hc.closure_eq]
  ext q
  constructor
  · rintro ⟨hq, hn⟩
    refine ⟨hq, ?_⟩
    by_contra h
    apply hn
    apply interior_maximal (fun x hx ↦ mem_iInter₂.2 fun a ha ↦
      ball_subset_closedBall (mem_iInter₂.1 hx a ha)) ho
    refine mem_iInter₂.2 fun a ha ↦ mem_ball.2 ?_
    exact (mem_closedBall.1 (mem_iInter₂.1 hq a ha)).lt_of_ne fun he ↦
      h (mem_iUnion₂.2 ⟨a, ha, mem_sphere.2 he⟩)
  · rintro ⟨hq, hs⟩
    obtain ⟨a, ha, hqa⟩ := mem_iUnion₂.1 hs
    refine ⟨hq, fun hi ↦ ?_⟩
    have hm : q ∈ interior (closedBall a r) :=
      interior_mono (fun _ hx ↦ mem_iInter₂.1 hx a ha) hi
    rw [interior_closedBall _ hr.ne'] at hm
    exact (mem_ball.1 hm).ne (mem_sphere.1 hqa)

end TDCSG.CriticalRadius

end

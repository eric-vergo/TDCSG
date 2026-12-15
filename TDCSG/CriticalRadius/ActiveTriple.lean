/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.MixedFrameGapRay
public import TDCSG.CriticalRadius.ReducedPairTriples
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Supporting triples from mixed-order walks

Every block of an injective active frame ray carries a supporting triple of its own
minimum disk. The center of that disk obeys a squared displacement bound.
-/

@[expose] public section

open Complex Metric Set Filter Topology TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ActiveTriple

open ProjectionHeight ReducedPair

/-- Three tests, possibly repeated, forbid every open disk of radius `r`. -/
def Supports (x : Triple) (r : ℝ) : Prop := ∀ q : ℂ, ∃ j, r ≤ dist (x j) q

variable {x : Triple} {p q : ℂ} {r R : ℝ} {m n k : ℕ}

private theorem interpolate (a p q : ℂ) (t : ℝ) :
    dist a (p + t • (q - p)) ^ 2 =
      dist a p ^ 2 + t * (dist a q ^ 2 - dist a p ^ 2 - (1 - t) * dist p q ^ 2) := by
  simp only [dist_eq_norm, Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im,
    real_smul, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

/-- Some contact witnesses the full squared cost of moving the center, in each direction. -/
private theorem far_contact (A : Finset ℂ) (hr : 0 ≤ r)
    (ha : ∀ a ∈ A, dist a p ≤ r) (hs : ∀ y : ℂ, ∃ a ∈ A, r ≤ dist a y) (q : ℂ) :
    ∃ a ∈ A, dist a p = r ∧ r ^ 2 + dist p q ^ 2 ≤ dist a q ^ 2 := by
  by_contra! h
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ (A : Set ℂ),
      dist a (p + t • (q - p)) ^ 2 < r ^ 2 := by
    rw [eventually_all_finite (Finset.finite_toSet A)]
    intro a ham
    rcases (ha a ham).lt_or_eq with hl | hl
    · have hc : Continuous (fun t : ℝ ↦ dist a (p + t • (q - p)) ^ 2) := by fun_prop
      exact (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
        (gt_mem_nhds (by simpa using pow_lt_pow_left₀ hl dist_nonneg (by decide : 2 ≠ 0)))
    · have hc : Continuous (fun t : ℝ ↦
          dist a q ^ 2 - dist a p ^ 2 - (1 - t) * dist p q ^ 2) := by fun_prop
      have hn := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
        (gt_mem_nhds (a := (0 : ℝ)) (by dsimp; nlinarith [h a ham hl]))
      filter_upwards [hn, self_mem_nhdsWithin] with t ht ht'
      rw [interpolate, hl, add_lt_iff_neg_left]
      exact mul_neg_of_pos_of_neg ht' (hl ▸ ht)
  obtain ⟨t, ht⟩ := he.exists
  obtain ⟨a, ham, haf⟩ := hs (p + t • (q - p))
  exact (ht a ham).not_ge (pow_le_pow_left₀ hr haf _)

/-- Even for a separately chosen center `q`, the coefficient of the squared displacement is one. -/
theorem Supports.center_bound (h : Supports x r) (hr : 0 ≤ r)
    (hp : ∀ j, dist (x j) p ≤ r) (hq : ∀ j, dist (x j) q ≤ R) :
    r ^ 2 + dist p q ^ 2 ≤ R ^ 2 := by
  classical
  let A := Finset.univ.image x
  have ha (a : ℂ) (ham : a ∈ A) : ∃ j, x j = a := by simpa [A] using ham
  obtain ⟨a, ham, _, hle⟩ := far_contact A hr (p := p)
    (fun a ham ↦ by obtain ⟨j, rfl⟩ := ha a ham; exact hp j)
    (fun y ↦ by obtain ⟨j, hj⟩ := h y; exact ⟨x j, by simp [A], hj⟩) q
  obtain ⟨j, rfl⟩ := ha a ham
  exact hle.trans (pow_le_pow_left₀ dist_nonneg (hq j) _)

/-- Only contacts are needed. Pad a support of size one or two by repetition. -/
theorem supporting_triple (A : Finset ℂ) (hr : 0 ≤ r)
    (ha : ∀ a ∈ A, dist a p ≤ r) (hs : ∀ y : ℂ, ∃ a ∈ A, r ≤ dist a y) :
    ∃ x : Triple, (∀ j, x j ∈ A ∧ dist (x j) p = r) ∧ Supports x r := by
  classical
  let B := A.filter fun a ↦ dist a p = r
  have hb : ∃ I ⊆ B, I.card ≤ 3 ∧ ∀ y : ℂ, ∃ a ∈ I, r ≤ dist a y := by
    by_contra! h
    have hu (I : Finset ℂ) (hi : I ⊆ B) (hc : I.card ≤ Module.finrank ℝ ℂ + 1) :
        (⋂ a ∈ I, ball a r).Nonempty := by
      obtain ⟨q, hq⟩ := h I hi (by simpa only [finrank_real_complex] using hc)
      exact ⟨q, mem_iInter₂.mpr fun a ham ↦ mem_ball_comm.mpr (hq a ham)⟩
    obtain ⟨q, hq⟩ := Convex.helly_theorem' (𝕜 := ℝ) (s := B)
      (F := fun a ↦ ball a r) (fun _ _ ↦ convex_ball _ _) hu
    obtain ⟨a, ham, he, hf⟩ := far_contact A hr ha hs q
    have hl : dist a q < r := mem_ball_comm.mp (mem_iInter₂.mp hq a
      (Finset.mem_filter.mpr ⟨ham, he⟩))
    nlinarith [dist_nonneg (x := a) (y := q), sq_nonneg (dist p q)]
  obtain ⟨I, hi, hc, hs⟩ := hb
  obtain ⟨a, ha, _⟩ := hs p
  let : Nonempty I := ⟨⟨a, ha⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin 3) (by simpa)
  refine ⟨fun j ↦ (Function.invFun e j).val,
    fun j ↦ Finset.mem_filter.mp (hi (Function.invFun e j).property), ?_⟩
  intro y
  obtain ⟨b, hb, hl⟩ := hs y
  exact ⟨e ⟨b, hb⟩, by dsimp only; rw [Function.leftInverse_invFun e.injective ⟨b, hb⟩]; exact hl⟩

private theorem minimize (A : Finset ℂ) (hn : A.Nonempty) :
    ∃ p : ℂ, ∃ r : ℝ, 0 ≤ r ∧ (∀ a ∈ A, dist a p ≤ r) ∧
      ∀ y : ℂ, ∃ a ∈ A, r ≤ dist a y := by
  let f := fun y : ℂ ↦ A.sup' hn fun a ↦ dist a y
  have hc : Continuous f := Continuous.finset_sup'_apply (f := fun a y ↦ dist a y) hn
    fun _ _ ↦ continuous_const.dist continuous_id
  obtain ⟨a, ha⟩ := hn
  have hm (y : ℂ) : y ∈ closedBall a (f y) :=
    mem_closedBall_comm.mpr (Finset.le_sup' (fun z ↦ dist z y) ha)
  obtain ⟨p, _, hp⟩ := (isCompact_closedBall a (f a)).exists_isMinOn
    ⟨a, hm a⟩ hc.continuousOn
  refine ⟨p, f p, dist_nonneg.trans (mem_closedBall.mp (hm p)),
    fun b hb ↦ Finset.le_sup' (fun z ↦ dist z p) hb, ?_⟩
  intro y
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_sup' (s := A) ⟨a, ha⟩ (fun z ↦ dist z y)
  refine ⟨b, hb, ?_⟩
  rw [← he]
  rcases le_total (f y) (f a) with hl | hl
  · exact hp (closedBall_subset_closedBall hl (hm y))
  · exact (hp (hm a)).trans hl

/-- The maximizing triple can be selected among the actual tests of a short optimal
tree, without changing its center. -/
theorem tree (h : Admissible m n) (k : ℕ) :
    ∃ (F : Finset (ℂ × ℂ)) (A : Finset ℂ) (p : ℂ) (x : Triple),
      F.card = k + 2 ∧ A.card ≤ k + 1 ∧
      (∀ f ∈ F, ∃ i ≤ k + 1, Path m n A i f) ∧
      (A : Set ℂ) ⊆ closedBall p (threshold m n k) ∧
      (∀ j, x j ∈ A ∧ dist (x j) p = threshold m n k) ∧ Supports x (threshold m n k) := by
  obtain ⟨F, A, hf, ha, _, hp, hl⟩ := threshold_support h k
  obtain ⟨p, hs⟩ := hl.1
  have hn : A.Nonempty := by
    by_contra! he
    have : threshold m n k ≤ threshold m n k - 1 := hl.2 ⟨p, by simp [he]⟩
    linarith
  refine ⟨F, A, p, ?_⟩
  suffices ∃ x : Triple, (∀ j, x j ∈ A ∧ dist (x j) p = threshold m n k) ∧
      Supports x (threshold m n k) by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hf, ha, hp, hs, hx⟩
  apply supporting_triple A (nonneg_of_mem_radii (isLeast_threshold h k).1)
    (fun _ ham ↦ mem_closedBall.mp (hs ham))
  intro q
  obtain ⟨a, ham, hm⟩ := Finset.exists_max_image A (fun b ↦ dist b q) hn
  exact ⟨a, ham, hl.2 ⟨q, fun b hb ↦ hm b hb⟩⟩

/-- Every center sees a test at or beyond the threshold in each consecutive block. -/
theorem block (h : Admissible m n) (a : ActiveFrameRay m n p R) (s k : ℕ) (q : ℂ) :
    ∃ j ∈ Ico s (s + (k + 1)), threshold m n k ≤ dist (a.test j) q := by
  let b : ActiveFrameRay m n q (R + dist p q) := { a with
    active := fun j ↦ mem_closedBall.mpr ((dist_triangle _ p q).trans
      (add_le_add_left (mem_closedBall.mp (a.active j)) _)) }
  obtain ⟨j, hj, hl⟩ := b.exists_mem_block_threshold_le_dist (k := k) h s
  exact ⟨j, hj, by rw [dist_comm]; exact hl⟩

/-- Select three rim tests in every window. The same disk encloses the entire window. -/
theorem window (h : Admissible m n) (a : ActiveFrameRay m n p R) (s k : ℕ) :
    ∃ (u : Fin 3 → ℕ) (q : ℂ) (r : ℝ), threshold m n k ≤ r ∧ r ≤ R ∧
      (∀ i ∈ Ico s (s + (k + 1)), dist (a.test i) q ≤ r) ∧
      (∀ j, u j ∈ Ico s (s + (k + 1)) ∧ dist (a.test (u j)) q = r) ∧
      Supports (a.test ∘ u) r ∧ r ^ 2 + dist q p ^ 2 ≤ R ^ 2 := by
  classical
  let A := (Finset.Ico s (s + (k + 1))).image a.test
  have ha (z : ℂ) : z ∈ A ↔ ∃ j ∈ Ico s (s + (k + 1)), a.test j = z := by simp [A]
  obtain ⟨q, r, hr, hs, ht⟩ := minimize A ⟨a.test s, (ha _).mpr ⟨s, ⟨le_rfl, by omega⟩, rfl⟩⟩
  obtain ⟨x, hx, hf⟩ := supporting_triple A hr hs ht
  choose u hu he using fun j ↦ (ha _).mp (hx j).1
  have he' : a.test ∘ u = x := funext he
  obtain ⟨i, hi, hm⟩ := block h a s k q
  have hl (l) (hl : l ∈ Ico s (s + (k + 1))) := hs _ ((ha _).mpr ⟨l, hl, rfl⟩)
  have hp (j) : dist (x j) p ≤ R := by rw [← he j]; exact a.active _
  obtain ⟨j, hj⟩ := hf p
  exact ⟨u, q, r, hm.trans (hl i hi), hj.trans (hp j), hl,
    fun l ↦ ⟨hu l, by rw [he]; exact (hx l).2⟩, he'.symm ▸ hf,
    hf.center_bound hr (fun l ↦ (hx l).2.le) hp⟩

end TDCSG.CriticalRadius.ActiveTriple

end

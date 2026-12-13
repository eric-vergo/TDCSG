/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameReturnTube
import TDCSG.Family.ShiftWord

/-!
# Chains with a prescribed linear factor

A chain joins infinite-orbit seeds by active words and short jumps. Only the words
contribute to its linear factor. If arbitrarily short independent shifts are available
at every seed, then increasing the radius by the jump bound realizes the chain as
a limit of words with exactly that factor.
-/

@[expose] public section

open Metric Set TDCSG.CriticalRadius

namespace TDCSG.Family

/-- A chain of frames and jumps of length strictly below `δ` between infinite-orbit
seeds. In a composite chain the later frame acts on the left. -/
inductive FrameChain (n : ℕ) (R δ : ℝ) : ℂ → ℂ → ℂ → Prop
  /-- The empty chain at a seed. -/
  | refl {x : ℂ} (hx : (orbit n n R R x).Infinite) : FrameChain n R δ x x 1
  /-- A valid word acts with its own linear factor. -/
  | frame {x y α : ℂ} (hx : (orbit n n R R x).Infinite) (hy : y ∈ frameEndpoints n R x α) :
      FrameChain n R δ x y α
  /-- A jump preserves the linear factor. -/
  | jump {x y : ℂ} (hx : (orbit n n R R x).Infinite) (hy : (orbit n n R R y).Infinite)
      (hd : dist x y < δ) : FrameChain n R δ x y 1
  /-- Concatenate chains and multiply their factors. -/
  | trans {x y z α β : ℂ} (h : FrameChain n R δ x y α) (h' : FrameChain n R δ y z β) :
      FrameChain n R δ x z (β * α)

variable {n : ℕ} {R δ η t : ℝ} {x y α : ℂ}

/-- The linear part of a valid word is an `n`th root of unity. -/
theorem pow_eq_one_of_mem_frameEndpoints (hn : n ≠ 0) (hy : y ∈ frameEndpoints n R x α) :
    α ^ n = 1 :=
  ((mem_frameEndpoints_iff_reachableFrame hn).mp hy).pow_fst_eq_one hn

/-- The inverse word gives the reverse frame at the same radius. -/
theorem mem_frameEndpoints_symm (hn : n ≠ 0) (hy : y ∈ frameEndpoints n R x α) :
    x ∈ frameEndpoints n R y α⁻¹ := by
  have ha := Complex.norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_frameEndpoints hn hy) hn
  have ha₀ := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  obtain ⟨w, hw, hg⟩ := hy
  have he : globalWord n w x = y := by simp [hg]
  refine ⟨w.reverse.map inverseLetter, he ▸ wordValid_reverse_inverse hw, fun z ↦ ?_⟩
  have hpre : globalWord n w (α⁻¹ * (z - y) + x) = z := by
    rw [hg, add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ ha₀, one_mul, sub_add_cancel]
  exact (congrArg (globalWord n (w.reverse.map inverseLetter)) hpre.symm).trans
    (globalWord_reverse_inverse n w _)

namespace FrameChain

/-- The initial seed has infinite orbit. -/
theorem infinite_left (h : FrameChain n R δ x y α) : (orbit n n R R x).Infinite := by
  induction h with
  | refl hx | frame hx _ | jump hx _ _ => exact hx
  | trans _ _ ih _ => exact ih

/-- The terminal seed has infinite orbit. -/
theorem infinite_right (h : FrameChain n R δ x y α) : (orbit n n R R y).Infinite := by
  induction h with
  | refl hx => exact hx
  | frame hx hy =>
    have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
    rwa [orbit_eq_of_mem (frameEndpoints_subset_orbit hn hy)]
  | jump _ hy _ => exact hy
  | trans _ _ _ ih => exact ih

/-- A chain preserves the root-of-unity constraint on the linear factor. -/
theorem pow_eq_one (h : FrameChain n R δ x y α) : α ^ n = 1 := by
  induction h with
  | refl | jump => exact one_pow _
  | frame hx hy =>
    exact pow_eq_one_of_mem_frameEndpoints
      (order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩) hy
  | trans _ _ ih ih' => rw [mul_pow, ih, ih', one_mul]

/-- Reversing a chain inverts its factor. -/
theorem symm (h : FrameChain n R δ x y α) : FrameChain n R δ y x α⁻¹ := by
  induction h with
  | refl hx => rw [inv_one]; exact .refl hx
  | frame hx hy =>
    have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
    exact .frame (by rwa [orbit_eq_of_mem (frameEndpoints_subset_orbit hn hy)])
      (mem_frameEndpoints_symm hn hy)
  | jump hx hy hd =>
    rw [inv_one]
    exact .jump hy hx (by rwa [dist_comm])
  | trans _ _ ih ih' => rw [mul_inv_rev]; exact ih'.trans ih

/-- Enlarging the jump bound preserves chains. -/
theorem mono (h : FrameChain n R δ x y α) (hle : δ ≤ η) : FrameChain n R η x y α := by
  induction h with
  | refl hx => exact .refl hx
  | frame hx hy => exact .frame hx hy
  | jump hx hy hd => exact .jump hx hy (hd.trans_le hle)
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A finite chain with strict jumps already works with a smaller positive bound. -/
theorem exists_lt (h : FrameChain n R δ x y α) (hδ : 0 < δ) :
    ∃ η ∈ Ioo 0 δ, FrameChain n R η x y α := by
  induction h with
  | refl hx => exact ⟨_, ⟨half_pos hδ, half_lt_self hδ⟩, .refl hx⟩
  | frame hx hy => exact ⟨_, ⟨half_pos hδ, half_lt_self hδ⟩, .frame hx hy⟩
  | jump hx hy hd =>
    obtain ⟨η, hη, hlt⟩ := exists_between hd
    exact ⟨η, ⟨dist_nonneg.trans_lt hη, hlt⟩, .jump hx hy hη⟩
  | trans _ _ ih ih' =>
    obtain ⟨a, ha, h₁⟩ := ih
    obtain ⟨b, hb, h₂⟩ := ih'
    exact ⟨max a b, ⟨ha.1.trans_le (le_max_left _ _), max_lt ha.2 hb.2⟩,
      (h₁.mono (le_max_left _ _)).trans (h₂.mono (le_max_right _ _))⟩

/-- A chain is approximable with its prescribed factor when every infinite seed has
independent small shifts at all larger radii. -/
theorem mem_closure_frameEndpoints_of_forall_gt (h : FrameChain n R δ x y α)
    (hb : ∀ z, (orbit n n R R z).Infinite → ∀ s > R, HasSmallFrameBasis n s z)
    (hδ : 0 < δ) (ht : R + δ < t) : y ∈ closure (frameEndpoints n t x α) := by
  induction h generalizing t with
  | refl hx => exact subset_closure (mem_frameEndpoints_self _ _ _)
  | frame _ hy =>
    obtain ⟨w, hw, hg⟩ := hy
    exact subset_closure ⟨w, hw.mono (by linarith), hg⟩
  | jump hx _ hd =>
    exact ball_subset_closure_frameEndpoints_of_forall_gt_hasSmallFrameBasis (hb _ hx)
      (mem_ball.mpr (by rw [dist_comm]; linarith))
  | trans _ _ ih ih' =>
    obtain ⟨s, hs, hst⟩ := exists_between ht
    exact mem_closure_frameEndpoints_trans (ih ht) (ih' hs) hst

/-- If independent short shifts exist at the original radius, every larger radius
exceeding it by more than the jump bound approximates the chain with the same factor. -/
theorem mem_closure_frameEndpoints (h : FrameChain n R δ x y α)
    (hb : ∀ z, (orbit n n R R z).Infinite → HasSmallFrameBasis n R z)
    (hδ : 0 < δ) (ht : R + δ < t) : y ∈ closure (frameEndpoints n t x α) :=
  h.mem_closure_frameEndpoints_of_forall_gt (fun z hz _ hs ↦ (hb z hz).mono hs.le) hδ ht

/-- Strict jumps allow the radius increase to equal the jump bound. -/
theorem mem_closure_frameEndpoints_le (h : FrameChain n R δ x y α)
    (hb : ∀ z, (orbit n n R R z).Infinite → HasSmallFrameBasis n R z)
    (hδ : 0 < δ) (ht : R + δ ≤ t) : y ∈ closure (frameEndpoints n t x α) := by
  obtain ⟨η, hη, h'⟩ := h.exists_lt hδ
  exact h'.mem_closure_frameEndpoints hb hη.1 (by linarith [hη.2])

end FrameChain

end TDCSG.Family

end

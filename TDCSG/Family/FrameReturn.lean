/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameEndpoints
public import TDCSG.Family.SpinReturn
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.FrameSet
import TDCSG.Family.RepeatWord

/-!
# Near returns of reachable frames

At an infinite seed, a frame returning close to the seed with a nonreal linear part
turns a short nonzero shift into a second independent shift. The radius increase needed
is at most the return error. For a lifted word the linear part is the square of its phase.
-/

@[expose] public section

open Complex Metric Set TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R s : ℝ} {x y z α b u : ℂ}

private theorem reachableFrame_letter (hn : n ≠ 0) {l : Letter} (hx : x ∈ closedBall l.center R) :
    ReachableFrame n R x (l.factor n, l.center - l.factor n * l.center) := by
  have hc : l.center ∈ ({leftCenter, rightCenter} : Set ℂ) := by cases l <;> simp [Letter.center]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have hinv : Letter.factor n .a ^ m = (Letter.factor n .a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, ← hm]
    exact exp_rotationAngle_pow_self hn
  have hpow : ∃ k : ℕ, Letter.factor n .a ^ k = l.factor n := by
    cases l
    · exact ⟨1, pow_one _⟩
    · exact ⟨m, hinv.trans (by simp only [Letter.factor, exp_neg, inv_inv])⟩
    · exact ⟨1, pow_one _⟩
    · exact ⟨m, hinv.trans (by simp only [Letter.factor, exp_neg, inv_inv])⟩
  obtain ⟨k, hk⟩ := hpow
  rw [← hk]
  exact reachableFrame_rotation_pow hc hx k

/-- A valid word, allowing inverse letters, realizes a reachable affine frame. -/
theorem exists_reachableFrame_of_wordValid (hn : n ≠ 0) {w : List Letter}
    (hw : WordValid n R w x x) :
    ∃ α b : ℂ, ReachableFrame n R x (α, b) ∧ ∀ z, globalWord n w z = α * z + b := by
  induction w generalizing x with
  | nil => exact ⟨1, 0, .one, by simp [globalWord]⟩
  | cons l w ih =>
    obtain ⟨α, b, hf, he⟩ := ih hw.2.2
    have hglob (z : ℂ) : l.glob n z = l.factor n * z + (l.center - l.factor n * l.center) := by
      unfold Letter.glob
      ring
    rw [hglob] at hf
    refine ⟨_, _, (reachableFrame_letter hn hw.1).comp hf, fun z ↦ ?_⟩
    rw [globalWord, he, hglob]
    dsimp only
    ring

/-- The endpoint and linear part determine the translation coefficient of a frame. -/
theorem mem_frameEndpoints_iff_reachableFrame (hn : n ≠ 0) :
    y ∈ frameEndpoints n R x α ↔ ReachableFrame n R x (α, y - α * x) := by
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨β, c, hf, hg⟩ := exists_reachableFrame_of_wordValid hn hw
    have heq (z : ℂ) := (hg z).symm.trans (he z)
    have ha : β = α := by linear_combination heq 1 - heq 0
    have hc : c = y - α * x := by linear_combination heq 0
    rwa [← hc, ← ha]
  · intro hf
    obtain ⟨w, hw, he, -⟩ := exists_word_of_reachableFrame hf
    refine ⟨w, hw, fun z ↦ ?_⟩
    rw [he]
    dsimp only
    ring

/-- Differences of endpoints with the same linear part give shifts in seed coordinates. -/
theorem frameShift_of_mem_frameEndpoints (hn : n ≠ 0) (hy : y ∈ frameEndpoints n R x α)
    (hz : z ∈ frameEndpoints n R x α) : FrameShift n R x ((z - y) / α) := by
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hy
  have hα : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have hα₀ := norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
  refine ⟨α, y - α * x, hf, ?_⟩
  rw [mul_div_cancel₀ _ hα₀, show y - α * x + (z - y) = z - α * x by abel]
  exact (mem_frameEndpoints_iff_reachableFrame hn).mp hz

/-- Frames with nonreal linear part have endpoints arbitrarily close to the seed. -/
def HasNonrealFrameReturns (n : ℕ) (R : ℝ) (x : ℂ) : Prop :=
  ∀ ε > 0, ∃ α b : ℂ, ReachableFrame n R x (α, b) ∧ α.im ≠ 0 ∧ dist (α * x + b) x < ε

/-- One fixed nonreal factor with returning endpoints suffices. -/
theorem hasNonrealFrameReturns_of_mem_closure_frameEndpoints (hn : n ≠ 0)
    (hα : α.im ≠ 0) (hx : x ∈ closure (frameEndpoints n R x α)) :
    HasNonrealFrameReturns n R x := by
  intro ε hε
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  refine ⟨α, _, (mem_frameEndpoints_iff_reachableFrame hn).mp hy, hα, ?_⟩
  rwa [add_sub_cancel, dist_comm]

/-- The spin lift detects nonreal return factors through the squares of its phases. -/
theorem hasNonrealFrameReturns_iff_spinLiftPhase_sq (hn : n ≠ 0) (hR : 0 < R) :
    HasNonrealFrameReturns n R x ↔
      ∀ ε > 0, ∃ G ∈ spinLiftGroup n R, (spinLiftPhase G x ^ 2).im ≠ 0 ∧ dist (G.1 x) x < ε := by
  constructor
  · intro h ε hε
    obtain ⟨α, b, hf, hα, hd⟩ := h ε hε
    obtain ⟨G, hG, he, hp⟩ := hf.exists_spinLift hn hR
    exact ⟨G, hG, by rwa [hp], by rwa [he]⟩
  · intro h ε hε
    obtain ⟨G, hG, hp, hd⟩ := h ε hε
    exact ⟨_, _, reachableFrame_spinLift hn hR hG, hp, by rwa [add_sub_cancel]⟩

/-- A frame remains reachable if the radius increase covers the displacement of the seed. -/
theorem _root_.TDCSG.CriticalRadius.ReachableFrame.of_dist_le {f : ℂ × ℂ}
    (hf : ReachableFrame n R x f) (hd : dist y x ≤ s - R) : ReachableFrame n s y f := by
  obtain ⟨w, hw, -, he⟩ := exists_word_of_reachableFrame hf
  have h := wordValid_add (v := y - x) hw
  rw [add_sub_cancel] at h
  exact he s y (h.mono (by rw [← dist_eq_norm]; linarith))

/-- Prepending a frame to two shift witnesses divides the shift by the linear factor
of the prepended frame. The frame need only reach within the available radius margin. -/
theorem _root_.TDCSG.CriticalRadius.FrameShift.prepend (hu : FrameShift n R x u)
    (hn : n ≠ 0) (hf : ReachableFrame n s y (α, b)) (hd : dist (α * y + b) x ≤ s - R) :
    FrameShift n s y (u / α) := by
  obtain ⟨β, c, hg, hk⟩ := hu
  have hα : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have hα₀ := norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
  refine ⟨β * α, β * b + c, hf.comp (hg.of_dist_le hd), ?_⟩
  rw [mul_assoc, mul_div_cancel₀ _ hα₀, add_assoc]
  exact hf.comp (hk.of_dist_le hd)

/-- A limiting endpoint with fixed linear factor transports each shift by the inverse
factor at every larger radius. -/
theorem _root_.TDCSG.CriticalRadius.FrameShift.inv_mul_of_mem_closure_frameEndpoints
    (hu : FrameShift n R x u) (hn : n ≠ 0) (hx : x ∈ closure (frameEndpoints n R y α))
    (hRs : R < s) : FrameShift n s y (α⁻¹ * u) := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hx _ (sub_pos.mpr hRs)
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hz
  rw [mul_comm, ← div_eq_mul_inv]
  exact hu.prepend hn (hf.mono hRs.le) (by rw [add_sub_cancel, dist_comm]; exact hd.le)

/-- Independent short shifts remain available as the disks grow. -/
theorem HasSmallFrameBasis.mono (hx : HasSmallFrameBasis n R x) (hRs : R ≤ s) :
    HasSmallFrameBasis n s x := by
  intro ε hε
  obtain ⟨u, v, hu, hv, hε', hd⟩ := hx ε hε
  exact ⟨u, v, hu.mono hRs, hv.mono hRs, hε', hd⟩

/-- Independent short shifts transfer along a frame whose endpoint is close to their seed. -/
theorem HasSmallFrameBasis.prepend (hx : HasSmallFrameBasis n R x) (hn : n ≠ 0)
    (hf : ReachableFrame n s y (α, b)) (hd : dist (α * y + b) x ≤ s - R) :
    HasSmallFrameBasis n s y := by
  have hα : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have hα₀ := norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
  intro ε hε
  obtain ⟨u, v, hu, hv, hε', hdet⟩ := hx ε hε
  refine ⟨_, _, hu.prepend hn hf hd, hv.prepend hn hf hd, ?_, ?_⟩
  · rwa [norm_div, norm_div, hα, div_one, div_one]
  · have he : determinant (u / α) (v / α) = normSq α⁻¹ * determinant u v := by
      simp only [div_eq_mul_inv, determinant, mul_re, mul_im, normSq_apply]
      ring
    rw [he]
    exact mul_ne_zero (mt normSq_eq_zero.mp (inv_ne_zero hα₀)) hdet

/-- A single nonreal return with error at most the radius margin turns any sufficiently
short nonzero shift into two independent short shifts. -/
theorem hasSmallFrameBasis_of_nonreal_frame (hx : (orbit n n R R x).Infinite)
    (hf : ReachableFrame n s x (α, b)) (hα : α.im ≠ 0) (hd : dist (α * x + b) x ≤ s - R) :
    HasSmallFrameBasis n s x := by
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hx⟩
  have hs : R ≤ s := sub_nonneg.mp (dist_nonneg.trans hd)
  have ha : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have ha₀ := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  intro ε hε
  obtain ⟨u, hu, hu₀, huε⟩ := exists_nonzero_frameShift_norm_lt hn hx (half_pos hε)
  refine ⟨_, _, hu.mono hs, hu.prepend hn hf hd, ?_, ?_⟩
  · rw [norm_div, ha, div_one]
    linarith
  · have he : determinant u (u / α) = 2 * normSq u * (α⁻¹).im := by
      simp only [div_eq_mul_inv, determinant, mul_re, mul_im, normSq_apply]
      ring
    rw [he, inv_im]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (mt normSq_eq_zero.mp hu₀))
      (div_ne_zero (neg_ne_zero.mpr hα) (mt normSq_eq_zero.mp ha₀))

/-- Nonreal near returns at the original radius yield independent short shifts at
every larger radius. -/
theorem HasNonrealFrameReturns.hasSmallFrameBasis (h : HasNonrealFrameReturns n R x)
    (hx : (orbit n n R R x).Infinite) (hRs : R < s) : HasSmallFrameBasis n s x := by
  obtain ⟨α, b, hf, hα, hd⟩ := h _ (sub_pos.mpr hRs)
  exact hasSmallFrameBasis_of_nonreal_frame hx (hf.mono hRs.le) hα hd.le

/-- It suffices to have nonreal near returns at every larger radius. -/
theorem hasSmallFrameBasis_of_forall_gt_hasNonrealFrameReturns
    (hx : (orbit n n R R x).Infinite) (h : ∀ r > R, HasNonrealFrameReturns n r x)
    (hRs : R < s) : HasSmallFrameBasis n s x := by
  obtain ⟨r, hRr, hrs⟩ := exists_between hRs
  exact (h r hRr).hasSmallFrameBasis (hx.mono (orbit_mono n n hRr.le hRr.le x)) hrs

end TDCSG.Family

end

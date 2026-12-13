/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.GermSheets
public import TDCSG.Continuation.GermRadius
public import TDCSG.Continuation.GermDomain
import TDCSG.Supercritical.Obstructions
import TDCSG.CriticalRadius.Five.Cyclotomic

/-!
# The source projection for strict two-disk motions

The total space has one open sheet per global affine map, restricted to its strict
domain. At order five, for any pair of overlapping open disks, this local
homeomorphism fails to be a covering.
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.Supercritical
open scoped goldenRatio

namespace TDCSG.Continuation

noncomputable section

/-- The strict domain of a global map relative to the open disk union. -/
def motionDomain (n : ℕ) (r : ℝ) (g : ℂ → ℂ) : Set (openUnion r) :=
  Subtype.val ⁻¹' strictDomain n r g

/-- Pairs consisting of a motion label and a source in its strict domain.
The disjoint union topology makes the label locally constant. -/
abbrev MotionSpace (n : ℕ) (r : ℝ) := Sheets (motionDomain n r)

/-- Source map of strict motion germs. -/
def motionSource (n : ℕ) (r : ℝ) : MotionSpace n r → openUnion r :=
  Sheets.source (motionDomain n r)

variable {n : ℕ} {r : ℝ}

theorem isOpen_motionDomain (n : ℕ) (hr : 0 < r) (g : ℂ → ℂ) :
    IsOpen (motionDomain n r g) := by
  exact (isOpen_strictDomain n hr g).preimage continuous_subtype_val

theorem motionSource_localHomeomorph (n : ℕ) (hr : 0 < r) :
    IsLocalHomeomorph (motionSource n r) :=
  Sheets.localHomeomorph (isOpen_motionDomain n hr)

theorem motionSource_covering_iff (n : ℕ) (hr : 0 < r) :
    IsCoveringMap (motionSource n r) ↔ ∀ x : openUnion r, ∀ᶠ y in 𝓝 x, ∀ g,
      y ∈ motionDomain n r g ↔ x ∈ motionDomain n r g := by
  have ho : IsOpen (openUnion r) := isOpen_ball.union isOpen_ball
  let : LocallyPathConnectedSpace (openUnion r) := ho.locallyPathConnectedSpace
  exact Sheets.covering_iff (isOpen_motionDomain n hr)

theorem motionDomain_mapsTo (hn : n ≠ 0) (g : ℂ → ℂ) {x : openUnion r}
    (hx : x ∈ motionDomain n r g) : g x ∈ closedUnion r := by
  obtain ⟨a, _⟩ := (strict_active_iff_motion hn).mp hx
  obtain ⟨s, hs, h⟩ := a.legal
  have he : g x ∈ orbit n n r r x := by simpa using (h.mono hs.le).eval_mem_orbit
  exact closure_orbit_subset_closedUnion (openUnion_subset_closedUnion _ x.2)
    (subset_closure he)

private theorem left_image_outside (hr : 1 < r) :
    rotation 5 leftCenter r ∉ closedUnion r := by
  let z := rotation 5 leftCenter (r : ℂ)
  have hd : dist z leftCenter = r + 1 := by
    rw [show z = _ from rfl, dist_rotation, dist_eq_norm, leftCenter, sub_neg_eq_add,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hu : (Letter.factor 5 .a).re ≤ 1 / 2 := by
    change (Complex.exp _).re ≤ _
    rw [Nat.cast_ofNat, Five.exp_rotationAngle_five, ← Five.conj_zeta, Complex.conj_re,
      Five.re_zeta]
    linarith [Real.goldenRatio_lt_two]
  have hz : z.re ≤ -1 + (1 / 2) * (r + 1) := by
    change (leftCenter + Letter.factor 5 .a * ((r : ℂ) - leftCenter)).re ≤ _
    simp only [leftCenter, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, Complex.neg_im,
      Complex.one_im]
    nlinarith
  have he : dist z rightCenter ^ 2 = dist z leftCenter ^ 2 - 4 * z.re := by
    simp only [dist_sq_eq_re_im, leftCenter, rightCenter, Complex.neg_re, Complex.one_re,
      Complex.neg_im, Complex.one_im]
    ring
  rintro (hl | h)
  · exact (not_le_of_gt (show r < dist z leftCenter by rw [hd]; linarith)) (mem_closedBall.mp hl)
  · have hl : dist z rightCenter ≤ r := mem_closedBall.mp h
    rw [hd] at he
    nlinarith [dist_nonneg (x := z) (y := rightCenter)]

/-- The left rotation is available at the left center. Its global image of the
real point `r` lies outside the whole disk union, so this label cannot lift a path
from the center to that point. -/
theorem five_motionSource_not_covering (hr : 1 < r) : ¬IsCoveringMap (motionSource 5 r) := by
  have hr' : 0 < r := by linarith
  have hU : IsPathConnected (openUnion r) := by
    apply ((convex_ball leftCenter r).isPathConnected ⟨_, mem_ball_self hr'⟩).union
      ((convex_ball rightCenter r).isPathConnected ⟨_, mem_ball_self hr'⟩)
    exact ⟨0, by simpa [mem_ball, leftCenter] using hr, by simpa [mem_ball, rightCenter] using hr⟩
  let : PathConnectedSpace (openUnion r) := isPathConnected_iff_pathConnectedSpace.mp hU
  let x : openUnion r := ⟨leftCenter, .inl (mem_ball_self hr')⟩
  have hy : (r : ℂ) ∈ ball rightCenter r := by
    rw [mem_ball, dist_eq_norm, rightCenter, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  let y : openUnion r := ⟨r, .inr hy⟩
  have ha : x ∈ motionDomain 5 r (rotation 5 leftCenter) :=
    ⟨0, hr', [.a], rfl, by simp [WordValid, x, Letter.center]⟩
  intro h
  have hb := Sheets.mem_of_joined h (PathConnectedSpace.joined x y) ha
  exact left_image_outside hr (motionDomain_mapsTo (by decide) _ hb)

end

end TDCSG.Continuation

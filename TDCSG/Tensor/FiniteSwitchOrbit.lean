/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.FiniteSwitchPlate

/-! # The zero orbit before and at the first nonzero switch -/

@[expose] public section

open Metric Set TDCSG.Five
open scoped Real goldenRatio

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

local notation "ζ" => zeta

variable {r : ℝ}

private theorem embed_injective : Function.Injective Cyc.embed := by
  suffices ∀ x : Cyc, x.embed = 0 → x = zero by
    intro x y he
    have hd := this (x - y) (by rw [Cyc.embed_sub, he, sub_self])
    simp only [Cyc.sub_def, zero, Cyc.mk.injEq, sub_eq_zero] at hd
    exact Cyc.ext hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  intro x hx
  have hr := congrArg Complex.re hx
  have hi := congrArg Complex.im hx
  simp only [Cyc.embed, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero, re_zeta, re_zeta_sq, re_zeta_pow_three, Complex.zero_re] at hr
  have hsq : (ζ ^ 2).im = (φ - 1) * (ζ).im := by rw [sq, Complex.mul_im, re_zeta]; ring
  simp only [Cyc.embed, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, zero_add, ← conj_zeta_sq, Complex.conj_im, hsq, Complex.zero_im] at hi
  obtain ⟨ha, hb⟩ := eq_zero_of_add_mul_phi_eq_zero (a := 2*x.c0 - x.c1)
    (b := x.c1 - x.c2 - x.c3) (by push_cast; linarith)
  obtain ⟨hc, hd⟩ := eq_zero_of_add_mul_phi_eq_zero (a := x.c1 - x.c2 + x.c3)
    (b := x.c2 - x.c3) (by
      apply mul_right_cancel₀ zeta_im_pos.ne'
      push_cast
      linarith)
  ext <;> simp only [zero] <;> omega

/-- Include a representative, its opposite, and the seed. -/
def symmetric (s : List Cyc) : List Cyc := zero :: (s ++ s.map (zero - ·))

private def square (x : Cyc) := x.mul x.conj

/-- With `rim = true`, a rim point is considered outside. This check can
only certify confinement at radii *strictly* below the switch. -/
private def outside (rim : Bool) (x : Cyc) : Bool :=
  let y := square x
  y.c1 == 0 && y.c3 == y.c2 &&
    (if rim then nonnegCheck else positive) (y.c0 - 7) (2 - y.c2)

private theorem outside_sound {rim : Bool} {x : Cyc}
    (hr : if rim then r < radius else r ≤ radius) (h : outside rim x = true) : r < ‖x.embed‖ := by
  simp only [outside, square, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h₁, h₂⟩, he⟩ := h
  have hs := Cyc.norm_embed_sq h₁ h₂
  have hR : radius ^ 2 = 7 - 2 * φ := by
    rw [radius_eq]
    norm_num [model, Real.sq_sqrt (show 0 ≤ 7 + -(2 * φ) by linarith [Real.goldenRatio_lt_two])]
    ring
  cases rim
  · have hp := positive_sound he
    push_cast at hp
    exact lt_of_le_of_lt hr (by nlinarith [norm_nonneg x.embed])
  · have hp := nonneg_of_nonnegCheck he
    push_cast at hp
    exact lt_of_lt_of_le hr (by nlinarith [norm_nonneg x.embed])

private def closedAt (rim : Bool) (s : List Cyc) (c x : Cyc) : Bool :=
  outside rim (x - c) || s.contains (c + (x - c).mulZetaInv)

private def trap (rim : Bool) (s : List Cyc) :=
  s.all fun x ↦ closedAt rim s Cyc.left x && closedAt rim s Cyc.right x

noncomputable def points (s : List Cyc) : Set ℂ := Cyc.embed '' (s.toFinset : Set Cyc)

private theorem step {rim : Bool} {s : List Cyc} {c x : Cyc}
    (hr : if rim then r < radius else r ≤ radius) (hx : x ∈ s)
    (hc : closedAt rim s c x = true) :
    diskRotation 5 c.embed r x.embed ∈ points s := by
  rcases Bool.or_eq_true_iff.mp hc with h | h
  · have hd := outside_sound hr h
    rw [Cyc.embed_sub, ← dist_eq_norm] at hd
    rw [diskRotation_of_notMem (mt mem_closedBall.mp hd.not_ge)]
    exact ⟨x, List.mem_toFinset.mpr hx, rfl⟩
  · by_cases hd : x.embed ∈ closedBall c.embed r
    · rw [diskRotation_of_mem hd, rotation, Nat.cast_ofNat, exp_rotationAngle_five]
      exact ⟨_, List.mem_toFinset.mpr (List.contains_iff_mem.mp h), by simp⟩
    · rw [diskRotation_of_notMem hd]
      exact ⟨x, List.mem_toFinset.mpr hx, rfl⟩

private theorem subset {rim : Bool} {s : List Cyc}
    (hr : if rim then r < radius else r ≤ radius) (h : trap rim (symmetric s) = true) :
    orbit 5 5 r r 0 ⊆ points (symmetric s) := by
  have hz : (0 : ℂ) ∈ points (symmetric s) :=
    ⟨zero, List.mem_toFinset.mpr (by simp [symmetric]), embed_zero⟩
  have hs := List.all_eq_true.mp h
  refine orbit_subset hz (mem_preserving_of_mapsTo (by decide : 5 ≠ 0)
    (iterate_genA_self (by decide) r) ?_) (mem_preserving_of_mapsTo (by decide : 5 ≠ 0)
    (iterate_genB_self (by decide) r) ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have hmem := List.mem_toFinset.mp hx
    have hc := step hr hmem (Bool.and_eq_true _ _ |>.mp (hs x hmem)).1
    rw [show Cyc.left.embed = leftCenter by simp [Cyc.left, Cyc.embed, leftCenter]] at hc
    exact hc
  · rintro _ ⟨x, hx, rfl⟩
    have hmem := List.mem_toFinset.mp hx
    have hc := step hr hmem (Bool.and_eq_true _ _ |>.mp (hs x hmem)).2
    rw [show Cyc.right.embed = rightCenter by simp [Cyc.right, Cyc.embed, rightCenter]] at hc
    exact hc

private theorem encard_points {s : List Cyc} (h : s.Nodup) :
    (points s).encard = s.length := by
  classical
  rw [points, ← Finset.coe_image, encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ embed_injective, List.toFinset_card_of_nodup h]

/-- Right-hand pentagon, excluding the shared vertex. -/
def fourVertices : List Cyc := [[.b], [.b, .b], [.bInv, .bInv], [.bInv]].map
  (fun w ↦ model.run w zero)

/-- Below the switch, all reachable sites lie in two pentagons through zero. -/
theorem below (h : r < radius) : (orbit 5 5 r r 0).encard ≤ 9 := by
  refine (encard_mono (subset (rim := true) (s := fourVertices) (r := r) h (by decide))).trans ?_
  rw [encard_points (by decide)]
  exact le_of_eq (by decide)

/-- One word per opposite pair. The first twenty-six have strictly ordered
slopes. The last word gives a point on the imaginary axis. -/
def routes : List (List Letter) :=
  [[.b, .a],
   [.bInv, .aInv, .bInv, .bInv],
   [.b, .a, .b, .a, .bInv],
   [.a, .bInv],
   [.aInv, .bInv, .bInv],
   [.aInv, .bInv, .aInv, .bInv],
   [.a, .b, .a, .b, .a, .bInv],
   [.a, .b, .a, .bInv],
   [.b, .a, .bInv],
   [.aInv, .bInv, .aInv, .bInv, .bInv],
   [.b, .a, .b, .a, .bInv, .bInv],
   [.a, .b, .a, .bInv, .bInv],
   [.a, .bInv, .bInv],
   [.aInv, .b, .b],
   [.aInv, .bInv, .aInv, .b, .b],
   [.bInv, .aInv, .bInv, .aInv, .b, .b],
   [.aInv, .bInv, .aInv],
   [.bInv, .aInv, .b],
   [.aInv, .bInv, .aInv, .b],
   [.b, .a, .b, .a, .b, .b],
   [.a, .b, .a, .b],
   [.a, .b, .b],
   [.aInv, .b],
   [.bInv, .aInv, .bInv, .aInv, .b],
   [.b, .a, .b, .b],
   [.bInv, .aInv],
   [.bInv],
   [.bInv, .aInv, .b, .b],
   [.bInv, .bInv],
   [.a, .b, .a],
   [.b, .a, .bInv, .bInv],
   [.a, .b, .a, .b, .b],
   [.b, .b],
   [.b],
   [.a, .b, .a, .b, .a]]

def representatives : List Cyc := routes.map (fun w ↦ model.run w zero)

theorem routes_valid : routes.all (fun w ↦ model.valid w zero zero) = true := by
  decide +kernel

theorem mem_of_representative {x : Cyc} (hx : x ∈ representatives) :
    x.embed ∈ orbit 5 5 radius radius 0 := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact mem_of_valid (List.all_eq_true.mp routes_valid w hw)

private theorem trapped : trap false (symmetric representatives) = true := by
  decide +kernel

private theorem distinct : (symmetric representatives).Nodup := by
  decide +kernel

/-- Exact orbit as a list of cyclotomic points with their opposites. -/
theorem orbit_eq : orbit 5 5 radius radius 0 = points (symmetric representatives) := by
  refine Subset.antisymm (subset (r := radius) (rim := false) le_rfl trapped) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hm := List.mem_toFinset.mp hx
  simp only [symmetric, List.mem_cons, List.mem_append, List.mem_map] at hm
  rcases hm with rfl | h | ⟨y, hy, rfl⟩
  · rw [embed_zero]
    exact mem_orbit_self _ _ _ _ _
  · exact mem_of_representative h
  · rw [Cyc.embed_sub, embed_zero, zero_sub]
    exact neg_mem (mem_of_representative hy)

/-- At the threshold the zero orbit has exactly thirty-five opposite pairs and zero. -/
theorem at_switch : (orbit 5 5 radius radius 0).encard = 71 := by
  rw [orbit_eq, encard_points distinct]
  decide

end TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

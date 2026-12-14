/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairShift
import TDCSG.Walls.PairRim
import TDCSG.Walls.GoldenIsotropyBasic
import all TDCSG.Walls.PhaseSeparationTen

/-!
# Infinite suborbits for the order-ten disks

A common word can vary the first output densely in an open set while
keeping the second output constant. Composing with the inverse of a
fixed such word gives infinitely many images of the first point under
the stabilizer of the second.
-/

public section

open Set Metric Equiv

namespace TDCSG.Supercritical.PairFrame

open GoldenBridge

variable {r : ℝ} {p q x z : ℂ}

local notation "G" => AddSubgroup.closure (range fun j : ℕ ↦ 2 * η ^ j)
local notation "ζ" => η ^ 9

private theorem endpoints (h : ‖(x + z) / 2 - 1‖ + ‖(x - z) / 2‖ < r - 2) :
    ‖x - 1‖ ≤ r ∧ ‖z - 1‖ ≤ r := by
  constructor
  · rw [show x - 1 = (x + z) / 2 - 1 + (x - z) / 2 by ring]
    exact (norm_add_le _ _).trans (by linarith)
  · rw [show z - 1 = (x + z) / 2 - 1 - (x - z) / 2 by ring]
    exact (norm_sub_le _ _).trans (by linarith)

/-- A small correction in the translation subgroup acts on both endpoints. -/
private theorem correct {a : ℂ}
    (h : ‖(x + z) / 2 - 1‖ + ‖(x - z) / 2‖ < r - 2) (ha : a ∈ G) (hb : ‖a‖ ≤ 1) :
    ∃ g : GG 10 10 r r, g.val x = x + a ∧ g.val z = z + a := by
  let m := (x + z) / 2
  let v := (x - z) / 2
  change ‖m - 1‖ + ‖v‖ < r - 2 at h
  have hr : 2 ≤ r - ‖v‖ := by linarith [norm_nonneg (m - 1)]
  have hm : m ∈ closedUnion (r - ‖v‖) := by
    right
    rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter]
    linarith
  have hm' : m + a ∈ closedUnion (r - ‖v‖) := by
    right
    rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter, add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith)
  have ht : m + a - 1 - 1 * (m - 1) ∈ G := by
    rwa [show m + a - 1 - 1 * (m - 1) = a by ring]
  obtain ⟨g, hx, hz⟩ := move_ten hr hm hm' ⟨0, (pow_zero _).symm⟩ ht
  refine ⟨g, ?_, ?_⟩
  · rw [← show m + v = x by unfold m v; ring, hx]
    ring
  · rw [← show m - v = z by unfold m v; ring, hz]
    ring

private theorem slope_ne : 1 - ζ ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hη := GoldenOrbit.inverse_power 1
  rw [Nat.mul_one, ← he, one_mul, pow_one] at hη
  have h := η_pow_five
  rw [hη, one_pow] at h
  norm_num at h

/-- If a dense set of parameters in an open neighbourhood produces an affine
first coordinate with nonzero slope and a fixed second coordinate, then the
closure of that fibre contains an open set. -/
private theorem interior_fibre {T S : Set ℂ} (hT : IsOpen T) (h₀ : (0 : ℂ) ∈ T)
    (hS : Dense S) {a b : ℂ}
    (h : ∀ t ∈ T ∩ S, ∃ g : GG 10 10 r r, g.val q = b ∧ g.val p = a + (1 - ζ) * t) :
    (interior (closure {y : ℂ | ∃ g : GG 10 10 r r, g.val q = b ∧ g.val p = y})).Nonempty := by
  let f : ℂ → ℂ := fun t ↦ a + (1 - ζ) * t
  have hop : IsOpenMap f :=
    (isOpenMap_add_left a).comp (Homeomorph.mulLeft₀ _ slope_ne).isOpenMap
  refine ⟨f 0, interior_maximal ?_ (hop T hT) ⟨0, h₀, rfl⟩⟩
  refine (image_mono (hS.open_subset_closure_inter hT)).trans
    ((image_closure_subset_closure_image (show Continuous f by unfold f; fun_prop)).trans
      (closure_mono ?_))
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- At some fixed second target, the available first outputs are dense in a
nonempty open set. The input points can be anywhere in the closed union. -/
theorem interior_fibre_ten (hr : 40 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    ∃ b : ℂ, (interior (closure
      {a : ℂ | ∃ g : GG 10 10 r r, g.val q = b ∧ g.val p = a})).Nonempty := by
  obtain ⟨g, m, v, hgp, hgq, hm, hv, hd⟩ := init_ten hr hp hq hne
  have hr' : 2 ≤ r - ‖v‖ := by linarith
  obtain ⟨u, w, k, hu, hmodel⟩ := exists_pair_rim hr (norm_pos_iff.mp hv) hd
  let x := w + u * v
  let y := w - u * v
  let z := -1 + ζ * (y + 1)
  let X := x - 4 * k
  let Z := z - 4 * k
  let T : Set ℂ :=
    {t | ‖t‖ < 1 / 2} ∩
    ({t | ‖w + t - 1‖ < r - ‖v‖} ∩
    ({t | r < ‖x + t + 1‖} ∩
    ({t | ‖y + t + 1‖ < r} ∩
    ({t | ‖x + t - 1‖ < r} ∩
    ({t | ‖z + ζ * t - 1‖ < r} ∩
    {t | ‖(X + t + (Z + ζ * t)) / 2 - 1‖ + ‖(X + t - (Z + ζ * t)) / 2‖ < r - 2})))))
  have hT : IsOpen T := by
    unfold T
    repeat' first | apply IsOpen.inter | apply isOpen_lt | fun_prop
  have h₀ : (0 : ℂ) ∈ T := by
    refine ⟨by simp, ?_⟩
    simpa only [mem_inter_iff, mem_ofPred_eq, mul_zero, add_zero] using hmodel
  let a := 1 + u * (m - 1) - w
  let S : Set ℂ := {t | t - a ∈ G}
  have hS : Dense S := dense_coset a
  obtain ⟨t₀, ⟨ht₀, hs₀⟩, -⟩ := Metric.mem_closure_iff.mp
    (hS.open_subset_closure_inter hT h₀) 1 one_pos
  refine ⟨Z + ζ * t₀, interior_fibre (a := X + ζ * t₀) hT h₀ hS ?_⟩
  rintro t ⟨⟨ht, hw, hx, hy, hx', hz', hpair⟩, hs⟩
  have hwm : w + t ∈ closedUnion (r - ‖v‖) := by
    right
    rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter]
    exact le_of_lt hw
  have hcoset : w + t - 1 - u * (m - 1) ∈ G := by
    rwa [show w + t - 1 - u * (m - 1) = t - a by unfold a; ring]
  obtain ⟨f, hfp, hfq⟩ := move_ten hr' hm hwm hu hcoset
  rw [add_right_comm w t] at hfp
  rw [add_sub_right_comm w t] at hfq
  change f.val (m + v) = x + t at hfp
  change f.val (m - v) = y + t at hfq
  have he : z + ζ * t = -1 + ζ * (y + t + 1) := by unfold z; ring
  obtain ⟨hX, hZ⟩ := endpoints hpair
  have hXt : X + t = x + t - 4 * k := sub_add_eq_add_sub _ _ _
  have hZt : Z + ζ * t = z + ζ * t - 4 * k := sub_add_eq_add_sub _ _ _
  rw [hXt] at hX
  rw [hZt] at hZ
  obtain ⟨l, hlp, hlq⟩ := split_shift_ten hx (le_of_lt hy) he (le_of_lt hx') (le_of_lt hz') hX hZ
  rw [← hXt] at hlp
  rw [← hZt] at hlq
  have hc : ζ * (t₀ - t) ∈ G := by
    apply GoldenIsotropy.rotate_mem
    rw [← sub_sub_sub_cancel_right t₀ t a]
    exact sub_mem (show t₀ - a ∈ G from hs₀) (show t - a ∈ G from hs)
  have hc' : ‖ζ * (t₀ - t)‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_η, one_pow, one_mul]
    exact (norm_sub_le _ _).trans (by
      linarith [show ‖t₀‖ < 1 / 2 from ht₀.1, show ‖t‖ < 1 / 2 from ht])
  obtain ⟨e, hep, heq⟩ := correct hpair hc hc'
  refine ⟨e * l * f * g, ?_, ?_⟩
  · change e.val (l.val (f.val (g.val q))) = _
    rw [hgq, hfq, hlq, heq]
    ring
  · change e.val (l.val (f.val (g.val p))) = _
    rw [hgp, hfp, hlp, hep]
    ring

/-- At order ten and radius at least 40, fixing any chosen site leaves
infinitely many images of every other site in the closed union. -/
theorem infinite_suborbit_ten (hr : 40 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    {x : ℂ | ∃ g : GG 10 10 r r, g.val q = q ∧ g.val p = x}.Infinite := by
  obtain ⟨b, y, hy⟩ := interior_fibre_ten hr hp hq hne
  let F := {x : ℂ | ∃ g : GG 10 10 r r, g.val q = b ∧ g.val p = x}
  have hF : F.Infinite := by
    intro hfin
    have hne' : (closure F).Infinite := infinite_of_mem_nhds y (mem_interior_iff_mem_nhds.mp hy)
    exact hne' (hfin.isClosed.closure_eq.symm ▸ hfin)
  obtain ⟨_, g, hg, -⟩ := hF.nonempty
  refine (hF.image (g.val.symm.injective.injOn)).mono ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨g⁻¹ * f, ?_, rfl⟩
  change g.val.symm (f.val q) = q
  rw [hf, ← hg, Equiv.symm_apply_apply]

end TDCSG.Supercritical.PairFrame

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenFrame
import TDCSG.Supercritical.DescentAngle
import TDCSG.Supercritical.Domains
import TDCSG.DiskUnion
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Moving a pair by one word

A reachable frame at radius `r - ρ` acts on a whole ball of radius `ρ` by
one word at radius `r`. For a pair we can take half the separation as
the loss in radius. If the second orbit is dense, a preliminary common word
puts the pair into this regime at sufficiently large radius.
-/

public section

open Set Metric Equiv TDCSG.CriticalRadius

namespace TDCSG.Supercritical.PairFrame

open GoldenBridge

variable {r : ℝ} {p q m m' u v : ℂ}

/-- One group element realizes the prescribed affine map on an entire closed
ball when its radius has been deducted from the radius of the turns. -/
theorem move_ball {n : ℕ} {ρ : ℝ} {f : ℂ × ℂ} (hn : n ≠ 0)
    (hf : ReachableFrame n (r - ρ) m f) :
    ∃ g : GG n n r r, ∀ z ∈ closedBall m ρ, g.val z = f.1 * z + f.2 := by
  induction hf with
  | one => exact ⟨1, by simp⟩
  | @step a b c hf hc hm ih =>
    obtain ⟨g, hg⟩ := ih
    have ha : ‖a‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
    let s : GG n n r r := ⟨_, diskPerm_mem_GG_of_mem_centers hc⟩
    refine ⟨s * g, fun z hz ↦ ?_⟩
    have hd : dist (a * z + b) (a * m + b) = dist z m := by
      rw [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, ha, one_mul, dist_eq_norm]
    have ht : a * z + b ∈ closedBall c r := by
      apply mem_closedBall.mpr
      linarith [dist_triangle (a * z + b) (a * m + b) c, mem_closedBall.mp hm,
        mem_closedBall.mp hz]
    change diskPerm n c r (g.val z) = _
    rw [hg z hz, diskPerm_apply, diskRotation_of_mem ht]
    simp only [rotation, Letter.factor]
    ring

private theorem core_eq (hr : 2 ≤ r) : activeCore 10 10 r = closedUnion r :=
  activeCore_eq_closedUnion (by decide) (by decide) hr

private theorem overlap_le (hr : 2 ≤ r) : overlapSuperRadius 10 10 ≤ r := by
  rw [overlapSuperRadius_ten]
  exact TenCover.radius_bounds.2.le.trans ((by norm_num : (1.7 : ℝ) ≤ 2).trans hr)

/-- A common word moves the midpoint and rotates the half-difference. -/
theorem move_ten (hr : 2 ≤ r - ‖v‖) (hm : m ∈ closedUnion (r - ‖v‖))
    (hm' : m' ∈ closedUnion (r - ‖v‖)) (hu : ∃ i : ℕ, u = η ^ i)
    (hb : m' - 1 - u * (m - 1) ∈ AddSubgroup.closure (range fun j : ℕ ↦ 2 * η ^ j)) :
    ∃ g : GG 10 10 r r, g.val (m + v) = m' + u * v ∧ g.val (m - v) = m' - u * v := by
  rw [← core_eq hr] at hm hm'
  have hf : ReachableFrame 10 (r - ‖v‖) m (u, m' - u * m) := by
    apply (reachableFrame_ten_iff (overlap_le hr) hm).mpr
    rw [add_sub_cancel]
    exact ⟨hm', hu, by rwa [show m' - u * m + u - 1 = m' - 1 - u * (m - 1) by ring]⟩
  obtain ⟨g, hg⟩ := move_ball (by decide) hf
  refine ⟨g, ?_, ?_⟩
  · rw [hg _ (by simp [dist_eq_norm])]
    dsimp
    ring
  · rw [hg _ (by simp [dist_eq_norm, sub_eq_add_neg])]
    dsimp
    ring

variable {x y c d : ℂ}

/-- The parallelogram law bounds the radius of a disk containing the pair
with its centre at their midpoint, measured from a prescribed centre. -/
theorem midpoint_bound (hr : 0 ≤ r) (h : ‖x - c‖ ^ 2 + ‖y - c‖ ^ 2 ≤ r ^ 2) :
    ‖(x + y) / 2 - c‖ + ‖(x - y) / 2‖ ≤ r := by
  rw [show (x + y) / 2 - c = ((x - c) + (y - c)) / 2 by ring,
    show x - y = (x - c) - (y - c) by ring, norm_div, norm_div, Complex.norm_ofNat]
  refine (sq_le_sq₀ (by positivity) hr).mp ?_
  nlinarith only [h, parallelogram_law_with_norm ℝ (x - c) (y - c),
    sq_nonneg (‖x - c + (y - c)‖ - ‖x - c - (y - c)‖)]

variable {n : ℕ}

private theorem near_zero (hr : 2 ≤ r) (hq : DenseOrbit n n r q) :
    ∃ g : GG n n r r, ‖g.val q‖ < 1 := by
  have h : 0 ∈ closure (orbit n n r r q) := by
    apply hq
    left
    simp [leftDisk, leftCenter, show 1 ≤ r by linarith]
  obtain ⟨_, ⟨g, hg, rfl⟩, he⟩ := Metric.mem_closure_iff.mp h 1 one_pos
  exact ⟨⟨g, hg⟩, by simpa using he⟩

private theorem centres (hx : x ∈ closedUnion r) :
    ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ d ∈ ({leftCenter, rightCenter} : Set ℂ),
      x ∈ closedBall c r ∧ ‖c‖ = 1 ∧ ‖d - c‖ = 2 := by
  rcases hx with hl | hr
  · refine ⟨leftCenter, by simp, rightCenter, by simp, hl, by simp [leftCenter], ?_⟩
    norm_num [leftCenter, rightCenter, ← two_mul]
  · refine ⟨rightCenter, by simp, leftCenter, by simp, hr, by simp [rightCenter], ?_⟩
    rw [norm_sub_rev]
    norm_num [leftCenter, rightCenter, ← two_mul]

/-- A common rotation shrinks the first site's distance to the opposite centre
enough to pay for the second site's bounded distance there. -/
private theorem aim (hn : 3 ≤ n) (hr : 10 ≤ r)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hd : ‖d - c‖ = 2) (hx : x ∈ closedBall c r) (hy : ‖y - c‖ ≤ 2) :
    ∃ g : GG n n r r, ‖g.val x - d‖ ^ 2 + ‖g.val y - d‖ ^ 2 ≤ r ^ 2 ∧
      ‖g.val x - g.val y‖ ≤ r + 2 := by
  have hs : ‖x - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hy' : y ∈ closedBall c r := mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
  obtain ⟨k, hk⟩ := exists_nearest_power hn (d - c) (x - c)
  let u := Complex.exp (-(2 * Real.pi * Complex.I / n)) ^ k
  have hu : ‖u‖ = 1 := by simp only [u, norm_pow, norm_exp_rotationAngle, one_pow]
  let g : GG n n r r := (⟨_, diskPerm_mem_GG_of_mem_centers hc⟩ : GG n n r r) ^ k
  have he (z : ℂ) (hz : z ∈ closedBall c r) : g.val z = c + u * (z - c) := by
    change (diskPerm n c r ^ k) z = _
    rw [Perm.coe_pow, show ⇑(diskPerm n c r) = diskRotation n c r from rfl,
      iterate_diskRotation_of_mem hz, iterate_rotation]
  have hxd : ‖g.val x - d‖ ^ 2 ≤ 4 - 2 * ‖x - c‖ + ‖x - c‖ ^ 2 := by
    rw [he x hx, norm_sub_rev, ← sub_sub]
    rw [hd] at hk
    norm_num at hk
    exact hk
  have hyd : ‖g.val y - d‖ ≤ 4 := by
    rw [he y hy', add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev, hd, norm_mul, hu]
    linarith
  refine ⟨g, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ r + ‖x - c‖ - 2 by linarith [norm_nonneg (x - c)]), norm_nonneg (g.val y - d)]
  · rw [he x hx, he y hy', add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hu, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add hs hy)

/-- After a common word, the midpoint fits the smaller disk union and the
separation is at most the original radius plus two. -/
theorem init_of_dense (hn : 3 ≤ n) (hr : 10 ≤ r) (hp : p ∈ closedUnion r)
    (hq : DenseOrbit n n r q) (hne : p ≠ q) :
    ∃ (g : GG n n r r) (m v : ℂ), g.val p = m + v ∧ g.val q = m - v ∧
      m ∈ closedUnion (r - ‖v‖) ∧ 0 < ‖v‖ ∧ 2 * ‖v‖ ≤ r + 2 := by
  obtain ⟨a, ha⟩ := near_zero (by linarith) hq
  obtain ⟨c, hc, d, hd, hx, hcn, hdc⟩ := centres (apply_mem_diskUnion a.property hp)
  have hy : ‖a.val q - c‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  obtain ⟨b, hb, hsep⟩ := aim hn hr hc hdc hx hy
  let g := b * a
  let x := g.val p
  let y := g.val q
  have hxy : x ≠ y := g.val.injective.ne hne
  have hm : (x + y) / 2 ∈ closedBall d (r - ‖(x - y) / 2‖) := by
    rw [mem_closedBall, dist_eq_norm, le_sub_iff_add_le]
    exact midpoint_bound (by linarith) hb
  refine ⟨g, (x + y) / 2, (x - y) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · change x = _
    ring
  · change y = _
    ring
  · rcases hd with rfl | rfl
    · exact .inl hm
    · exact .inr hm
  · exact norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hxy) two_ne_zero)
  · change ‖x - y‖ ≤ r + 2 at hsep
    rw [norm_div, Complex.norm_ofNat]
    linarith

/-- At order ten the required density holds for every site of the union. -/
theorem init_ten_of_ten_le (hr : 10 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    ∃ (g : GG 10 10 r r) (m v : ℂ), g.val p = m + v ∧ g.val q = m - v ∧
      m ∈ closedUnion (r - ‖v‖) ∧ 0 < ‖v‖ ∧ 2 * ‖v‖ ≤ r + 2 := by
  have hr' : 2 ≤ r := by linarith
  rw [← core_eq hr'] at hq
  apply init_of_dense (by decide) hr hp _ hne
  rw [DenseOrbit, closure_orbit_eq_activeCore_ten (overlap_le hr') hq, core_eq hr']

/-- Initialization in the large-radius regime. -/
theorem init_ten (hr : 40 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    ∃ (g : GG 10 10 r r) (m v : ℂ), g.val p = m + v ∧ g.val q = m - v ∧
      m ∈ closedUnion (r - ‖v‖) ∧ 0 < ‖v‖ ∧ 2 * ‖v‖ ≤ r + 2 :=
  init_ten_of_ten_le (by linarith) hp hq hne

end TDCSG.Supercritical.PairFrame

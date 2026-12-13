/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TDCSG.CriticalRadius.LineDegree
public import TDCSG.CriticalRadius.Nonempty
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Left-to-right edges of infinite orbits

An orbit is infinite exactly when infinitely many left-generator edges cross the vertical line
through the left center from left to right. For each order, one can restrict to edges whose lengths
are bounded below by a positive constant uniform in the radius and the seed.
-/

@[expose] public section

open Complex Equiv Function Metric Set
open scoped BigOperators Real

namespace TDCSG.CriticalRadius

/-- The sources of left-generator edges in the orbit that cross the vertical line through the
left center, with sources on the line allowed. -/
def leftToRight (n : ℕ) (r : ℝ) (p : ℂ) : Set ℂ :=
  {z ∈ orbit n n r r p | z.re ≤ -1 ∧ -1 < (permA n r z).re}

private def cycleClosure {α : Type*} (f : α → α) (S : Set α) : Set α :=
  {y | ∃ x ∈ S, ∃ k : ℕ, f^[k] x = y}

private theorem subset_cycleClosure {α : Type*} (f : α → α) (S : Set α) :
    S ⊆ cycleClosure f S :=
  fun _ hx ↦ ⟨_, hx, 0, rfl⟩

private theorem cycleClosure_subset {α : Type*} {f : α → α} {S T : Set α}
    (hST : S ⊆ T) (hT : MapsTo f T T) : cycleClosure f S ⊆ T := by
  rintro _ ⟨x, hx, k, rfl⟩
  exact (hT.iterate k) (hST hx)

private theorem mapsTo_cycleClosure {α : Type*} (f : α → α) (S : Set α) :
    MapsTo f (cycleClosure f S) (cycleClosure f S) := by
  rintro _ ⟨x, hx, k, rfl⟩
  exact ⟨x, hx, k + 1, iterate_succ_apply' f k x⟩

private theorem cycleClosure_finite {α : Type*} {f : α → α} {n : ℕ} (hn : 0 < n)
    (hf : f^[n] = id) {S : Set α} (hS : S.Finite) : (cycleClosure f S).Finite := by
  refine (finite_iUnion fun k : Fin n ↦ hS.image (f^[k.val])).subset ?_
  rintro _ ⟨x, hx, k, rfl⟩
  have hperiod : IsPeriodicPt f n x := by
    change f^[n] x = x
    rw [hf, id_eq]
  exact mem_iUnion.2 ⟨⟨k % n, Nat.mod_lt _ hn⟩, x, hx, hperiod.iterate_mod_apply k⟩

private theorem mem_cycleClosure_reverse {α : Type*} {f : α → α} {n : ℕ}
    (hn : 0 < n) (hf : f^[n] = id) {x y : α} (hy : y ∈ cycleClosure f {x}) :
    x ∈ cycleClosure f {y} := by
  obtain ⟨z, hz, k, rfl⟩ := hy
  rw [mem_singleton_iff] at hz
  subst z
  have hperiod : IsPeriodicPt f n x := by
    change f^[n] x = x
    rw [hf, id_eq]
  refine ⟨_, mem_singleton _, n - k % n, ?_⟩
  rw [← hperiod.iterate_mod_apply k, ← iterate_add_apply,
    Nat.sub_add_cancel (Nat.mod_lt k hn).le, hf, id_eq]

private theorem exists_lt_iterate_eq_of_mem_cycleClosure_singleton {α : Type*} {f : α → α}
    {n : ℕ} (hn : 0 < n) (hf : f^[n] = id) {x y : α} (hy : y ∈ cycleClosure f {x}) :
    ∃ k < n, f^[k] x = y := by
  obtain ⟨z, hz, k, rfl⟩ := hy
  rw [mem_singleton_iff] at hz
  subst z
  have hperiod : IsPeriodicPt f n x := by
    change f^[n] x = x
    rw [hf, id_eq]
  exact ⟨k % n, Nat.mod_lt _ hn, hperiod.iterate_mod_apply k⟩

private theorem factor_a_ne_one {n : ℕ} (hn : 2 < n) : Letter.factor n .a ≠ 1 := by
  intro h
  exact im_factor_a_ne_zero hn (by rw [h, one_im])

private theorem exists_pos_of_sum_zero {n : ℕ} {v : ℕ → ℝ}
    (hsum : ∑ i ∈ Finset.range n, v i = 0)
    (hne : ∃ i ∈ Finset.range n, v i ≠ 0) : ∃ i ∈ Finset.range n, 0 < v i := by
  by_contra! h
  have hsum' : ∑ i ∈ Finset.range n, -v i = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
  obtain ⟨i, hi, hvi⟩ := hne
  exact hvi (neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ neg_nonneg.mpr
    (h j hj)).1 hsum' i hi))

private theorem exists_iterate_leftToRight {n : ℕ} (hn : 2 < n) {r : ℝ} {p x : ℂ}
    (hx : x ∈ orbit n n r r p) (hdisk : x ∈ leftDisk r) (hc : x ≠ leftCenter) :
    ∃ z ∈ leftToRight n r p, x ∈ cycleClosure (permA n r) {z} := by
  let q := Letter.factor n .a
  let v (k : ℕ) := (q ^ k * (x - leftCenter)).re
  have hperiod : (⇑(permA n r))^[n] = id := iterate_genA_self (by omega) r
  have hiterate (k : ℕ) : (⇑(permA n r))^[k] x = leftCenter + q ^ k * (x - leftCenter) := by
    change (diskRotation n leftCenter r)^[k] x = _
    rw [iterate_diskRotation_of_mem hdisk, iterate_rotation]
    rfl
  have hre (k : ℕ) : ((⇑(permA n r))^[k] x).re = -1 + v k := by
    rw [hiterate, add_re]
    simp [leftCenter, v]
  have hsum : ∑ k ∈ Finset.range n, v k = 0 := by
    have hqsum : ∑ k ∈ Finset.range n, q ^ k = 0 := by
      rw [geom_sum_eq (factor_a_ne_one hn), show q ^ n = 1 from exp_rotationAngle_pow_self
        (by omega), sub_self, zero_div]
    change (∑ k ∈ Finset.range n, reLm (q ^ k * (x - leftCenter))) = 0
    rw [← map_sum, ← Finset.sum_mul, hqsum, zero_mul, map_zero]
  have hnonzero : ∃ i ∈ Finset.range n, v i ≠ 0 := by
    by_contra! h
    have h₀ : (x - leftCenter).re = 0 := by simpa [v] using h 0 (Finset.mem_range.2 (by omega))
    have h₁ : q.re * (x - leftCenter).re - q.im * (x - leftCenter).im = 0 := by
      simpa [v, mul_re] using h 1 (Finset.mem_range.2 (by omega))
    rw [h₀, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h₁
    have him := h₁.resolve_left (im_factor_a_ne_zero hn)
    exact hc (sub_eq_zero.1 (Complex.ext (by simpa using h₀) (by simpa using him)))
  obtain ⟨j, -, hj⟩ := exists_pos_of_sum_zero hsum hnonzero
  have hneg : ∑ k ∈ Finset.range n, -v k = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
  obtain ⟨i, -, hi⟩ := exists_pos_of_sum_zero hneg
    (by simpa only [neg_ne_zero] using hnonzero)
  let f : ℂ → ℂ := permA n r
  have hp : MapsTo f (orbit n n r r p) (orbit n n r r p) :=
    fun _ hz ↦ apply_mem_orbit (permA_mem_GG n n r r) hz
  have hix : f^[i] x ∈ cycleClosure f {x} := ⟨x, mem_singleton _, i, rfl⟩
  have hjx : f^[j] x ∈ cycleClosure f {x} := ⟨x, mem_singleton _, j, rfl⟩
  have hxrev := mem_cycleClosure_reverse (by omega : 0 < n) hperiod hix
  have hreachable : f^[j] x ∈ cycleClosure f {f^[i] x} :=
    cycleClosure_subset (singleton_subset_iff.2 hxrev) (mapsTo_cycleClosure _ _) hjx
  obtain ⟨y, hy, k, hk⟩ := hreachable
  rw [mem_singleton_iff] at hy
  subst y
  have hex : ∃ k : ℕ, -1 < (f^[k] (f^[i] x)).re :=
    ⟨k, by rw [hk, hre]; linarith⟩
  let m := Nat.find hex
  have hm : 0 < m := by
    have hpos := Nat.find_spec hex
    change -1 < (f^[m] (f^[i] x)).re at hpos
    by_contra! hm₀
    rw [show m = 0 by omega, iterate_zero_apply, hre] at hpos
    linarith
  let z := f^[m - 1] (f^[i] x)
  have hz : z ∈ leftToRight n r p := by
    refine ⟨(hp.iterate (m - 1)) ((hp.iterate i) hx), ?_, ?_⟩
    · exact le_of_not_gt (Nat.find_min hex (by omega : m - 1 < Nat.find hex))
    · have hm' := Nat.find_spec hex
      change -1 < (f^[m] (f^[i] x)).re at hm'
      rw [show m = (m - 1).succ by omega, iterate_succ_apply'] at hm'
      exact hm'
  have hzx : z ∈ cycleClosure f {x} :=
    (mapsTo_cycleClosure f {x}).iterate (m - 1) hix
  exact ⟨z, hz, mem_cycleClosure_reverse (by omega : 0 < n) hperiod hzx⟩

private theorem dist_iterate_diskPerm {n k : ℕ} {c x : ℂ} {r : ℝ}
    (hx : x ∈ closedBall c r) :
    dist ((⇑(diskPerm n c r))^[k] x) x =
      dist x c * ‖Letter.factor n .a ^ k - 1‖ := by
  change dist ((diskRotation n c r)^[k] x) x = _
  rw [iterate_diskRotation_of_mem hx, iterate_rotation, dist_eq_norm, dist_eq_norm]
  change ‖c + Letter.factor n .a ^ k * (x - c) - x‖ = _
  rw [show c + Letter.factor n .a ^ k * (x - c) - x =
    (x - c) * (Letter.factor n .a ^ k - 1) by ring, norm_mul]

private theorem exists_pos_ball_separates_right_cycles {n : ℕ} (hn : 2 < n) :
    ∃ ε > (0 : ℝ), ∀ (r : ℝ) {x y : ℂ}, x ∈ ball leftCenter ε →
      y ∈ ball leftCenter ε → y ∈ cycleClosure (permB n r) {x} → y = x := by
  classical
  let q := Letter.factor n .a
  let s := (Finset.range n).filter fun k ↦ q ^ k ≠ 1
  have hs : s.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    by simpa using factor_a_ne_one hn⟩⟩
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun k ↦ ‖q ^ k - 1‖) hs
  let ε : ℝ := min 1 (‖q ^ j - 1‖ / 2)
  have hε : 0 < ε := lt_min (by norm_num)
    (half_pos (norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_filter.1 hj).2)))
  refine ⟨ε, hε, fun r x y hx hy hxy ↦ ?_⟩
  by_contra hne
  obtain ⟨z, hz, k, rfl⟩ := hxy
  rw [mem_singleton_iff] at hz
  subst z
  have hperiod : IsPeriodicPt (⇑(permB n r)) n x := by
    change (genB n r)^[n] x = x
    rw [iterate_genB_self (by omega) r, id_eq]
  rw [← hperiod.iterate_mod_apply k] at hy hne
  have hright : x ∈ rightDisk r := by
    by_contra h
    apply hne
    exact iterate_diskRotation_of_notMem h _
  have hdisp := dist_iterate_diskPerm (n := n) (k := k % n) hright
  have hq : q ^ (k % n) ≠ 1 := by
    intro he
    apply hne
    apply dist_eq_zero.1
    change dist ((⇑(diskPerm n rightCenter r))^[k % n] x) x = 0
    rw [hdisp]
    simp [show Letter.factor n .a ^ (k % n) = 1 from he]
  have hbound := hmin (k % n)
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)), hq⟩)
  have hcenter : dist leftCenter rightCenter = 2 := by
    rw [leftCenter, rightCenter, dist_eq_norm]
    norm_num
  have hxε := mem_ball.1 hx
  have hyε := mem_ball.1 hy
  have h₁ : 1 ≤ dist x rightCenter := by
    have htri := dist_triangle_left leftCenter rightCenter x
    have hε₁ : ε ≤ 1 := min_le_left _ _
    rw [hcenter] at htri
    linarith
  have hupper := dist_triangle_right ((⇑(permB n r))^[k % n] x) x leftCenter
  change dist ((⇑(diskPerm n rightCenter r))^[k % n] x) x ≤ _ at hupper
  rw [hdisp] at hupper
  have hlower : ‖q ^ (k % n) - 1‖ ≤ dist x rightCenter * ‖q ^ (k % n) - 1‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (norm_nonneg (q ^ (k % n) - 1))
  have hε₂ : ε ≤ ‖q ^ j - 1‖ / 2 := min_le_right _ _
  change dist x rightCenter * ‖q ^ (k % n) - 1‖ ≤ _ at hupper
  linarith

private theorem infinite_large_left_of_infinite_orbit {n : ℕ} (hn : 2 < n)
    {ε : ℝ} {r : ℝ} {p : ℂ} (hinf : (orbit n n r r p).Infinite)
    (hsep : ∀ {x y : ℂ}, x ∈ ball leftCenter ε → y ∈ ball leftCenter ε →
      y ∈ cycleClosure (permB n r) {x} → y = x) :
    {x ∈ orbit n n r r p | x ∈ leftDisk r ∧ ε ≤ dist x leftCenter}.Infinite := by
  intro hfin
  let O := orbit n n r r p
  let L := {x ∈ O | x ∈ leftDisk r ∧ ε ≤ dist x leftCenter}
  let A : ℂ → ℂ := permA n r
  let B : ℂ → ℂ := permB n r
  let Y := cycleClosure B (insert p L)
  let Z := cycleClosure A Y
  let W := cycleClosure B Z
  have hA : A^[n] = id := iterate_genA_self (by omega) r
  have hB : B^[n] = id := iterate_genB_self (by omega) r
  have hpA : MapsTo A O O := fun _ hx ↦ apply_mem_orbit (permA_mem_GG n n r r) hx
  have hpB : MapsTo B O O := fun _ hx ↦ apply_mem_orbit (permB_mem_GG n n r r) hx
  have hLY : L ⊆ Y := fun _ hx ↦ subset_cycleClosure _ _ (mem_insert_of_mem _ hx)
  have hYZ : Y ⊆ Z := subset_cycleClosure _ _
  have hZW : Z ⊆ W := subset_cycleClosure _ _
  have hYO : Y ⊆ O := cycleClosure_subset
    (insert_subset_iff.2 ⟨mem_orbit_self n n r r p, fun _ hx ↦ hx.1⟩) hpB
  have hZO : Z ⊆ O := cycleClosure_subset hYO hpA
  have hWO : W ⊆ O := cycleClosure_subset hZO hpB
  -- Every left cycle point outside the small ball either belongs to L or was already in Y.
  have hZY {y : ℂ} (hy : y ∈ Z) (hε : y ∉ ball leftCenter ε) : y ∈ Y := by
    obtain ⟨x, hx, k, rfl⟩ := hy
    by_cases hxdisk : x ∈ leftDisk r
    · have hdisk := (mapsTo_genA n r).iterate k hxdisk
      have hdist : ε ≤ dist (A^[k] x) leftCenter := le_of_not_gt (fun h ↦ hε (mem_ball.2 h))
      exact hLY ⟨(hpA.iterate k) (hYO hx), hdisk, hdist⟩
    · change (diskRotation n leftCenter r)^[k] x ∈ Y
      rwa [iterate_diskRotation_of_notMem hxdisk]
  -- A right step from Z to a point in the small ball is either trivial or starts in Y.
  have hWZ {x : ℂ} (hx : x ∈ W) (hdisk : x ∈ leftDisk r) : x ∈ Z := by
    by_cases hε : x ∈ ball leftCenter ε
    · obtain ⟨y, hy, k, hk⟩ := hx
      by_cases hyε : y ∈ ball leftCenter ε
      · have hxy := hsep hyε hε ⟨y, mem_singleton _, k, hk⟩
        rwa [hxy]
      · rw [← hk]
        exact hYZ ((mapsTo_cycleClosure B (insert p L)).iterate k (hZY hy hyε))
    · exact hYZ (hLY ⟨hWO hx, hdisk, le_of_not_gt (fun h ↦ hε (mem_ball.2 h))⟩)
  have hWA : MapsTo A W W := by
    intro x hx
    by_cases hdisk : x ∈ leftDisk r
    · exact hZW (mapsTo_cycleClosure A Y (hWZ hx hdisk))
    · change diskRotation n leftCenter r x ∈ W
      rwa [diskRotation_of_notMem hdisk]
  have hWfin : W.Finite := cycleClosure_finite (by omega) hB
    (cycleClosure_finite (by omega) hA (cycleClosure_finite (by omega) hB (hfin.insert p)))
  exact hinf (hWfin.subset (orbit_subset (hZW (hYZ (subset_cycleClosure _ _ (mem_insert p L))))
    (mem_preserving_of_mapsTo (by omega) hA hWA)
    (mem_preserving_of_mapsTo (by omega) hB (mapsTo_cycleClosure _ _))))

/-- An equal-radius orbit can be infinite only at an order greater than two. -/
theorem two_lt_of_infinite_orbit {n : ℕ} {r : ℝ} {p : ℂ}
    (hinf : (orbit n n r r p).Infinite) : 2 < n := by
  have h : (infiniteRadii n).Nonempty := ⟨r, infinite_GG_of_infinite_orbit hinf⟩
  rcases infiniteRadii_nonempty_iff.1 h with h | h <;> omega

/-- From any point of an infinite orbit a left-to-right crossing source is reachable by
fewer than `n` right moves followed by fewer than `n` left moves. The point is reachable
from the source with the generators in reverse order, under the same bounds. -/
theorem exists_nearby_leftToRight {n : ℕ} {r : ℝ} {p x : ℂ}
    (hinf : (orbit n n r r p).Infinite) (hx : x ∈ orbit n n r r p) :
    ∃ z ∈ leftToRight n r p, (∃ i < n, ∃ j < n, (genA n r)^[j] ((genB n r)^[i] x) = z) ∧
      ∃ i < n, ∃ j < n, (genB n r)^[j] ((genA n r)^[i] z) = x := by
  have hn := two_lt_of_infinite_orbit hinf
  have hn' : 0 < n := by omega
  let A := genA n r
  let B := genB n r
  let Y := cycleClosure B {x}
  have hA : A^[n] = id := iterate_genA_self hn'.ne' r
  have hB : B^[n] = id := iterate_genB_self hn'.ne' r
  have hBmaps : MapsTo B Y Y := mapsTo_cycleClosure _ _
  have hy : ∃ y ∈ Y, y ∈ leftDisk r ∧ y ≠ leftCenter := by
    by_contra! h
    have hAmaps : MapsTo A Y Y := by
      intro y hy
      have hfix : A y = y := by
        by_cases hdisk : y ∈ leftDisk r
        · have hc := h y hy hdisk
          change diskRotation n leftCenter r y = y
          rw [diskRotation_of_mem hdisk, hc, rotation_self]
        · exact diskRotation_of_notMem hdisk
      rwa [hfix]
    have hY : Y.Finite := cycleClosure_finite hn' hB (finite_singleton x)
    apply hinf
    rw [← orbit_eq_of_mem hx]
    exact hY.subset (orbit_subset (subset_cycleClosure _ _ (mem_singleton x))
      (mem_preserving_of_mapsTo hn'.ne' hA hAmaps)
      (mem_preserving_of_mapsTo hn'.ne' hB hBmaps))
  obtain ⟨y, hy, hdy, hcy⟩ := hy
  have hy' : y ∈ orbit n n r r p :=
    cycleClosure_subset (singleton_subset_iff.2 hx)
      (fun _ ht ↦ apply_mem_orbit (permB_mem_GG n n r r) ht) hy
  obtain ⟨z, hz, hyz⟩ := exists_iterate_leftToRight hn hy' hdy hcy
  obtain ⟨i, hi, hix⟩ := exists_lt_iterate_eq_of_mem_cycleClosure_singleton hn' hB hy
  obtain ⟨j, hj, hjy⟩ := exists_lt_iterate_eq_of_mem_cycleClosure_singleton hn' hA
    (mem_cycleClosure_reverse hn' hA hyz)
  obtain ⟨k, hk, hkz⟩ := exists_lt_iterate_eq_of_mem_cycleClosure_singleton hn' hA hyz
  obtain ⟨l, hl, hly⟩ := exists_lt_iterate_eq_of_mem_cycleClosure_singleton hn' hB
    (mem_cycleClosure_reverse hn' hB hy)
  exact ⟨z, hz, ⟨i, hi, j, hj, by rw [hix, hjy]⟩, k, hk, l, hl, by rw [hkz, hly]⟩

/-- At each order, a uniform positive length cutoff leaves infinitely many left-to-right crossing
edges in every infinite orbit. -/
theorem exists_pos_infinite_orbit_iff_infinite_leftToRight_of_le_dist (n : ℕ) :
    ∃ δ > (0 : ℝ), ∀ (r : ℝ) (p : ℂ), (orbit n n r r p).Infinite ↔
      {z ∈ leftToRight n r p | δ ≤ dist (permA n r z) z}.Infinite := by
  by_cases hn : 2 < n
  · obtain ⟨ε, hε, hsep⟩ := exists_pos_ball_separates_right_cycles hn
    let d := ‖Letter.factor n .a - 1‖
    have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 (factor_a_ne_one hn))
    refine ⟨ε * d, mul_pos hε hd, fun r p ↦ ⟨?_, ?_⟩⟩
    · intro hinf hfin
      let T := {z ∈ leftToRight n r p | ε * d ≤ dist (permA n r z) z}
      change T.Finite at hfin
      apply infinite_large_left_of_infinite_orbit hn hinf (hsep r)
      refine (cycleClosure_finite (n := n) (by omega)
        (iterate_genA_self (by omega) r) hfin).subset ?_
      rintro x ⟨hx, hxdisk, hxlarge⟩
      have hxc : x ≠ leftCenter := by
        rintro rfl
        rw [dist_self] at hxlarge
        exact hε.not_ge hxlarge
      obtain ⟨z, hz, hxz⟩ := exists_iterate_leftToRight hn hx hxdisk hxc
      have hzdisk : z ∈ leftDisk r := by
        by_contra h
        have hfix : permA n r z = z := diskRotation_of_notMem h
        exact hz.2.2.not_ge (hfix.symm ▸ hz.2.1)
      have hzlarge : ε ≤ dist z leftCenter := by
        obtain ⟨w, hw, k, rfl⟩ := hxz
        rw [mem_singleton_iff] at hw
        subst w
        change ε ≤ dist ((diskRotation n leftCenter r)^[k] z) leftCenter at hxlarge
        rw [iterate_diskRotation_of_mem hzdisk, iterate_rotation, dist_eq_norm,
          add_sub_cancel_left, norm_mul, norm_pow, norm_exp_rotationAngle, one_pow, one_mul,
          ← dist_eq_norm] at hxlarge
        exact hxlarge
      have hzlen : ε * d ≤ dist (permA n r z) z := by
        have he := dist_iterate_diskPerm (n := n) (k := 1) hzdisk
        rw [iterate_one, pow_one] at he
        change ε * d ≤ dist (diskPerm n leftCenter r z) z
        rw [he]
        exact mul_le_mul_of_nonneg_right hzlarge hd.le
      have hzT : z ∈ T := ⟨hz, hzlen⟩
      exact cycleClosure_subset (singleton_subset_iff.2 (subset_cycleClosure _ _ hzT))
        (mapsTo_cycleClosure _ _) hxz
    · intro h
      refine h.mono ?_
      intro z hz
      exact hz.1.1
  · refine ⟨1, zero_lt_one, fun r p ↦ ⟨?_, ?_⟩⟩
    · intro h
      exact (hn (two_lt_of_infinite_orbit h)).elim
    · intro h
      refine h.mono ?_
      intro z hz
      exact hz.1.1

/-- An orbit is infinite exactly when it contains infinitely many left-to-right crossing edges. -/
theorem infinite_orbit_iff_infinite_leftToRight (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔ (leftToRight n r p).Infinite := by
  obtain ⟨δ, -, hδ⟩ := exists_pos_infinite_orbit_iff_infinite_leftToRight_of_le_dist n
  refine ⟨?_, ?_⟩
  · intro h
    refine ((hδ r p).1 h).mono ?_
    intro z hz
    exact hz.1
  · intro h
    refine h.mono ?_
    intro z hz
    exact hz.1

end TDCSG.CriticalRadius

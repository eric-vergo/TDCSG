/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameThreshold
public import TDCSG.Family.SpinMatrix

/-!
# Disk tests separate critical infinite-orbit points

If every conjugate disk test containing a critical infinite-orbit point also contains another
point, both points follow the same affine frames along every sequence of active rotations.
Their midpoint then reaches every such frame at a strictly smaller radius, contradicting
subcritical finiteness. Thus the disk tests distinguish critical infinite-orbit points, and
the same tests give opposite signs in the spin lift.
-/

@[expose] public section

open Complex Equiv Metric Polynomial Set
open TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Family

/-- The midpoint of two points in a closed disk lies in the concentric closed disk with
squared radius reduced by one quarter of their squared distance. -/
theorem midpoint_mem_smaller_closedBall {x y c : ℂ} {r : ℝ}
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    (x + y) / 2 ∈ closedBall c √(r ^ 2 - dist x y ^ 2 / 4) := by
  have hx' : ‖x - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
  have hy' : ‖y - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hpara := parallelogram_law_with_norm ℝ (x - c) (y - c)
  rw [show x - c - (y - c) = x - y by ring] at hpara
  rw [mem_closedBall, dist_eq_norm, dist_eq_norm,
    show (x + y) / 2 - c = (x - c + (y - c)) / 2 by ring, norm_div, Complex.norm_two]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hx' 2, pow_le_pow_left₀ (norm_nonneg _) hy' 2]

private theorem diskPerm_apply_affine_frame {n : ℕ} {r : ℝ} {u b z c : ℂ}
    (hz : u * z + b ∈ closedBall c r) :
    diskPerm n c r (u * z + b) =
      (Letter.factor n .a * u) * z + (c + Letter.factor n .a * (b - c)) := by
  rw [diskPerm_apply, diskRotation_of_mem hz]
  simp only [rotation, Letter.factor]
  ring

/-- A conjugate disk test contains each critical infinite-orbit point while excluding any
specified different point. -/
theorem exists_separating_disk_test {n : ℕ} {p q : ℂ}
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) (hpq : p ≠ q) :
    ∃ g ∈ GG n n (criticalRadius n) (criticalRadius n),
      ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
        g p ∈ closedBall c (criticalRadius n) ∧ g q ∉ closedBall c (criticalRadius n) := by
  let r := criticalRadius n
  let s := √(r ^ 2 - dist p q ^ 2 / 4)
  let m := (p + q) / 2
  have hne : (infiniteRadii n).Nonempty := ⟨r, infinite_GG_of_infinite_orbit hp⟩
  have hn := order_ne_zero_of_nonempty hne
  have hs : s < r := by
    apply (Real.sqrt_lt' (zero_lt_one.trans_le (one_le_criticalRadius hne))).2
    linarith [sq_pos_of_pos (dist_pos.2 hpq)]
  by_contra! htest
  have hreach {f : ℂ × ℂ} (hf : ReachableFrame n r p f) :
      ReachableFrame n s m f ∧
        ∃ g ∈ GG n n r r, g p = f.1 * p + f.2 ∧ g q = f.1 * q + f.2 := by
    induction hf with
    | one => exact ⟨.one, 1, (GG n n r r).one_mem, by simp, by simp⟩
    | @step u b c hf hc hmem ih =>
      obtain ⟨hf', g, hg, hgp, hgq⟩ := ih
      have hq : u * q + b ∈ closedBall c r := by
        rw [← hgq]
        exact htest g hg c hc (hgp ▸ hmem)
      have hdist : dist (u * p + b) (u * q + b) = dist p q := by
        rw [dist_eq_norm, show u * p + b - (u * q + b) = u * (p - q) by ring,
          norm_mul, norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn, one_mul, dist_eq_norm]
      have hm := midpoint_mem_smaller_closedBall hmem hq
      rw [hdist, show (u * p + b + (u * q + b)) / 2 = u * m + b by dsimp [m]; ring] at hm
      have hdisk : diskPerm n c r ∈ GG n n r r := by
        rcases hc with rfl | rfl
        · exact permA_mem_GG n n r r
        · exact permB_mem_GG n n r r
      refine ⟨.step hf' hc hm, diskPerm n c r * g, (GG n n r r).mul_mem hdisk hg, ?_, ?_⟩
      · simpa only [Perm.mul_apply, hgp] using diskPerm_apply_affine_frame hmem
      · simpa only [Perm.mul_apply, hgq] using diskPerm_apply_affine_frame hq
  have hsub : reachableFrames n r p ⊆ reachableFrames n s m :=
    fun _ hf ↦ (hreach hf).1
  let _ : Finite (GG n n s s) := finite_GG_of_lt_criticalRadius hs
  have hfin : (reachableFrames n s m).Finite := by
    apply finite_of_encard_le_coe (k := (nthRootsFinset n (1 : ℂ)).card * Nat.card (GG n n s s))
    simpa only [Nat.cast_mul] using encard_reachableFrames_le_card hn m
  apply hp
  rw [← image_reachableFrames_eq_orbit hn]
  exact (hfin.subset hsub).image _

/-- The set of conjugate disk tests that contain the point. -/
def diskTestSignature (n : ℕ) (r : ℝ) (z : ℂ) :
    Set (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)) :=
  {t | (t.1 : Perm ℂ) z ∈ closedBall (t.2 : ℂ) r}

/-- The disk tests determine a critical infinite-orbit point uniquely among all plane points. -/
theorem eq_of_diskTestSignature_eq_of_infinite_orbit {n : ℕ} {p q : ℂ}
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (h : diskTestSignature n (criticalRadius n) p = diskTestSignature n (criticalRadius n) q) :
    p = q := by
  by_contra hpq
  obtain ⟨g, hg, c, hc, hgp, hgq⟩ := exists_separating_disk_test hp hpq
  have ht : (⟨g, hg⟩, ⟨c, hc⟩) ∈ diskTestSignature n (criticalRadius n) p := hgp
  have ht' : (⟨g, hg⟩, ⟨c, hc⟩) ∈ diskTestSignature n (criticalRadius n) q := h ▸ ht
  exact hgq ht'

/-- The disk-test signature is injective on critical infinite-orbit points. -/
theorem diskTestSignature_injOn (n : ℕ) :
    InjOn (diskTestSignature n (criticalRadius n))
      {z | (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite} :=
  fun _ hp _ _ h ↦ eq_of_diskTestSignature_eq_of_infinite_orbit hp h

/-- At a separating disk test, the `n`-th spin matrix power is the negative identity at
the critical infinite-orbit point and the identity at the other point. -/
theorem exists_separating_spin_sign {n : ℕ} {p q : ℂ}
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) (hpq : p ≠ q) :
    ∃ g ∈ GG n n (criticalRadius n) (criticalRadius n),
      ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
        spinMatrix c (encode n (criticalRadius n)) (g p) ^ n = -1 ∧
          spinMatrix c (encode n (criticalRadius n)) (g q) ^ n = 1 := by
  have hne : (infiniteRadii n).Nonempty :=
    ⟨criticalRadius n, infinite_GG_of_infinite_orbit hp⟩
  have hn := order_ne_zero_of_nonempty hne
  have hr := zero_lt_one.trans_le (one_le_criticalRadius hne)
  obtain ⟨g, hg, c, hc, hgp, hgq⟩ := exists_separating_disk_test hp hpq
  refine ⟨g, hg, c, hc, spinMatrix_encode_pow hn hr hgp, ?_⟩
  rw [spinMatrix_of_notMem, one_pow]
  rwa [norm_encode_sq n hr.le]

end TDCSG.Family

end

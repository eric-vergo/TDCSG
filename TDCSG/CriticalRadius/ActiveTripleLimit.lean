/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ActiveTriple

/-!
# Limit shapes and repeatability on active rays
-/

@[expose] public section

open Complex Metric Set Filter Topology TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ActiveTriple

open ProjectionHeight ReducedPair

variable {m n k : ℕ} {p q : ℂ} {r R ε : ℝ} {x y : Triple}

theorem threshold_tendsto (h : Admissible m n) :
    Tendsto (threshold m n) atTop (𝓝 (firstRadius m n)) := by
  rw [firstRadius_eq_iSup_threshold h]
  exact tendsto_atTop_ciSup (monotone_threshold h)
    ⟨firstRadius m n, forall_mem_range.mpr fun l ↦ (isLeast_threshold h l).2
      (firstRadius_mem h l)⟩

/-- Two near registrations of the same tests cannot choose widely separated centers. -/
theorem registered_bound (h : Admissible m n) (a : ActiveFrameRay m n p R)
    (s k : ℕ) (f : ℂ ≃ᵢ ℂ) (hR : R ≤ r)
    (hq : ∀ i ∈ Ico s (s + (k + 1)), dist (f (a.test i)) q ≤ r) :
    dist (f p) q ≤ 2 * √(r ^ 2 - threshold m n k ^ 2) := by
  obtain ⟨u, c, t, ht, _, _, hu, hs, _⟩ := window h a s k
  have hn := nonneg_of_mem_radii (isLeast_threshold h k).1
  have hb (z : ℂ) (hz : ∀ j, dist (a.test (u j)) z ≤ r) :
      dist c z ≤ √(r ^ 2 - threshold m n k ^ 2) := by
    have hl := hs.center_bound (hn.trans ht) (fun j ↦ (hu j).2.le) hz
    have he : dist c z ^ 2 ≤ r ^ 2 - threshold m n k ^ 2 := by
      linarith only [hl, pow_le_pow_left₀ hn ht 2]
    exact (Real.le_sqrt dist_nonneg ((sq_nonneg _).trans he)).mpr he
  have hp := hb p fun j ↦ (mem_closedBall.mp (a.active (u j))).trans hR
  have hy := hb (f.symm q) fun j ↦ by
    rw [← f.dist_eq, f.apply_symm_apply]
    exact hq _ (hu j).1
  rw [← f.symm.dist_eq, f.symm_apply_apply, two_mul]
  exact (dist_triangle_left _ _ c).trans (add_le_add hp hy)

/-- Site repetitions and arbitrary correspondences are allowed. Only the source
must be a consecutive block. -/
theorem match_bound (h : Admissible m n) (a : ActiveFrameRay m n p R)
    (b : ActiveFrameRay m n q R) (s k : ℕ) (f : ℂ ≃ᵢ ℂ) (he : 0 ≤ ε)
    (hm : ∀ i ∈ Ico s (s + (k + 1)), ∃ j, dist (f (a.test i)) (b.test j) ≤ ε) :
    dist (f p) q ≤ 2 * √((R + ε) ^ 2 - threshold m n k ^ 2) := by
  apply registered_bound h a s k f (le_add_of_nonneg_right he)
  intro i hi
  obtain ⟨j, hj⟩ := hm i hi
  rw [add_comm]
  exact (dist_triangle _ _ _).trans (add_le_add hj (mem_closedBall.mp (b.active j)))

/-- The square-root error in the registration bound vanishes with the radius gap. -/
theorem sqrt_gap {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 r)) :
    Tendsto (fun k ↦ √(r ^ 2 - t k ^ 2)) atTop (𝓝 0) := by
  have hz : Tendsto (fun k ↦ r ^ 2 - t k ^ 2) atTop (𝓝 (r ^ 2 - r ^ 2)) :=
    (ht.pow 2).const_sub _
  rw [sub_self] at hz
  simpa using hz.sqrt

/-- An infinite itinerary fixes the seed, up to the fixed registration of its tests. -/
theorem unique_seed (h : Admissible m n) (a : ActiveFrameRay m n p (firstRadius m n))
    (f : ℂ ≃ᵢ ℂ) (hq : ∀ k : ℕ, ∃ s : ℕ, ∀ i ∈ Ico s (s + (k + 1)),
      dist (f (a.test i)) q ≤ firstRadius m n) : f p = q := by
  have hz : Tendsto (fun k ↦ 2 * √(firstRadius m n ^ 2 - threshold m n k ^ 2))
      atTop (𝓝 0) := by
    simpa using (sqrt_gap (threshold_tendsto h)).const_mul 2
  apply dist_eq_zero.mp
  refine le_antisymm (ge_of_tendsto' hz ?_) dist_nonneg
  intro k
  obtain ⟨s, hs⟩ := hq k
  exact registered_bound h a s k f le_rfl hs

/-- Open-disk exclusion persists under convergence of the three coordinates and budget. -/
theorem Supports.limit {z : ℕ → Triple} {t : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x))
    (ht : Tendsto t atTop (𝓝 r)) (hs : ∀ i, Supports (z i) (t i)) : Supports x r := by
  intro q
  by_contra! h
  have he : ∀ᶠ i in atTop, ∀ j, dist (z i j) q < t i :=
    eventually_all.mpr fun j ↦
      (((tendsto_pi_nhds.mp hz j).dist tendsto_const_nhds).eventually_lt ht (h j))
  obtain ⟨i, hi⟩ := he.exists
  obtain ⟨j, hj⟩ := hs i q
  exact hj.not_gt (hi j)

/-- A limiting support along the specified windows, with the full three contact coordinates. -/
def Along (a : ActiveFrameRay m n p R) (s : ℕ → ℕ) (x : Triple) : Prop :=
  ∃ (u : ℕ → Fin 3 → ℕ) (φ : ℕ → ℕ), StrictMono φ ∧
    (∀ k j, u k j ∈ Ico (s k) (s k + (k + 1))) ∧
    (∀ k, Supports (a.test ∘ u k) (threshold m n k)) ∧
    Tendsto (fun i ↦ a.test ∘ u (φ i)) atTop (𝓝 x) ∧
    (∀ j, dist (x j) p = R)

/-- The offsets can depend on the window lengths, for example to extract disjoint blocks. -/
theorem exists_along (h : Admissible m n) (a : ActiveFrameRay m n p (firstRadius m n))
    (s : ℕ → ℕ) : ∃ x, Along a s x := by
  choose u c t ht hl _ hu hs hb using fun k ↦ window h a (s k) k
  have hlim : Tendsto t atTop (𝓝 (firstRadius m n)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (threshold_tendsto h) tendsto_const_nhds ht hl
  have hc : Tendsto c atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hz := sqrt_gap hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ ↦ dist_nonneg) fun k ↦ ?_
    have he : dist (c k) p ^ 2 ≤ firstRadius m n ^ 2 - t k ^ 2 := by linarith [hb k]
    exact (Real.le_sqrt dist_nonneg ((sq_nonneg _).trans he)).mpr he
  have hk : IsCompact {x : Triple | ∀ j, x j ∈ closedBall p (firstRadius m n)} :=
    isCompact_pi_infinite fun _ ↦ isCompact_closedBall _ _
  obtain ⟨x, -, φ, hm, hx⟩ := hk.tendsto_subseq (x := fun k ↦ a.test ∘ u k)
    (fun _ _ ↦ a.active _)
  refine ⟨x, u, φ, hm, fun k j ↦ (hu k j).1, ?_, hx, ?_⟩
  · intro k y
    obtain ⟨j, hj⟩ := hs k y
    exact ⟨j, (ht k).trans hj⟩
  intro j
  apply tendsto_nhds_unique ((tendsto_pi_nhds.mp hx j).dist (hc.comp hm.tendsto_atTop))
  exact (hlim.comp hm.tendsto_atTop).congr (fun i ↦ (hu (φ i) j).2.symm)

theorem Along.tight (h : Admissible m n) {a : ActiveFrameRay m n p R} {s : ℕ → ℕ}
    (hx : Along a s x) : Supports x (firstRadius m n) ∧ ∀ j, dist (x j) p = R := by
  obtain ⟨u, φ, hm, _, hs, ht, hr⟩ := hx
  exact ⟨Supports.limit ht ((threshold_tendsto h).comp hm.tendsto_atTop) (fun i ↦ hs (φ i)), hr⟩

end TDCSG.CriticalRadius.ActiveTriple

end

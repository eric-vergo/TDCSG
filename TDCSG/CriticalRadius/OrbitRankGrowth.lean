/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.OrbitTensor

/-!
# Cut rank growth on orbit word balls

On an infinite orbit, each successive annulus of width four times the order contains a new
left-to-right crossing source whose target also lies in the containing word ball. The exact
wire rank formula gives an exponential lower bound in word length.
-/

@[expose] public section

open Complex Function Set

namespace TDCSG.CriticalRadius

/-- The points reached from `p` by at most `m` forward moves of the two disk generators. -/
noncomputable def orbitWordBall (n : ℕ) (r : ℝ) : ℕ → ℂ → Finset ℂ
  | 0, p => {p}
  | m + 1, p => by
    classical
    let S := orbitWordBall n r m p
    exact S ∪ S.image (genA n r) ∪ S.image (genB n r)

/-- Increasing the word length bound enlarges the word ball. -/
theorem orbitWordBall_mono (n : ℕ) (r : ℝ) (p : ℂ) :
    Monotone (fun m ↦ orbitWordBall n r m p) := by
  classical
  apply monotone_nat_of_le_succ
  intro m z hz
  rw [orbitWordBall]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)

/-- One more move allows the left generator. -/
theorem genA_mem_orbitWordBall_succ {n m : ℕ} {r : ℝ} {p x : ℂ}
    (hx : x ∈ orbitWordBall n r m p) :
    genA n r x ∈ orbitWordBall n r (m + 1) p := by
  classical
  rw [orbitWordBall]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))

/-- One more move allows the right generator. -/
theorem genB_mem_orbitWordBall_succ {n m : ℕ} {r : ℝ} {p x : ℂ}
    (hx : x ∈ orbitWordBall n r m p) :
    genB n r x ∈ orbitWordBall n r (m + 1) p := by
  classical
  rw [orbitWordBall]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)

private theorem iterate_mem_orbitWordBall {n m k : ℕ} {r : ℝ} {p x : ℂ} {f : ℂ → ℂ}
    (hf : ∀ {j y}, y ∈ orbitWordBall n r j p → f y ∈ orbitWordBall n r (j + 1) p)
    (hx : x ∈ orbitWordBall n r m p) : f^[k] x ∈ orbitWordBall n r (m + k) p := by
  induction k with
  | zero => simpa only [iterate_zero_apply, Nat.add_zero] using hx
  | succ k ih =>
    simpa only [iterate_succ_apply', Nat.add_succ] using hf ih

/-- Each word ball is contained in the orbit of its seed. -/
theorem orbitWordBall_subset_orbit (n : ℕ) (r : ℝ) (m : ℕ) (p : ℂ) :
    ↑(orbitWordBall n r m p) ⊆ orbit n n r r p := by
  classical
  induction m with
  | zero =>
    intro z hz
    have h : z = p := Finset.mem_singleton.1 hz
    exact h.symm ▸ mem_orbit_self n n r r p
  | succ m ih =>
    intro z hz
    change z ∈ orbitWordBall n r (m + 1) p at hz
    rw [orbitWordBall] at hz
    rcases Finset.mem_union.1 hz with hz | hz
    · rcases Finset.mem_union.1 hz with hz | hz
      · exact ih hz
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact apply_mem_orbit (permA_mem_GG n n r r) (ih hx)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact apply_mem_orbit (permB_mem_GG n n r r) (ih hx)

/-- Once a word ball stops growing it is the full orbit. -/
theorem orbitWordBall_eq_orbit_of_eq_succ {n m : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0)
    (he : orbitWordBall n r m p = orbitWordBall n r (m + 1) p) :
    (orbitWordBall n r m p : Set ℂ) = orbit n n r r p := by
  have hp : p ∈ orbitWordBall n r m p :=
    orbitWordBall_mono n r p (Nat.zero_le m) (Finset.mem_singleton_self p)
  refine (orbitWordBall_subset_orbit n r m p).antisymm (orbit_subset hp ?_ ?_)
  · refine mem_preserving_of_mapsTo hn (iterate_genA_self hn r) fun x hx ↦ ?_
    change genA n r x ∈ orbitWordBall n r m p
    exact he.symm ▸ genA_mem_orbitWordBall_succ hx
  · refine mem_preserving_of_mapsTo hn (iterate_genB_self hn r) fun x hx ↦ ?_
    change genB n r x ∈ orbitWordBall n r m p
    exact he.symm ▸ genB_mem_orbitWordBall_succ hx

/-- An orbit with more than `m` points already has more than `m` points within `m` moves. -/
theorem lt_card_orbitWordBall_of_lt_encard {n m : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0)
    (h : ↑m < (orbit n n r r p).encard) : m < (orbitWordBall n r m p).card := by
  induction m with
  | zero => simp [orbitWordBall]
  | succ m ih =>
    by_cases he : orbitWordBall n r m p = orbitWordBall n r (m + 1) p
    · rw [← orbitWordBall_eq_orbit_of_eq_succ hn he, encard_coe_eq_coe_finsetCard, he] at h
      exact ENat.natCast_lt_natCast.1 h
    have hlt := Finset.ssubset_iff_subset_ne.2 ⟨orbitWordBall_mono n r p (Nat.le_succ m), he⟩
    exact Nat.lt_of_le_of_lt (ih ((Nat.cast_le.mpr (Nat.le_succ m)).trans_lt h))
      (Finset.card_lt_card hlt)

/-- Word balls of an infinite orbit grow strictly at each step. -/
theorem orbitWordBall_ssubset_succ {n : ℕ} {r : ℝ} {p : ℂ}
    (hinf : (orbit n n r r p).Infinite) (m : ℕ) :
    orbitWordBall n r m p ⊂ orbitWordBall n r (m + 1) p := by
  have hn : n ≠ 0 := by
    have := two_lt_of_infinite_orbit hinf
    omega
  refine Finset.ssubset_iff_subset_ne.2 ⟨orbitWordBall_mono n r p (Nat.le_succ m), fun he ↦ ?_⟩
  exact hinf ((orbitWordBall_eq_orbit_of_eq_succ hn he) ▸ (orbitWordBall n r m p).finite_toSet)

private theorem exists_crossing_in_wordBall_annulus {n : ℕ} {r : ℝ} {p : ℂ}
    (hinf : (orbit n n r r p).Infinite) (m : ℕ) :
    ∃ z ∈ leftToRight n r p, z ∉ orbitWordBall n r m p ∧
      z ∈ orbitWordBall n r (m + 4 * n) p ∧
      permA n r z ∈ orbitWordBall n r (m + 4 * n) p := by
  let d := m + 2 * n - 1
  obtain ⟨x, hx, hxd⟩ := Finset.exists_of_ssubset (orbitWordBall_ssubset_succ hinf d)
  obtain ⟨z, hz, ⟨i, hi, j, hj, hforw⟩, k, hk, l, hl, hback⟩ :=
    exists_nearby_leftToRight hinf (orbitWordBall_subset_orbit n r (d + 1) p hx)
  have hzball : z ∈ orbitWordBall n r (d + 1 + i + j) p := by
    rw [← hforw]
    exact iterate_mem_orbitWordBall genA_mem_orbitWordBall_succ
      (iterate_mem_orbitWordBall genB_mem_orbitWordBall_succ hx)
  refine ⟨z, hz, ?_, orbitWordBall_mono n r p (by dsimp [d]; omega) hzball,
    orbitWordBall_mono n r p (by dsimp [d]; omega) (genA_mem_orbitWordBall_succ hzball)⟩
  intro hzm
  have hxball : x ∈ orbitWordBall n r (m + k + l) p := by
    rw [← hback]
    exact iterate_mem_orbitWordBall genB_mem_orbitWordBall_succ
      (iterate_mem_orbitWordBall genA_mem_orbitWordBall_succ hzm)
  exact hxd (orbitWordBall_mono n r p (by dsimp [d]; omega) hxball)

private noncomputable def wordBallCrossingSources (n : ℕ) (r : ℝ) (p : ℂ) (m : ℕ) : Finset ℂ := by
  classical
  exact PermutationWires.crossingSources (permA n r) (orbitWindowLeft (orbitWordBall n r m p))
    (orbitWindowRight (orbitWordBall n r m p))

private theorem mem_wordBallCrossingSources {n m : ℕ} {r : ℝ} {p z : ℂ} :
    z ∈ wordBallCrossingSources n r p m ↔ z ∈ leftToRight n r p ∧
      z ∈ orbitWordBall n r m p ∧ permA n r z ∈ orbitWordBall n r m p := by
  classical
  simp only [wordBallCrossingSources, PermutationWires.mem_crossingSources,
    orbitWindowLeft, orbitWindowRight, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hz, hl⟩, ht, hr⟩
    exact ⟨⟨orbitWordBall_subset_orbit n r m p hz, hl, hr⟩, hz, ht⟩
  · rintro ⟨hz, hs, ht⟩
    exact ⟨⟨hs, hz.2.1⟩, ht, hz.2.2⟩

private theorem wordBallCrossingSources_mono (n : ℕ) (r : ℝ) (p : ℂ) :
    Monotone (wordBallCrossingSources n r p) := by
  intro a b hab z hz
  obtain ⟨hz, hs, ht⟩ := mem_wordBallCrossingSources.1 hz
  exact mem_wordBallCrossingSources.2
    ⟨hz, orbitWordBall_mono n r p hab hs, orbitWordBall_mono n r p hab ht⟩

private theorem le_card_wordBallCrossingSources {n : ℕ} {r : ℝ} {p : ℂ}
    (hinf : (orbit n n r r p).Infinite) (k : ℕ) :
    k ≤ (wordBallCrossingSources n r p (4 * n * k)).card := by
  classical
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.mul_succ]
    obtain ⟨z, hz, hnot, hs, ht⟩ := exists_crossing_in_wordBall_annulus hinf (4 * n * k)
    have hn : z ∉ wordBallCrossingSources n r p (4 * n * k) :=
      fun h ↦ hnot (mem_wordBallCrossingSources.1 h).2.1
    have hsub : insert z (wordBallCrossingSources n r p (4 * n * k)) ⊆
        wordBallCrossingSources n r p (4 * n * k + 4 * n) :=
      Finset.insert_subset_iff.2 ⟨mem_wordBallCrossingSources.2 ⟨hz, hs, ht⟩,
        wordBallCrossingSources_mono n r p (Nat.le_add_right _ _)⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hn] at hcard
    exact (Nat.succ_le_succ ih).trans hcard

/-- On an infinite orbit, a depth of `m` forward moves gives at least one independent
crossing bit per block of `4 * n` moves. -/
theorem two_pow_le_rank_orbitCutTensor_wordBall {n : ℕ} {r : ℝ} {p : ℂ}
    (hinf : (orbit n n r r p).Infinite) (m : ℕ) :
    2 ^ (m / (4 * n)) ≤ (orbitCutTensor n r (orbitWordBall n r m p)).rank := by
  have hcard : m / (4 * n) ≤ (wordBallCrossingSources n r p m).card :=
    (le_card_wordBallCrossingSources hinf _).trans (Finset.card_le_card
      (wordBallCrossingSources_mono n r p (by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self _ _)))
  calc
    2 ^ (m / (4 * n)) ≤ 2 ^ (wordBallCrossingSources n r p m).card :=
      Nat.pow_le_pow_right (by decide) hcard
    _ ≤ (orbitCutTensor n r (orbitWordBall n r m p)).rank := by
      rw [rank_orbitCutTensor_eq]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

/-- The cut ranks on the word balls of one seed are unbounded exactly when its orbit is
infinite. -/
theorem infinite_orbit_iff_unbounded_rank_orbitCutTensor_wordBall (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔ ∀ M : ℕ, ∃ m : ℕ,
      M < (orbitCutTensor n r (orbitWordBall n r m p)).rank := by
  refine ⟨fun hinf M ↦ ?_, fun h ↦ (infinite_orbit_iff_hasUnboundedOrbitCutRanks n r p).2 ?_⟩
  · have hn : 0 < 4 * n := by
      have := two_lt_of_infinite_orbit hinf
      omega
    have hle := two_pow_le_rank_orbitCutTensor_wordBall hinf (4 * n * M)
    rw [Nat.mul_div_cancel_left _ hn] at hle
    exact ⟨4 * n * M, Nat.lt_two_pow_self.trans_le hle⟩
  · intro M
    obtain ⟨m, hm⟩ := h M
    exact ⟨orbitWordBall n r m p, orbitWordBall_subset_orbit n r m p, hm⟩

end TDCSG.CriticalRadius

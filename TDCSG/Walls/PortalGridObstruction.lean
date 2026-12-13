/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PortalGridPath
import TDCSG.Walls.PortalBudgets
import TDCSG.Walls.FiniteErrors
import Mathlib.Order.Interval.Set.Nat

/-!
# A finite square obstruction at all subcritical and critical radii

For each fixed edge budget and bound on the fibers, there is a single
finite square that admits no such map, even allowing arbitrary placements
in the plane. The side length is independent of the radius and the orbit.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.FiniteErrors

namespace TDCSG.Five.Label

local notation "R" => criticalRadius 5

variable {B J n N : ℕ} {f : ℕ × ℕ → ℂ}

/-- A longer edge budget admits every previously allowed map. -/
theorem GridBound.mono_budget {r : ℝ} {B' : ℕ} (h : GridBound r B N f) (hB : B ≤ B') :
    GridBound r B' N f := by
  intro i hi j hj
  obtain ⟨hc, hr⟩ := h i hi j hj
  constructor
  · intro hi'
    obtain ⟨w, hw, he⟩ := hc hi'
    exact ⟨w, hw.trans hB, he⟩
  · intro hj'
    obtain ⟨w, hw, he⟩ := hr hj'
    exact ⟨w, hw.trans hB, he⟩

/-- The fiber bound also controls the preimage of an arbitrary finite set
of sites, counted only inside the square. -/
theorem GridFibers.ncard_preimage (h : GridFibers J N f) {D : Set ℂ} (hD : D.Finite) :
    {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ f p ∈ D}.ncard ≤ J * D.ncard := by
  induction D, hD using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    rw [ncard_insert_of_notMem ha hs, mul_add, mul_one, add_comm]
    have heq : {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ f p ∈ insert a s} =
        {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ f p = a} ∪
        {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ f p ∈ s} := by
      ext p
      simp only [mem_ofPred_eq, mem_insert_iff, mem_union]
      tauto
    rw [heq]
    exact (ncard_union_le _ _).trans (Nat.add_le_add (h a) ih)

private theorem finite_cells (N : ℕ) (P : ℕ × ℕ → Prop) :
    {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ P p}.Finite :=
  ((finite_Iio N).prod (finite_Iio N)).subset fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- Each word permutation contributes at most one starting site for each
forbidden endpoint. Counting these sites with multiplicity bounds the
number of grid cells that can reach a forbidden endpoint. -/
private theorem ncard_bad_cells (h : GridFibers J N f) {D : Set ℂ} (hD : D.Finite) :
    {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ ¬ GridGood D B (f p)}.ncard ≤
      J * (wordBall 5 R B).card * D.ncard := by
  let G := wordBall 5 R B
  let act := fun (g : GG 5 5 R R) (y : ℂ) ↦ g.val.symm y
  let sites := image2 act (G : Set _) D
  have hsites : sites.Finite := G.finite_toSet.image2 act hD
  have hb : sites.ncard ≤ G.card * D.ncard := by
    rw [← ncard_coe_finset]
    exact ncard_image2_le G.finite_toSet hD
  rw [mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left J hb)
  refine le_trans ?_ (h.ncard_preimage hsites)
  refine ncard_le_ncard ?_ (finite_cells N (fun p ↦ f p ∈ sites))
  rintro p ⟨hi, hj, hp⟩
  refine ⟨hi, hj, ?_⟩
  unfold GridGood at hp
  push Not at hp
  obtain ⟨w, hw, hy⟩ := hp
  refine ⟨wordPerm 5 R w, mem_wordBall.mpr ⟨w, hw, rfl⟩, _, hy, ?_⟩
  rw [← wordPerm_apply]
  exact (wordPerm 5 R w).val.symm_apply_apply (f p)

/-- One of the first `n` columns and at least `N - n` rows are intact
if fewer than `n` cells can reach the forbidden set. -/
private theorem exists_good_lines (h : GridFibers J N f) (hn : n < N)
    {D : Set ℂ} (hD : D.Finite) (hb : J * (wordBall 5 R B).card * D.ncard < n) :
    ∃ i < n, (∀ a < N, GridGood D B (f (i, a))) ∧
      ∃ T : Set ℕ, N - n ≤ T.ncard ∧
        ∀ j ∈ T, j < N ∧ ∀ a < N, GridGood D B (f (a, j)) := by
  let S := {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ ¬ GridGood D B (f p)}
  have hS : S.Finite := finite_cells N _
  have hs : S.ncard < n := (ncard_bad_cells h hD).trans_lt hb
  have hcol : (Prod.fst '' S).ncard < (Iio n).ncard := by
    rw [ncard_Iio_nat]
    exact (ncard_image_le hS).trans_lt hs
  obtain ⟨i, hi, ha⟩ := exists_mem_notMem_of_ncard_lt_ncard hcol (hS.image _)
  refine ⟨i, hi, ?_, Iio N \ Prod.snd '' S, ?_, ?_⟩
  · intro a ha'
    by_contra hbad
    exact ha ⟨(i, a), ⟨lt_trans hi hn, ha', hbad⟩, rfl⟩
  · have hrow := ncard_le_ncard_sdiff_add_ncard (Iio N) _ (hS.image Prod.snd)
    rw [ncard_Iio_nat] at hrow
    have : (Prod.snd '' S).ncard < n := (ncard_image_le hS).trans_lt hs
    omega
  · rintro j ⟨hj, hj'⟩
    refine ⟨hj, ?_⟩
    intro a ha'
    by_contra hbad
    exact hj' ⟨(a, j), ⟨ha', hj, hbad⟩, rfl⟩

/-- Uniform finite obstruction. A bound on the length of each edge word
and a bound on each fiber together limit the size of a square that can
be mapped into the plane at or below the fivefold critical radius. -/
theorem exists_grid_obstruction (B J : ℕ) :
    ∃ N : ℕ, ∀ r ≤ criticalRadius 5, ∀ f : ℕ × ℕ → ℂ,
      GridBound r B N f → ¬ GridFibers J N f := by
  let b := B + 1
  obtain ⟨n, N, -, hn, cuts⟩ := exists_portal_budgets b J (wordBall 5 R b).card
    (Nat.succ_pos _)
  refine ⟨N, ?_⟩
  intro r hr f hbound hf
  have h : GridBound R b N f := (hbound.mono_radius hr).mono_budget (Nat.le_succ _)
  let x := (f (0, 0) + 1) / 2
  obtain ⟨ε, lo, hi, hlo, hhi, hl, hh, hc, hbad, hb, hstrip, hs⟩ := cuts x
  obtain ⟨i, hi', hcol, T, hT, hrow⟩ := exists_good_lines hf hn hbad hb
  let A := insert (f (0, 0)) (portalStrip x lo hi (3 * b * N))
  have hsub : Iio N ×ˢ T ⊆ {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ f p ∈ A} := by
    rintro ⟨k, j⟩ ⟨hk, hj⟩
    obtain ⟨hj', hsafe⟩ := hrow j hj
    exact ⟨hk, hj', h.mem_strip rfl hlo hhi hl hh hi' hn hj' hk
      (by simpa only [Nat.cast_mul] using hc) hcol hsafe⟩
  refine hs.not_ge ?_
  calc
    N * (N - n) ≤ N * T.ncard := Nat.mul_le_mul_left _ hT
    _ = (Iio N ×ˢ T).ncard := by rw [ncard_prod, ncard_Iio_nat]
    _ ≤ _ := ncard_le_ncard hsub (finite_cells N _)
    _ ≤ J * A.ncard := hf.ncard_preimage (hstrip.insert _)
    _ ≤ _ := Nat.mul_le_mul_left _ (ncard_insert_le _ _)

end TDCSG.Five.Label

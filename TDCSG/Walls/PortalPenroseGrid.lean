/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PortalGrid
public import TDCSG.Walls.StarCodePath
import TDCSG.Walls.RhombRadius
import TDCSG.CriticalRadius.ChordReach

/-!
# A square grid in each one-sided Penrose graph

For each side there is an injection of the natural quadrant into the vertex set
with every positive unit step realized by a Penrose walk of at most ten edges.
Consequently an edge bound `B` on a map from those vertices into the disk system
induces a grid bound `10 * B` on squares of every size.
-/

@[expose] public section

open Set TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.Five.Label

/-- Every directed Penrose edge is realized by an actual disk word of bounded length. -/
def PenroseBound (k : ℕ) (r : ℝ) (B : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ x y, PenroseEdge k x y → ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w (f x) = f y

/-- At most `J` vertices on this side map to each point. -/
def PenroseFibers (k J : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ z, {x ∈ penroseSide k | f x = z}.Finite ∧ {x ∈ penroseSide k | f x = z}.ncard ≤ J

variable {k B J : ℕ} {r : ℝ} {f : ℂ → ℂ}

private noncomputable def site (p : ℕ × ℕ) : ℂ :=
  2 * ((p.1 : ℂ) + p.2 * Complex.I)

private theorem coord_eq {i j : ℕ} (h : |2 * (i : ℝ) - 2 * j| < 2) : i = j := by
  rw [abs_lt] at h
  rcases lt_trichotomy i j with h' | h' | h'
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
    linarith
  · exact h'
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
    linarith

private theorem site_eq {p q : ℕ × ℕ} (h : dist (site p) (site q) < 2) : p = q := by
  rw [dist_eq_norm] at h
  apply Prod.ext
  · apply coord_eq
    simpa [site] using (Complex.abs_re_le_norm _).trans_lt h
  · apply coord_eq
    simpa [site] using (Complex.abs_im_le_norm _).trans_lt h

private theorem short_walk {x y : ℂ} (hx : x ∈ penroseSide k) (hy : y ∈ penroseSide k)
    (h : dist x y ≤ 4) : ∃ m ≤ 10, PenroseWalk k m x y := by
  obtain ⟨a, ha, rfl⟩ := exists_penroseLabel hx
  obtain ⟨b, hb, rfl⟩ := exists_penroseLabel hy
  refine ⟨_, ?_, ha.shortest_walk hb⟩
  rw [dist_eq_norm] at h
  have hlt : (switchLength (a - b) : ℝ) < 11 := by
    nlinarith [(penrose_distance_bounds ha hb).2, norm_nonneg (proj a - proj b)]
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

/-- Sampling the square grid of spacing two via the sharp Penrose covering radius.
The error is strictly less than one, so different sites give different vertices. -/
theorem exists_penrose_grid_near (k : ℕ) (c : ℂ) :
    ∃ g : ℕ × ℕ → ℂ, Function.Injective g ∧ (∀ p, g p ∈ penroseSide k) ∧
      (∀ p, dist (g p) c ≤ 2 * ((p.1 : ℝ) + p.2) + 1) ∧
      ∀ i j : ℕ, (∃ m ≤ 10, PenroseWalk k m (g (i, j)) (g (i + 1, j))) ∧
        ∃ m ≤ 10, PenroseWalk k m (g (i, j)) (g (i, j + 1)) := by
  choose g hg hg' using fun p ↦ penroseSide_cover k (c + site p)
  have hd (p) : dist (c + site p) (g p) < 1 := by
    rw [dist_eq_norm]
    linarith [hg' p, Real.goldenRatio_lt_two]
  refine ⟨g, ?_, hg, ?_, fun i j ↦ ?_⟩
  · intro p q h
    apply site_eq
    have h' := hd p
    rw [h] at h'
    rw [← dist_add_left c]
    linarith [dist_triangle_right (c + site p) (c + site q) (g q), hd q]
  · intro p
    have hs : dist (c + site p) c ≤ 2 * ((p.1 : ℝ) + p.2) := by
      rw [dist_eq_norm, add_sub_cancel_left, site, norm_mul, Complex.norm_ofNat]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (norm_add_le ..).trans (by simp)
    linarith [dist_triangle (g p) (c + site p) c, hd p, dist_comm (g p) (c + site p)]
  · have step (p q) (h : dist (site p) (site q) = 2) :
        ∃ m ≤ 10, PenroseWalk k m (g p) (g q) := by
      apply short_walk (hg p) (hg q)
      rw [← dist_add_left c] at h
      linarith [dist_triangle (g p) (c + site p) (g q),
        dist_triangle (c + site p) (c + site q) (g q), dist_comm (c + site p) (g p), hd p, hd q]
    constructor
    · apply step
      have he : site (i + 1, j) = site (i, j) + 2 := by simp [site]; ring
      rw [he, dist_comm, dist_eq_norm, add_sub_cancel_left, Complex.norm_ofNat]
    · apply step
      have he : site (i, j + 1) = site (i, j) + 2 * Complex.I := by simp [site]; ring
      rw [he, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, mul_one]

/-- A single sampled quadrant with a uniform walk bound. -/
theorem exists_penrose_grid (k : ℕ) :
    ∃ g : ℕ × ℕ → ℂ, Function.Injective g ∧ (∀ p, g p ∈ penroseSide k) ∧
      ∀ i j : ℕ, (∃ m ≤ 10, PenroseWalk k m (g (i, j)) (g (i + 1, j))) ∧
        ∃ m ≤ 10, PenroseWalk k m (g (i, j)) (g (i, j + 1)) := by
  obtain ⟨g, hi, hg, -, hp⟩ := exists_penrose_grid_near k 0
  exact ⟨g, hi, hg, hp⟩

/-- Concatenating the actual words along a walk. -/
theorem PenroseBound.walk (h : PenroseBound k r B f) {m : ℕ} {x y : ℂ}
    (p : PenroseWalk k m x y) :
    ∃ w : List Letter, w.length ≤ m * B ∧ applyWord 5 r w (f x) = f y := by
  induction p with
  | nil => exact ⟨[], Nat.zero_le _, rfl⟩
  | cons e _ ih =>
    obtain ⟨w, hw, he⟩ := h _ _ e
    obtain ⟨v, hv, he'⟩ := ih
    exact ⟨w ++ v, by rw [List.length_append, Nat.succ_mul]; omega,
      by rw [applyWord_append, he, he']⟩

/-- Restricting to the sampled vertices gives one map on every finite grid. -/
theorem PenroseBound.grid (h : PenroseBound k r B f) :
    ∃ g : ℕ × ℕ → ℂ, Function.Injective g ∧ (∀ p, g p ∈ penroseSide k) ∧
      ∀ N, GridBound r (10 * B) N (f ∘ g) := by
  obtain ⟨g, hi, hg, he⟩ := exists_penrose_grid k
  refine ⟨g, hi, hg, fun N i _ j _ ↦ ?_⟩
  have step {x y : ℂ} (p : ∃ m ≤ 10, PenroseWalk k m x y) :
      ∃ w : List Letter, w.length ≤ 10 * B ∧ applyWord 5 r w (f x) = f y := by
    obtain ⟨m, hm, hp⟩ := p
    obtain ⟨w, hw, hv⟩ := h.walk hp
    exact ⟨w, hw.trans (Nat.mul_le_mul_right _ hm), hv⟩
  exact ⟨fun _ ↦ step (he i j).1, fun _ ↦ step (he i j).2⟩

/-- An injective code satisfies every positive multiplicity bound. -/
theorem penroseFibers_of_injOn (hf : InjOn f (penroseSide k)) (hJ : 0 < J) :
    PenroseFibers k J f := by
  intro z
  have hs : {x ∈ penroseSide k | f x = z}.Subsingleton :=
    fun _ hx _ hy ↦ hf hx.1 hy.1 (hx.2.trans hy.2.symm)
  exact ⟨hs.finite, ((ncard_le_one_iff hs.finite).mpr (fun hx hy ↦ hs hx hy)).trans hJ⟩

/-- Sampling without repetition preserves the multiplicity bound on every square. -/
theorem PenroseFibers.grid (hf : PenroseFibers k J f) {g : ℕ × ℕ → ℂ}
    (hi : Function.Injective g) (hg : ∀ p, g p ∈ penroseSide k) (N : ℕ) :
    GridFibers J N (f ∘ g) := by
  intro z
  obtain ⟨hfin, hcard⟩ := hf z
  refine (ncard_le_ncard_of_injOn g ?_ hi.injOn hfin).trans hcard
  exact fun p hp ↦ ⟨hg p, hp.2.2⟩

end TDCSG.Five.Label

end

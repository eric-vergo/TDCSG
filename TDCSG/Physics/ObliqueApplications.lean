/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Oblique
public import TDCSG.Physics.RectangleApplications

/-!
# Independent readouts at the disk detectors

A missing corner persists for every independent choice of detector vectors.
On the two endpoints an arbitrarily small overlap on one side already suffices
to lose exact complementary recovery.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TDCSG.Physics.Holography.Oblique

open Rectangle

/-- Independent two-level detector vectors. Their inner product is `t`. -/
def tilted (t : ℂ) : Bool → EuclideanSpace ℂ Bool
  | false => EuclideanSpace.single false 1
  | true => t • EuclideanSpace.single false 1 + EuclideanSpace.single true 1

theorem independent_tilted (t : ℂ) : LinearIndependent ℂ (tilted t) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h
  rw [Fintype.sum_bool] at h
  have h₁ := congrArg (fun z : EuclideanSpace ℂ Bool ↦ z true) h
  have h₀ := congrArg (fun z : EuclideanSpace ℂ Bool ↦ z false) h
  simp [tilted, EuclideanSpace.single] at h₁
  simp [h₁, tilted, EuclideanSpace.single] at h₀
  exact fun i ↦ by cases i <;> assumption

theorem inner_tilted (t : ℂ) : ⟪tilted t false, tilted t true⟫_ℂ = t := by
  rw [tilted, EuclideanSpace.inner_single_left]
  simp [tilted, EuclideanSpace.single]

private theorem separated_zero (S : Bool → Bool → Prop) : Separated S (tilted 0) := by
  rw [separated_iff_inner]
  intro a c b d _ hcd had
  have hn : a ≠ c := fun e ↦ had (e.symm ▸ hcd)
  cases a <;> cases c <;> simp_all [tilted, EuclideanSpace.inner_single_left,
    EuclideanSpace.single]

open Classical in
/-- An isolated pair detects any nonzero overlap on the first side, even with
orthogonal vectors on the second side. -/
theorem isolated_iff (t : ℂ) :
    Complementary (fun a b : Bool ↦ a ≠ b) (tilted t) (tilted 0) ↔ t = 0 := by
  rw [complementary_iff _ _ _ (independent_tilted t) (independent_tilted 0)]
  constructor
  · rintro ⟨-, h, -⟩
    rw [separated_iff_inner] at h
    rw [← inner_tilted t]
    exact h (b := true) (d := false) (by decide) (by decide) (by decide)
  · rintro rfl
    exact ⟨by unfold Rectangular; decide, separated_zero _, separated_zero _⟩

open Classical in
/-- Exact recovery fails for arbitrarily small perturbations of one detector. -/
theorem arbitrarily_small_overlap (ε : ℝ) (hε : 0 < ε) :
    ∃ t, ‖⟪tilted t false, tilted t true⟫_ℂ‖ < ε ∧
      ¬ Complementary (fun a b : Bool ↦ a ≠ b) (tilted t) (tilted 0) := by
  refine ⟨((ε / 2 : ℝ) : ℂ), ?_⟩
  rw [inner_tilted, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε), isolated_iff]
  exact ⟨half_lt_self hε, Complex.ofReal_ne_zero.mpr (half_pos hε).ne'⟩

open Classical in
/-- The two endpoint inputs are an isolated pair across the actual detector cut. -/
theorem endpoints_iff (n : ℕ) {r : ℝ} (hr : 1 < r) (t : ℂ) :
    Complementary (pairSupport ((pair n r ∘ probes r) ∘ ![0, 2])) (tilted t) (tilted 0) ↔
      t = 0 := by
  have e : pairSupport ((pair n r ∘ probes r) ∘ ![0, 2]) = (fun a b : Bool ↦ a ≠ b) := by
    rw [pair_probes n hr]
    funext a b
    apply propext
    cases a <;> cases b <;> unfold pairSupport support <;> decide
  have h := isolated_iff t
  rw [complementary_iff _ _ _ (independent_tilted t) (independent_tilted 0)] at h ⊢
  rw [e]
  exact h

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  (u : Bool → H) (v : Bool → K)

open Classical in
/-- Independent changes of both local alphabets cannot repair a missing corner. -/
theorem detectors_not_complementary (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v)
    (n : ℕ) {r : ℝ} (hr : 1 < r) : ¬ Complementary (pairSupport (pair n r ∘ probes r)) u v :=
  fun h ↦ detectors_not_rectangular n hr ((complementary_iff _ u v hu hv).mp h).1

/-- Arbitrary overlaps inside one full block are harmless under independence. -/
theorem full_complementary (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v) :
    Complementary (fun _ _ ↦ True) u v := by
  rw [complementary_iff _ u v hu hv]
  exact ⟨fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ h ↦ (h trivial).elim,
    fun _ _ _ _ h ↦ (h trivial).elim⟩

end TDCSG.Physics.Holography.Oblique

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinSitesReturn

/-!
# Exact correction of the moving-frame doublet

A site gauge makes all spin transports scalar exactly when closed affine
returns have trivial slope. The decoder uses just the starting and ending
sites. A nontrivial return obstructs even general linear changes of frame.
-/

@[expose] public noncomputable section

open Set Metric Matrix TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.SpinDoublet

variable {n : ℕ} {r : ℝ} {X : Set ℂ} {p : ℂ} {u : ℂ → ℂ}

/-- The lower component of a moving-frame spinor acquires the relative phase. -/
def adjust (a : ℂ) (v : SpinFiber) : SpinFiber := ![v 0, a * v 1]

/-- Fibre transport in the coordinates of `spinLift_apply_affineFrame`. -/
def transport (s : ℂ) (v : SpinFiber) : SpinFiber := diagonal ![s, conj s] *ᵥ v

/-- A site phase convention compatible with every lifted word. -/
def Gauge (n : ℕ) (r : ℝ) (X : Set ℂ) (u : ℂ → ℂ) : Prop :=
  ∀ x ∈ X, ‖u x‖ = 1 ∧
    ∀ G ∈ spinLiftGroup n r, u (G.1 x) = spinLiftPhase G x ^ 2 * u x

/-- Closed action invariance, with the rim included in each disk test. -/
def Invariant (n : ℕ) (r : ℝ) (X : Set ℂ) : Prop :=
  ∀ x ∈ X, orbit n n r r x ⊆ X

variable (hn : n ≠ 0) (hr : 0 < r) {G : Equiv.Perm ℂ × Equiv.Perm SpinBundle}

include hn hr

theorem norm_phase (hG : G ∈ spinLiftGroup n r) (x : ℂ) : ‖spinLiftPhase G x‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (spinLiftPhase_pow hn hr hG x)
    (Nat.mul_ne_zero two_ne_zero hn)

theorem mem_orbit (hG : G ∈ spinLiftGroup n r) (x : ℂ) : G.1 x ∈ orbit n n r r x := by
  simpa using (reachableFrame_spinLift (p := x) hn hr hG).eval_mem_orbit

/-- Even arbitrary invertible linear changes of frame cannot make a nonscalar loop
act as a scalar. -/
theorem no_collision_of_scalar (B : ℂ → SpinFiber ≃ₗ[ℂ] SpinFiber)
    (h : ∀ G ∈ spinLiftGroup n r, G.1 p = p → ∃ a : ℂ, ∀ v,
      B (G.1 p) (transport (spinLiftPhase G p) v) = a • B p v) :
    ¬HasFrameCollision n r p := by
  rw [hasFrameCollision_iff_exists_fixed_spinLiftPhase_sq_ne_one hn hr]
  rintro ⟨G, hG, he, hne⟩
  obtain ⟨a, ha⟩ := h G hG he
  have hv := ha ![1, 1]
  rw [he, ← map_smul, (B p).injective.eq_iff] at hv
  have h₀ : spinLiftPhase G p = a := by
    simpa [transport, mulVec_diagonal] using congrFun hv 0
  have h₁ : conj (spinLiftPhase G p) = a := by
    simpa [transport, mulVec_diagonal] using congrFun hv 1
  apply hne
  rw [sq, show spinLiftPhase G p * spinLiftPhase G p =
    spinLiftPhase G p * conj (spinLiftPhase G p) from congrArg _ (h₀.trans h₁.symm),
    Complex.mul_conj', norm_phase hn hr hG]
  simp

omit hn hr in
private def base (n : ℕ) (r : ℝ) (x : ℂ) : ℂ :=
  (show (orbit n n r r x).Nonempty from ⟨x, mem_orbit_self ..⟩).some

omit hn hr in
private theorem base_mem (x : ℂ) : base n r x ∈ orbit n n r r x :=
  (show (orbit n n r r x).Nonempty from ⟨x, mem_orbit_self ..⟩).some_mem

omit hn hr in
private theorem base_eq {x y : ℂ} (hy : y ∈ orbit n n r r x) : base n r y = base n r x := by
  unfold base
  simp only [orbit_eq_of_mem hy]

private theorem from_base (x : ℂ) :
    ∃ G ∈ spinLiftGroup n r, G.1 (base n r x) = x := by
  have hx : x ∈ orbit n n r r (base n r x) := by
    rw [orbit_eq_of_mem (base_mem x)]
    exact mem_orbit_self ..
  rw [← image_reachableFrames_eq_orbit hn] at hx
  obtain ⟨f, hf, he⟩ := hx
  obtain ⟨G, hG, hg, -⟩ := ReachableFrame.exists_spinLift hf hn hr
  exact ⟨G, hG, hg.trans he⟩

/-- The gauge criterion on a union of orbits, with no regularity imposed on the gauge. -/
theorem exists_gauge_iff (hX : Invariant n r X) :
    (∃ u, Gauge n r X u) ↔ ∀ x ∈ X, ¬HasFrameCollision n r x := by
  constructor
  · rintro ⟨u, hu⟩ x hx
    rw [hasFrameCollision_iff_exists_fixed_spinLiftPhase_sq_ne_one hn hr]
    rintro ⟨G, hG, he, hne⟩
    have h := (hu x hx).2 G hG
    rw [he] at h
    exact hne (mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [(hu x hx).1]; simp))
      (h.symm.trans (one_mul _).symm))
  intro h
  choose F hF he using from_base hn hr
  refine ⟨fun x ↦ spinLiftPhase (F x) (base n r x) ^ 2, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [norm_pow, norm_phase hn hr (hF x), one_pow]
  intro G hG
  have hg := base_eq (mem_orbit hn hr hG x)
  have hi := not_not.mp (h _ (hX x hx (base_mem x)))
  have he' : (F (G.1 x)).1 (base n r x) = G.1 x := hg ▸ he (G.1 x)
  have heq := hi (reachableFrame_spinLift hn hr (hF (G.1 x)))
    (reachableFrame_spinLift hn hr ((spinLiftGroup n r).mul_mem hG (hF x)))
    (by simp [he', he])
  simp only [hg, ← mul_pow]
  simpa only [spinLiftPhase_mul hn hr hG (hF x), he] using congrArg Prod.fst heq

/-- The same correction works at every site and for arbitrary two-component amplitudes.
The site permutation and an overall phase remain. -/
theorem intertwine (hu : Gauge n r X u) (hp : p ∈ X) (hG : G ∈ spinLiftGroup n r)
    (v : SpinFiber) :
    adjust (u (G.1 p)) (transport (spinLiftPhase G p) v) =
      spinLiftPhase G p • adjust (u p) v := by
  have hs : spinLiftPhase G p * conj (spinLiftPhase G p) = 1 := by
    simp [Complex.mul_conj', norm_phase hn hr hG]
  ext i
  fin_cases i <;> simp [adjust, transport, mulVec_diagonal, (hu p hp).2 G hG]
  linear_combination spinLiftPhase G p * u p * v 1 * hs

/-- Starting at a known site, the ratio of the two gauge values decodes the raw
moving-frame output without knowing the word. -/
theorem decode (hu : Gauge n r X u) (hp : p ∈ X) (hG : G ∈ spinLiftGroup n r)
    (v : SpinFiber) :
    adjust (u (G.1 p) * conj (u p)) (transport (spinLiftPhase G p) v) =
      spinLiftPhase G p • v := by
  have hs : spinLiftPhase G p * conj (spinLiftPhase G p) = 1 := by
    simp [Complex.mul_conj', norm_phase hn hr hG]
  rw [(hu p hp).2 G hG, mul_assoc, Complex.mul_conj', (hu p hp).1]
  ext i
  fin_cases i <;> simp [adjust, transport, mulVec_diagonal]
  linear_combination spinLiftPhase G p * v 1 * hs

end TDCSG.SpinDoublet

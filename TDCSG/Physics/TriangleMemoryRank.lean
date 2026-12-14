/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TriangleMemoryKL
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Sharp sector bounds on a collective triangle register

For balanced counts, decompose the strings by fixing the first slot and
Fourier transform the orbit of length three. A single nonzero Fourier
compression bounds the whole code, even if other sectors are occupied.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TriangleMemory

open scoped ComplexConjugate

variable {k : ℕ}

variable {D : ℕ} [NeZero D] {J : Columns k D}

/-- All strings with the prescribed exact counts. -/
abbrev Sector (k : ℕ) (p : Counts) := {x : Config k // occ x = p}

/-- All three letters occur equally often. -/
def Balanced (p : Counts) : Prop := ∀ i j, p i = p j

instance (p : Counts) : Decidable (Balanced p) := by unfold Balanced; infer_instance

/-- The weight of an occupation in the first column. -/
def weight (J : Columns k D) (p : Counts) := gram J 0 (mask p) 0 0

omit [NeZero D] in
theorem gram_sector (J : Columns k D) (s : Site) (p : Counts) (i j : Fin D) :
    gram J s (mask p) i j = ∑ x : Sector k p, conj (J i (rot s x.val)) * J j x.val := by
  simp only [gram, mask, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem weight_ne_iff (J : Columns k D) (p : Counts) :
    weight J p ≠ 0 ↔ ∃ x : Sector k p, J 0 x.val ≠ 0 := by
  simp only [weight, gram_sector, rot_zero, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _),
    Complex.normSq_eq_zero, Finset.mem_univ, forall_const, not_forall]

omit [NeZero D] in
private theorem rank_bound {α : Type} [Fintype α] (A B : Fin D → α → ℂ) (c : ℂ)
    (hc : c ≠ 0) (h : ∀ i j, ∑ x, A i x * B j x = if i = j then c else 0) :
    D ≤ Fintype.card α := by
  have hi : LinearIndependent ℂ B := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have he : (∑ j, f j * (∑ x, A i x * B j x)) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx := congrFun hf x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      simp_rw [mul_left_comm (f _) (A i x), ← Finset.mul_sum, hx, mul_zero]
    simpa [h, mul_ite, hc] using he
  simpa [Module.finrank_pi] using hi.fintype_card_le_finrank

theorem Blocks.rank (h : Blocks J) (x : Config k) (hx : weight J (occ x) ≠ 0) :
    D ≤ Fintype.card (Sector k (occ x)) := by
  refine rank_bound (fun i y ↦ conj (J i y.val)) (fun j y ↦ J j y.val)
    _ hx fun i j ↦ ?_
  simpa [weight, gram_sector] using h x 0 i j

variable [NeZero k]

/-- Representatives of the cyclic orbits when the counts are balanced. -/
abbrev Anchor (k : ℕ) [NeZero k] (p : Counts) :=
  {x : Config k // occ x = p ∧ x 0 = 0}

omit [NeZero k] in
theorem Balanced.rot {p : Counts} (hp : Balanced p) {x : Config k} (hx : occ x = p)
    (s : Site) : occ (rot s x) = p := by
  rw [occ_rot, hx]
  exact funext fun t ↦ hp _ _

/-- Each balanced cyclic orbit meets the anchored strings exactly once. -/
def split {p : Counts} (hp : Balanced p) : Anchor k p × Site ≃ Sector k p where
  toFun y := ⟨rot y.2 y.1.val, hp.rot y.1.property.1 _⟩
  invFun x := (⟨rot (-x.val 0) x.val, hp.rot x.property _, by simp [rot]⟩, x.val 0)
  left_inv := by
    rintro ⟨⟨x, hx, h0⟩, s⟩
    have he : rot s x 0 = s := by simp [rot, h0]
    simp [he, rot_rot]
  right_inv := by intro x; simp [rot_rot]

theorem card_balanced {p : Counts} (hp : Balanced p) :
    Fintype.card (Sector k p) = Fintype.card (Anchor k p) * 3 := by
  simpa [Fintype.card_prod, Site] using (Fintype.card_congr (split (k := k) hp)).symm

open TDCSG.Smoothing in
private theorem some_mode (a b c : ℂ) (ha : a ≠ 0) :
    ∃ r : ℂ, r ^ 3 = 1 ∧ a + r * b + r ^ 2 * c ≠ 0 := by
  let r := phase (1 / 3)
  have hr : r ^ 3 = 1 := by
    unfold r
    rw [← phase_nat_mul, phase_eq_one_iff]
    exact ⟨1, by norm_num⟩
  have hn : r ≠ 1 := by
    intro he
    have h := one_le_abs_of_phase_eq_one (by norm_num : (1 : ℝ) / 3 ≠ 0) he
    norm_num at h
  have hs : 1 + r + r ^ 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hr
  by_contra! hz
  have h₁ := hz 1 (by norm_num)
  have h₂ := hz r hr
  have h₃ := hz (r ^ 2) (by rw [← pow_mul, Nat.mul_comm, pow_mul, hr, one_pow])
  apply ha
  linear_combination (h₁ + h₂ + h₃ - (b + c) * hs - (c * r) * hr) / 3

private def mode (r : ℂ) (a : Site → ℂ) := a 0 + r * a 1 + r ^ 2 * a 2

private theorem mode_factor {r : ℂ} (hr : r ^ 3 = 1) (a b : Site → ℂ) :
    mode r (fun s ↦ ∑ t : Site, a (t + s) * b t) = mode r a * mode (r ^ 2) b := by
  simp only [mode, Fin.sum_univ_three, add_zero, zero_add, show (1 + 1 : Site) = 2 by rfl,
    show (2 + 1 : Site) = 0 by rfl, show (1 + 2 : Site) = 0 by rfl,
    show (2 + 2 : Site) = 1 by rfl]
  rw [show (r ^ 2) ^ 2 = r by rw [← pow_mul]; linear_combination r * hr]
  linear_combination -(a 1 * b 1 + a 2 * b 2 + r * a 2 * b 1) * hr

theorem Blocks.rank_balanced (h : Blocks J) (x : Config k) (hb : Balanced (occ x))
    (hx : weight J (occ x) ≠ 0) : D ≤ Fintype.card (Anchor k (occ x)) := by
  let G (i j : Fin D) (s : Site) := gram J s (mask (occ x)) i j
  obtain ⟨r, hr, hn⟩ := some_mode (G 0 0 0) (G 0 0 1) (G 0 0 2) hx
  refine rank_bound (fun i y ↦ mode r fun t ↦ conj (J i (rot t y.val)))
    (fun j y ↦ mode (r ^ 2) fun t ↦ J j (rot t y.val)) (mode r (G 0 0)) hn fun i j ↦ ?_
  have he (s : Site) : G i j s = ∑ y : Anchor k (occ x), ∑ t : Site,
      conj (J i (rot (t + s) y.val)) * J j (rot t y.val) := by
    rw [show G i j s = _ from gram_sector J s (occ x) i j,
      ← Equiv.sum_comp (split hb), Fintype.sum_prod_type]
    simp [split, rot_rot]
  trans mode r (G i j)
  · simp_rw [← mode_factor hr]
    simp only [mode, he, Finset.mul_sum, Finset.sum_add_distrib]
  · have hh (s : Site) : G i j s = if i = j then G 0 0 s else 0 := h x s i j
    simp only [mode, hh]
    split <;> simp

end TDCSG.Physics.TriangleMemory

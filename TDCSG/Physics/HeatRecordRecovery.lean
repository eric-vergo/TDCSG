/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ChordObserver
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Recovering a squared-distance histogram from Gaussian readings

The sample at the last index is unnecessary. Centering and RMS normalization
already supply the product of the exponential roots.
-/

@[expose] public section

namespace TDCSG.Physics.HeatRecord

open Finset Polynomial Walls.ChordObserver Continuation.MultiplicativeSpectrum

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem newton (f : ι → ℝ) (k : ℕ) :
    k * (univ.val.map f).esymm k = (-1 : ℝ) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k,
        (-1 : ℝ) ^ a.1 * (univ.val.map f).esymm a.1 * ∑ i, f i ^ a.2 := by
  have h := congrArg (MvPolynomial.aeval f : MvPolynomial ι ℝ →ₐ[ℝ] ℝ)
    (MvPolynomial.mul_esymm_eq_sum ι ℝ k)
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] using h

/-- All but the last power sum, together with the product, recover a finite multiset. -/
theorem roots_eq {f g : ι → ℝ} (hp : ∏ i, f i = ∏ i, g i)
    (hs : ∀ k : ℕ, 0 < k → k < Fintype.card ι → ∑ i, f i ^ k = ∑ i, g i ^ k) :
    univ.val.map f = univ.val.map g := by
  have he : ∀ k, (univ.val.map f).esymm k = (univ.val.map g).esymm k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_trichotomy k (Fintype.card ι) with hk | hk | hk
      · by_cases hk₀ : k = 0
        · simp [hk₀]
        apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hk₀)
        rw [newton, newton]
        congr 1
        refine sum_congr rfl fun a ha ↦ ?_
        obtain ⟨ha, hl⟩ := mem_filter.mp ha
        have := mem_antidiagonal.mp ha
        rw [ih _ hl, hs a.2 (by omega) (by omega)]
      · have htop (u : ι → ℝ) :
            (univ.val.map u).esymm (Fintype.card ι) = ∏ i, u i := by
          have h := Multiset.powersetCard_self (univ.val.map u)
          simp only [Multiset.card_map, card_val, card_univ] at h
          simp [Multiset.esymm, h]
        rw [hk, htop, htop, hp]
      · rw [Multiset.esymm_of_card_lt (by simpa using hk),
          Multiset.esymm_of_card_lt (by simpa using hk)]
  rw [← roots_multiset_prod_X_sub_C (univ.val.map f),
    ← roots_multiset_prod_X_sub_C (univ.val.map g), Multiset.prod_X_sub_X_eq_sum_esymm,
    Multiset.prod_X_sub_X_eq_sum_esymm]
  simp only [he, Multiset.card_map]

/-- One copy of every off-diagonal pair, including coincident sites. -/
abbrev Edge (N : ℕ) := {ij : Fin N × Fin N // ij.1 < ij.2}

variable {N : ℕ} {X Y : Fin N → ℂ} {t : ℝ}

/-- Unordered off-diagonal squared distances with multiplicity. -/
def histogram (X : Fin N → ℂ) : Multiset ℝ :=
  univ.val.map fun ij : Edge N ↦ pairDistance X ij

/-- The ordered pair average, including the diagonal. -/
def heat (X : Fin N → ℂ) (t : ℝ) : ℝ :=
  (∑ ij, Real.exp (-t * pairDistance X ij)) / (N : ℝ) ^ 2

private theorem pair_sum {M : Type*} [AddCommMonoid M] (X : Fin N → ℂ) (f : ℝ → M) :
    ∑ ij, f (pairDistance X ij) = N • f 0 + (∑ e : Edge N, f (pairDistance X e)) +
      ∑ e : Edge N, f (pairDistance X e) := by
  let F := fun ij ↦ f (pairDistance X ij)
  let d : Finset (Fin N × Fin N) := univ.diag
  let u : Finset (Fin N × Fin N) := univ.filter fun ij ↦ ij.1 < ij.2
  let v : Finset (Fin N × Fin N) := univ.filter fun ij ↦ ij.2 < ij.1
  have h : univ = d ∪ u ∪ v := by
    ext ⟨i,j⟩
    simp [d, u, v]
    omega
  have hdu : Disjoint d u := by simp [disjoint_left, d, u]
  have hdv : Disjoint (d ∪ u) v := by simp [disjoint_left, d, u, v]; grind
  have hv : ∑ ij ∈ v, F ij = ∑ ij ∈ u, F ij := by
    refine sum_bij' (fun ij _ ↦ ij.swap) (fun ij _ ↦ ij.swap) ?_ ?_ ?_ ?_ ?_
    all_goals simp [u, v, F, pairDistance, dist_comm]
  have hu : ∑ ij ∈ u, F ij = ∑ e : Edge N, F e :=
    sum_subtype u (fun ij ↦ by simp [u]) F
  have hd : ∑ ij ∈ d, F ij = N • f 0 := by
    rw [show d = univ.diag from rfl, sum_diag]
    simp [F, pairDistance]
  change ∑ ij, F ij = _
  rw [h, sum_union hdv, sum_union hdu, hd, hv, hu]

theorem card_edge (N : ℕ) : Fintype.card (Edge N) = N.choose 2 := by
  have h := pair_sum (N := N) (fun _ ↦ 0) (fun _ ↦ (1 : ℕ))
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
    at h
  rw [Nat.choose_two_right, Nat.mul_sub, mul_one]
  omega

theorem sum_of_histogram_eq {M : Type*} [AddCommMonoid M] (h : histogram X = histogram Y)
    (f : ℝ → M) : ∑ ij, f (pairDistance X ij) = ∑ ij, f (pairDistance Y ij) := by
  have hh := congrArg (fun s : Multiset ℝ ↦ (s.map f).sum) h
  simp only [histogram, Multiset.map_map, Function.comp_def] at hh
  rw [pair_sum, pair_sum Y]
  simp only [sum_eq_multiset_sum, hh]

variable [NeZero N]

private theorem edge_sum_eq (hX : Normalized X) :
    ∑ e : Edge N, pairDistance X e = (N : ℝ) ^ 2 := by
  have h := expect_pairDistance hX
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, div_eq_iff (by have := NeZero.pos N; positivity : (N : ℝ) * N ≠ 0)] at h
  have hh := pair_sum X id
  simp only [id, smul_zero, zero_add] at hh
  linarith

private theorem heat_eq_iff (X Y : Fin N → ℂ) (t : ℝ) :
    heat X t = heat Y t ↔ (∑ e : Edge N, Real.exp (-t * pairDistance X e)) =
      ∑ e : Edge N, Real.exp (-t * pairDistance Y e) := by
  rw [heat, heat, div_left_inj₀ (by have := NeZero.pos N; positivity),
    pair_sum X (fun d ↦ Real.exp (-t * d)),
    pair_sum Y (fun d ↦ Real.exp (-t * d))]
  constructor <;> intro h <;> linarith

/-- Positive integer multiples below the pair count suffice, even with repeated distances. -/
theorem recovery (hX : Normalized X) (hY : Normalized Y) (ht : 0 < t) :
    (∀ j : ℕ, 0 < j → j < N.choose 2 → heat X (j * t) = heat Y (j * t)) ↔
      histogram X = histogram Y := by
  refine ⟨fun h ↦ ?_, fun he j _ _ ↦ ?_⟩
  · let f := fun d : ℝ ↦ Real.exp (-t * d)
    have hi : Function.Injective f := fun _ _ he ↦
      mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') (Real.exp_injective he)
    apply Multiset.map_injective hi
    rw [histogram, histogram, Multiset.map_map, Multiset.map_map]
    apply roots_eq
    · simp only [Function.comp_apply, f, ← Real.exp_sum, ← mul_sum, edge_sum_eq hX, edge_sum_eq hY]
    · intro k hk hk'
      rw [card_edge] at hk'
      have he := (heat_eq_iff ..).mp (h k hk hk')
      simp only [Function.comp_apply, f, ← Real.exp_nat_mul, ← mul_assoc, mul_neg]
      exact he
  · unfold heat
    rw [sum_of_histogram_eq he (fun d ↦ Real.exp (-(j * t) * d))]

omit [NeZero N] in
/-- All weighted Chebyshev modes, including the constant mode, factor through the record. -/
theorem reading_eq (h : histogram X = histogram Y) (w : ℝ → ℂ) :
    reading X w = reading Y w := by
  funext k
  unfold reading
  rw [sum_of_histogram_eq h (fun d ↦ w d * chordMode d k)]

/-- The finite arithmetic test can be performed on any reconstruction of the same data. -/
theorem complete_iff_test (hX : Normalized X) (hY : Normalized Y) (ht : 0 < t)
    (h : ∀ j : ℕ, 0 < j → j < N.choose 2 → heat X (j * t) = heat Y (j * t))
    (w : ℝ → ℂ) (hw : w 0 = 0) :
    Complete (reading X w) ↔ reading Y w 1 = 1 ∧
      ∀ m < 2 * (N * (N - 1)), ∀ n < 2 * (N * (N - 1)),
        reading Y w ((m + 1) * (n + 1)) = reading Y w (m + 1) * reading Y w (n + 1) := by
  rw [reading_eq ((recovery hX hY ht).mp h), reading_complete_iff Y w hw]

end

end TDCSG.Physics.HeatRecord

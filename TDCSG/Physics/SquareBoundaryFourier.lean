/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensus

/-!
# Fourier inversion on the signed square

The dominant counters are two scalars and four copies of fifteen
quarter-turn patterns. The remaining eigenvalues have modulus at most four.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

/-- One-slot trace at a diagonal action. -/
def trace (d : diagonal) : ℂ := ∑ s, root (d.val s)

local instance : Fintype diagonal := Fintype.ofFinite _

/-- Full rank, including all nonfree strings, by character orthogonality. -/
theorem fourier {k : ℕ} (B : Erasure) (x : Slots k) (ψ : Frequency B) :
    1024 * ((sector B x ψ).card : ℂ) =
      ∑ d : diagonal, extended B x ψ (-d) * trace d ^ k := by
  classical
  have hpow (d : diagonal) : trace d ^ k = ∑ y : Slots k, character y d.val := by
    simpa [trace, character] using
      (Fintype.prod_sum (fun (_ : Fin k) (s : Site) ↦ root (d.val s)))
  simp_rw [hpow, mul_sum]
  rw [sum_comm, sector, ← sum_boole, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  have he : (∀ d : diagonal, character y d.val = extension B x ψ d) ↔
      phase (occ y) - extended B x ψ = 0 := by
    rw [sub_eq_zero]
    exact ⟨fun h ↦ AddChar.ext _ _ fun d ↦ (phase_occ y d).trans (h d),
      fun h d ↦ by rw [← phase_occ, h]; rfl⟩
  have hc : Fintype.card diagonal = 1024 := Nat.card_eq_fintype_card.symm.trans card_diagonal
  simpa only [AddChar.sub_apply, phase_occ, mul_comm (character y _), he, hc,
    Nat.cast_ofNat, mul_ite, mul_one, mul_zero] using
    (AddChar.sum_eq_ite (phase (occ y) - extended B x ψ)).symm

/-- The two idle letters run over all unordered pairs. -/
def pattern : Fin 15 → Exponents :=
  ![![0, 0, 2, 2, 2, 2],
    ![0, 2, 0, 2, 2, 2],
    ![0, 2, 2, 0, 2, 2],
    ![0, 2, 2, 2, 0, 2],
    ![0, 2, 2, 2, 2, 0],
    ![2, 0, 0, 2, 2, 2],
    ![2, 0, 2, 0, 2, 2],
    ![2, 0, 2, 2, 0, 2],
    ![2, 0, 2, 2, 2, 0],
    ![2, 2, 0, 0, 2, 2],
    ![2, 2, 0, 2, 0, 2],
    ![2, 2, 0, 2, 2, 0],
    ![2, 2, 2, 0, 0, 2],
    ![2, 2, 2, 0, 2, 0],
    ![2, 2, 2, 2, 0, 0]]

theorem pattern_mem (j : Fin 15) : pattern j ∈ diagonal := by
  rw [diagonal_iff]
  revert j
  decide +kernel

/-- The fifteen diagonals with trace two plus four times the imaginary unit. -/
def leading (j : Fin 15) : diagonal := ⟨_, pattern_mem j⟩

/-- The common minus sign. -/
def center : diagonal := ⟨_, (scalar_diagonal 4).mpr (Or.inr rfl)⟩

abbrev Atom := Option (Bool × Fin 15)

def base : Atom → diagonal
  | none => 0
  | some (false, j) => leading j
  | some (true, j) => -leading j

def peak (u : Bool × Atom) : diagonal :=
  if u.1 then base u.2 + center else base u.2

theorem peak_injective : Function.Injective peak := by
  suffices ∀ (s t : Bool) (a b : Atom),
      (peak (s, a)).val = (peak (t, b)).val → (s, a) = (t, b) from
    fun ⟨s, a⟩ ⟨t, b⟩ h ↦ this s t a b (congrArg Subtype.val h)
  decide +kernel

/-- Integer coordinates of the fourth roots on even ticks. -/
def X (a : Fin 8) : ℤ := if a = 0 then 1 else if a = 4 then -1 else 0

def Y (a : Fin 8) : ℤ := if a = 2 then 1 else if a = 6 then -1 else 0

def small (d : Exponents) : Prop := (∑ i, X (d i)) ^ 2 + (∑ i, Y (d i)) ^ 2 ≤ 16

instance (d : Exponents) : Decidable (small d) := by unfold small; infer_instance

private def twice (i : Fin 4) : Fin 8 := ⟨2 * i.val, by omega⟩

private def complete (a b c d e : Fin 4) : Exponents :=
  let f := twice
  ![f a, f b, f c, f d, f e, -(f a + f b + f c + f d + f e)]

set_option maxHeartbeats 2000000 in
-- The kernel tests the 1024 actual diagonals, each against the same 62 candidates.
private theorem exhaustive : ∀ a b c d e : Fin 4, small (complete a b c d e) ∨
    ∃ (s : Bool) (j : Atom), (peak (s, j)).val = complete a b c d e := by
  decide +kernel

private theorem complete_exists (δ : diagonal) : ∃ a b c d e, δ.val = complete a b c d e := by
  obtain ⟨he, hs⟩ := diagonal_conditions δ.property
  have hev : ∀ t : Fin 8, 4 * t = 0 → ∃ j : Fin 4, t = twice j := by
    decide +kernel
  obtain ⟨a, ha⟩ := hev _ (he 0)
  obtain ⟨b, hb⟩ := hev _ (he 1)
  obtain ⟨c, hc⟩ := hev _ (he 2)
  obtain ⟨d, hd⟩ := hev _ (he 3)
  obtain ⟨e, hf⟩ := hev _ (he 4)
  refine ⟨a, b, c, d, e, funext fun i ↦ ?_⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact hf
  · have h : δ.val 0 + (δ.val 1 + (δ.val 2 + (δ.val 3 + (δ.val 4 + (δ.val 5 + 0))))) = 0 := by
      simp only [Site, Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty] at hs
      exact hs
    simp only [ha, hb, hc, hd, hf, add_zero, ← add_assoc] at h
    exact eq_neg_of_add_eq_zero_right h

theorem root_four : root 4 = -1 := by
  rw [show (4 : Fin 8) = 2 + 2 by rfl, root_add, root_two, Complex.I_mul_I]

theorem coordinates (a : Fin 8) (h : 4 * a = 0) :
    (root a).re = X a ∧ (root a).im = Y a := by
  have ha : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 := by revert a; decide +kernel
  rcases ha with rfl | rfl | rfl | rfl <;> norm_num [root_two, root_four, root_six, X, Y]

theorem trace_coordinates (d : diagonal) : (trace d).re = ↑(∑ i, X (d.val i)) ∧
    (trace d).im = ↑(∑ i, Y (d.val i)) := by
  have h (i : Site) := coordinates _ ((diagonal_conditions d.property).1 i)
  simp [trace, Complex.re_sum, Complex.im_sum, fun i ↦ (h i).1, fun i ↦ (h i).2]

theorem trace_le (δ : diagonal) (h : δ ∉ Set.range peak) : ‖trace δ‖ ≤ 4 := by
  obtain ⟨a, b, c, d, e, he⟩ := complete_exists δ
  have hs : small δ.val := by
    rcases exhaustive a b c d e with hs | ⟨s, j, hj⟩
    · rwa [he]
    · exact (h ⟨(s, j), Subtype.ext (hj.trans he.symm)⟩).elim
  have hl : ‖trace δ‖ ^ 2 ≤ (16 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, (trace_coordinates δ).1, (trace_coordinates δ).2,
      ← sq, ← sq]
    unfold small at hs
    exact_mod_cast hs
  nlinarith

/-- The nonreal eigenvalue of largest modulus with positive coordinates. -/
def zeta : ℂ := 2 + 4 * Complex.I

theorem trace_leading (j : Fin 15) : trace (leading j) = zeta := by
  have h : (∑ i, X ((leading j).val i)) = 2 ∧ (∑ i, Y ((leading j).val i)) = 4 := by
    revert j
    decide +kernel
  apply Complex.ext <;> norm_num [zeta, (trace_coordinates _).1, (trace_coordinates _).2, h]

/-- Removing the 62 peaks leaves a uniformly bounded error. -/
theorem remainder {k : ℕ} (B : Erasure) (x : Slots k) (ψ : Frequency B) :
    ‖1024 * ((sector B x ψ).card : ℂ) -
      ∑ u, extended B x ψ (-peak u) * trace (peak u) ^ k‖ ≤ 1024 * (4 : ℝ) ^ k := by
  classical
  let E : (Bool × Atom) ↪ diagonal := ⟨peak, peak_injective⟩
  let T := univ.map E
  let F (d : diagonal) := extended B x ψ (-d) * trace d ^ k
  have he : (∑ d ∈ T, F d) = ∑ u, F (peak u) := sum_map _ E F
  rw [fourier]
  change ‖∑ d, F d - ∑ u, F (peak u)‖ ≤ _
  rw [← he, ← sum_sdiff (subset_univ T), add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ univ \ T, (4 : ℝ) ^ k := by
      refine sum_le_sum fun d hd ↦ ?_
      have hn : d ∉ Set.range peak := by
        rintro ⟨u, rfl⟩
        exact (mem_sdiff.mp hd).2 (mem_map.mpr ⟨u, mem_univ _, rfl⟩)
      have hu : ‖extended B x ψ (-d)‖ = 1 := by
        obtain ⟨r, hr⟩ := phase_bijective.surjective (extended B x ψ)
        rw [← hr]
        exact norm_root _
      unfold F
      rw [norm_mul, hu, one_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (trace_le _ hn) _
    _ ≤ 1024 * (4 : ℝ) ^ k := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
      have hc : Fintype.card diagonal = 1024 := Nat.card_eq_fintype_card.symm.trans card_diagonal
      exact_mod_cast (card_le_univ (univ \ T)).trans_eq hc

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

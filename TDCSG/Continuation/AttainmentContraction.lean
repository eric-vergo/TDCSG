/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AttainmentRecenter
import TDCSG.Continuation.AttainmentWalk
import TDCSG.Continuation.AttainmentLattice
import TDCSG.Supercritical.ContractionAngle

/-!
# Infinite orbits strictly below a common translation radius

Compactness supplies a single smaller radius on a closed ball. The bounded walk
then realizes every sufficiently short integral combination of the shifts at the
origin. Iterating a contracting difference produces infinitely many such points.
-/

public section

open Metric Set TDCSG.Supercritical

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {v : ℂ}

/-- Compact subsets of a strict domain already use a common smaller radius. -/
theorem exists_active_below_of_isCompact {K : Set ℂ} (hK : IsCompact K) (hr : 0 < r)
    {g : ℂ → ℂ} (h : K ⊆ strictDomain n r g) :
    ∃ t < r, ∀ x ∈ K, Active n t g x := by
  let T := Set.Ioo 0 r
  let : Nonempty T := (nonempty_Ioo.mpr hr).to_subtype
  let U (t : T) := strictDomain n t g
  have hsub : K ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨s, hs, ha⟩ := h hx
    obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hr hs)
    exact mem_iUnion.mpr ⟨⟨t, (max_lt_iff.mp ht).1, ht'⟩, s, (max_lt_iff.mp ht).2, ha⟩
  have hmono : Monotone U := by
    rintro a b hab x ⟨s, hs, ha⟩
    exact ⟨s, hs.trans_le hab, ha⟩
  obtain ⟨t, ht⟩ := hK.elim_directed_cover U
    (fun t ↦ isOpen_strictDomain n t.property.1 g) hsub hmono.directed_le
  refine ⟨_, t.property.2, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, ha⟩ := ht hx
  exact ha.mono hs.le

private theorem correction_mem_orbit (hn : 3 ≤ n) (hb : ‖v‖ < 1 / (8 * (n : ℝ) + 8))
    (hs : ∀ i : Fin n, ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      Active n r (fun w ↦ w + Letter.factor n .a ^ (i : ℕ) * v) z)
    {z : ℂ} (hz : Correction n v z) (hsmall : ‖z‖ ≤ ‖v‖) : z ∈ orbit n n r r 0 := by
  let a (i : Fin n) := Letter.factor n .a ^ (i : ℕ) * v
  have ha (i : Fin n) : ‖a i‖ ≤ ‖v‖ := by simp [a, norm_pow, Letter.norm_factor]
  have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * n + 8)).mp hb
  have step (p : ℂ) (hp : p ∈ orbit n n r r 0) (hl : ‖p‖ ≤ ‖v‖ + 2 * n * ‖v‖) (i : Fin n) :
      p + a i ∈ orbit n n r r 0 ∧ p - a i ∈ orbit n n r r 0 := by
    have hm : p ∈ closedBall (0 : ℂ) (1 / 2) := by
      rw [mem_closedBall, dist_zero_right]
      linarith [norm_nonneg v]
    have hm' : p - a i ∈ closedBall (0 : ℂ) (1 / 2) := by
      rw [mem_closedBall, dist_zero_right]
      linarith [norm_sub_le p (a i), ha i, norm_nonneg v]
    rw [← CriticalRadius.orbit_eq_of_mem hp]
    refine ⟨(hs i p hm).mem_orbit, ?_⟩
    have ht : p - a i + a i ∈ orbit n n r r (p - a i) := (hs i _ hm').mem_orbit
    rw [sub_add_cancel] at ht
    rw [CriticalRadius.orbit_eq_of_mem ht]
    exact mem_orbit_self _ _ _ _ _
  obtain ⟨b, he⟩ := hz.exists_coefficients hn
  have he' : (0 : ℂ) + ∑ i, (b i : ℂ) * a i = z := (zero_add _).trans he.symm
  rw [← he']
  exact bounded_lattice_walk (norm_nonneg v) ha (· ∈ orbit n n r r 0) step b 0
    (mem_orbit_self _ _ _ _ _) (by simp) (by rw [he']; exact hsmall)

theorem exists_lt_infinite_orbit_of_translations (hn : n = 5 ∨ 7 ≤ n) (hr : 0 < r)
    (hv : 0 < ‖v‖) (hb : ‖v‖ < 1 / (8 * (n : ℝ) + 8))
    (hs : ∀ k : ℕ, ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      z ∈ strictDomain n r (fun w ↦ w + Letter.factor n .a ^ k * v)) :
    ∃ t < r, (orbit n n t t 0).Infinite := by
  let : NeZero n := ⟨by omega⟩
  choose t ht hshift using fun i : Fin n ↦ exists_active_below_of_isCompact
    (isCompact_closedBall _ _) hr (fun z hz ↦ hs i z hz)
  obtain ⟨i, -, hmax⟩ := Finset.univ.exists_max_image t Finset.univ_nonempty
  refine ⟨t i, ht i, ?_⟩
  obtain ⟨⟨k, hk⟩, hpos, hlt⟩ := contraction_spec hn
  let a := 1 - contraction n
  have hc (m : ℕ) : Correction n v (a ^ m * v) := by
    induction m with
    | zero => simpa using (Correction.step (n := n) (v := v) 0)
    | succ m ih =>
      have h : Correction n v (contraction n * (a ^ m * v)) := by
        rcases hk with he | he
        · rw [he]
          exact ih.rotate k
        · rw [he, neg_mul]
          exact (ih.rotate k).neg
      rw [pow_succ', mul_assoc, show a = 1 - contraction n from rfl, sub_mul, one_mul,
        sub_eq_add_neg]
      exact ih.add h.neg
  have hinj : Function.Injective (fun m : ℕ ↦ a ^ m * v) := by
    intro j k he
    have hnorm := congrArg norm he
    simp only [norm_mul, norm_pow] at hnorm
    exact (pow_right_strictAnti₀ hpos hlt).injective (mul_right_cancel₀ hv.ne' hnorm)
  apply (infinite_range_of_injective hinj).mono
  rintro _ ⟨m, rfl⟩
  refine correction_mem_orbit (by omega) hb
    (fun j z hz ↦ (hshift j z hz).mono (hmax j (Finset.mem_univ _))) (hc m) ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left hv.le (pow_le_one₀ hpos.le hlt.le)

end TDCSG.Continuation

end

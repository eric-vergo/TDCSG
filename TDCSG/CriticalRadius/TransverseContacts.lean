/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Strip
import Mathlib.Analysis.Real.Cardinality

/-!
# Contacts in product phase spaces

In a complex strip with auxiliary real coordinates and the maximum metric, a contact can
occur in either the complex plane or an auxiliary coordinate. A small rescaling of countably
many auxiliary centres lets a phase perturbation avoid all the auxiliary contacts at once.
-/

@[expose] public section

open Metric Set

namespace TDCSG.CriticalRadius

/-- A countable family of real coordinate vectors admits a positive scale factor that
shrinks the width bound below the radius and keeps every coordinate difference unequal to
the diameter. -/
theorem exists_pos_smul_lt_avoiding_coordinate_contacts {X : Type*} [Countable X] {k : ℕ}
    (w : X → Fin k → ℝ) {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t * B < r ∧
      ∀ u v : X, ∀ j, (t • w u) j - (t • w v) j ≠ 2 * r := by
  let d := max B 0 + 1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (le_max_right B 0) zero_lt_one
  let f : X × X × Fin k → ℝ := fun (u, v, j) ↦ 2 * r / (w u j - w v j)
  have hI : ¬ Ioo 0 (r / d) ⊆ range f := by
    intro h
    exact (div_pos hr hd).not_ge
      (Cardinal.Real.Ioo_countable_iff.1 ((countable_range f).mono h))
  obtain ⟨t, ht, htf⟩ := not_subset.1 hI
  refine ⟨t, ht.1, ?_, fun u v j h ↦ htf ?_⟩
  · have hBd : B ≤ d := (le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_left hBd ht.1.le).trans_lt ((lt_div_iff₀ hd).1 ht.2)
  · change t * w u j - t * w v j = 2 * r at h
    rw [← mul_sub] at h
    have hn : w u j - w v j ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at h
      linarith only [hr, h]
    exact ⟨(u, v, j), ((eq_div_iff hn).2 h).symm⟩

/-- With no opposing coordinate contacts, an arbitrarily small perturbation deactivates
all auxiliary contacts at the original phase. -/
theorem exists_nearby_avoiding_coordinate_contacts {V : Type*} {k : ℕ}
    (w : V → Fin k → ℝ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ u v : V, ∀ j, w u j - w v j ≠ 2 * r)
    (x : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ ball x ε, ∀ v, dist x (w v) = r → r < dist y (w v) := by
  classical
  let y (j : Fin k) := x j + if ∃ v, x j - w v j = r then ε / 2 else -(ε / 2)
  refine ⟨y, mem_ball.2 ((dist_pi_lt_iff hε).2 fun j ↦ ?_), fun v hv ↦ ?_⟩
  · simp only [y, Real.dist_eq, add_sub_cancel_left]
    split <;> simp [abs_of_pos (half_pos hε), half_lt_self hε]
  · obtain ⟨j, hj⟩ := ((dist_pi_eq_iff hr).1 hv).1
    refine lt_of_not_ge fun h ↦ ?_
    have hle := (dist_pi_le_iff hr.le).1 h j
    rw [Real.dist_eq, abs_eq hr.le] at hj
    rw [Real.dist_eq] at hle
    rcases hj with hj | hj
    · have hsome : ∃ u, x j - w u j = r := ⟨v, hj⟩
      simp only [y, ite_eq_left hsome] at hle
      linarith only [hle, le_abs_self (x j + ε / 2 - w v j), hj, half_pos hε]
    · have hnone : ¬ ∃ u, x j - w u j = r := by
        rintro ⟨u, hu⟩
        exact hsep v u j (by linarith only [hj, hu])
      simp only [y, ite_eq_right hnone] at hle
      linarith only [hle, neg_le_abs (x j + -(ε / 2) - w v j), hj, half_pos hε]

namespace StripGraph

/-- If no auxiliary coordinate has opposing contacts, failure of contact avoidance yields
three distinct complex centres on a circle, reachable from a common source. -/
theorem exists_three_reachable_physical_contacts {V : Type*} {k : ℕ}
    (G : StripGraph V (ℂ × (Fin k → ℝ))) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ u v : V, ∀ j, (G.center u).2 j - (G.center v).2 j ≠ 2 * r)
    (havoid : ¬ G.CanAvoidContacts r) :
    ∃ (u : V) (p : ℂ) (a b c : V),
      G.Path (fun _ ↦ True) u a ∧ G.Path (fun _ ↦ True) u b ∧ G.Path (fun _ ↦ True) u c ∧
      (G.center a).1 ≠ (G.center b).1 ∧ (G.center a).1 ≠ (G.center c).1 ∧
      (G.center b).1 ≠ (G.center c).1 ∧ dist p (G.center a).1 = r ∧
      dist p (G.center b).1 = r ∧ dist p (G.center c).1 = r := by
  by_contra h
  apply havoid
  intro u x ε hε
  let S := (fun v ↦ (G.center v).1) ''
    {v | G.Path (fun _ ↦ True) u v ∧ dist x.1 (G.center v).1 = r}
  have hS : S ⊆ sphere x.1 r := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_sphere'.2 hv.2
  have hthree : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, hab, hac, hbc⟩
    exact h ⟨u, x.1, a, b, c, ha.1, hb.1, hc.1, hab, hac, hbc, ha.2, hb.2, hc.2⟩
  obtain ⟨p, hp, hp'⟩ := exists_nearby_avoiding_contacts_of_not_exists_three hS hthree hε
  obtain ⟨y, hy, hy'⟩ := exists_nearby_avoiding_coordinate_contacts
    (fun v ↦ (G.center v).2) hr hsep x.2 hε
  refine ⟨(p, y), mem_ball.2 (max_lt_iff.2 ⟨hp, hy⟩), fun v hv hd ↦ ?_⟩
  rw [Prod.dist_eq] at hd ⊢
  rcases max_eq_iff.1 hd with ⟨hd, _⟩ | ⟨hd, _⟩
  · exact lt_max_iff.2 (Or.inl (hp' _ ⟨v, ⟨hv, hd⟩, rfl⟩))
  · exact lt_max_iff.2 (Or.inr (hy' v hd))

end StripGraph

end TDCSG.CriticalRadius

end

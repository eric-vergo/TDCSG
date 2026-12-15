/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FiniteCutBudget
public import TDCSG.Supercritical.FiveExact
public import TDCSG.Continuation.FiveExit
import TDCSG.Continuation.AttainmentExact
import TDCSG.Supercritical.ActiveCore

/-!
# Certificates at and above the fivefold necklace

A sharp lower bound above the universal radius needs only one site. At the
fivefold necklace radius it can require all eight necklace vertices.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Supercritical
open scoped ENNReal

namespace TDCSG.Walls.FiniteCut

/-- Every pair of price `r` has an optimal word and a matching lower certificate
on at most `N` sites, with either endpoint allowed as source. -/
def Certified (n : ℕ) (r : ℝ) (N : ℕ) : Prop :=
  ∀ x y, (disks n).endpoint x y = ENNReal.ofReal r →
    (∃ w, (disks n).run w x = y ∧ (disks n).price w x = r) ∧
    (Within n r x y N ∨ Within n r y x N)

variable {n N : ℕ} {r : ℝ} {x y : ℂ}

theorem Certified.mono {M : ℕ} (h : Certified n r N) (hle : N ≤ M) : Certified n r M := by
  intro a b he
  have aux {u v : ℂ} (hw : Within n r u v N) : Within n r u v M := by
    obtain ⟨K, hK, hk⟩ := hw
    exact ⟨K, hK, hk.trans hle⟩
  exact (h a b he).imp_right (Or.imp aux aux)

theorem within_of_small (hn : n ≠ 0) (hr : 0 < r)
    (he : (disks n).endpoint x y = ENNReal.ofReal r)
    (hf : (strictOrbit n r x).Finite) (hb : (strictOrbit n r x).ncard ≤ N) :
    Within n r x y N :=
  (within_iff hn hr).mpr ⟨(fence_at_endpoint_iff hn hr he).mpr hf, hb⟩

/-- Only pairs in two infinite closed components need a word construction. -/
theorem word_of_infinite_transport (hn : n ≠ 0) (hr : 0 < r)
    (he : (disks n).endpoint x y = ENNReal.ofReal r)
    (h : (orbit n n r r x).Infinite → (orbit n n r r y).Infinite → y ∈ orbit n n r r x) :
    ∃ w, (disks n).run w x = y ∧ (disks n).price w x = r := by
  rw [← mem_orbit_iff_attained hn hr.le he]
  by_contra hy
  obtain ⟨hx, hy'⟩ := infinite_both_of_missed hn ((endpoint_le_iff hn hr.le).mp he.le) hy
  exact hy (h hx hy')

theorem exists_globalWord (he : (disks n).endpoint x y = ENNReal.ofReal r) :
    ∃ w, globalWord n w x = y := by
  obtain ⟨w, h, _⟩ := (disks n).endpoint_lt_iff.mp (he.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨w, by rwa [← run_disks]⟩

private theorem upper_word (h : Admissible n n) (hr : 0 < r)
    (hs : superRadius n n < r ∨ (n = 5 ∧ r = necklaceRadius 5))
    (he : (disks n).endpoint x y = ENNReal.ofReal r) :
    ∃ w, (disks n).run w x = y ∧ (disks n).price w x = r := by
  apply word_of_infinite_transport (by linarith [h.left_le]) hr he
  obtain ⟨w, rfl⟩ := exists_globalWord he
  have aux {z : ℂ} (hz : (orbit n n r r z).Infinite) : z ∈ closedUnion r :=
    activeCore_subset_closedUnion n n r
      (by_contra fun h' ↦ hz (finite_orbit_of_notMem_activeCore h'))
  intro hx hy
  exact (active_of_supercritical_endpoints h hs ⟨w, rfl⟩ (aux hx) (aux hy)).mem_orbit

private theorem singleton_within (hn : n ≠ 0) (hr : 0 < r)
    (he : (disks n).endpoint x y = ENNReal.ofReal r) (hx : x ∉ openUnion r) :
    Within n r x y 1 := by
  apply within_of_small hn hr he <;> rw [strictOrbit_outside_openUnion hn hx]
  · exact finite_singleton _
  · exact (ncard_singleton _).le

/-- Above the universal radius a single endpoint blocks all strictly cheaper words. -/
theorem certified_of_superRadius_lt (h : Admissible n n) (hs : superRadius n n < r) :
    Certified n r 1 := by
  have hn : n ≠ 0 := by linarith [h.left_le]
  have hr : 0 < r := by linarith [two_le_superRadius h]
  intro x y he
  refine ⟨upper_word h hr (.inl hs) he, ?_⟩
  by_cases hx : x ∈ openUnion r
  · right
    apply singleton_within hn hr (((disks n).endpoint_comm _ _).trans he)
    intro hy
    obtain ⟨w, rfl⟩ := exists_globalWord he
    obtain ⟨s, hsr, ha⟩ := strict_of_superRadius_lt h hs ⟨w, rfl⟩ hx hy
    exact he.not_lt ((mem_strictOrbit_iff_endpoint_lt hn hr).mp ⟨s, hsr, ha.mem_orbit⟩)
  · exact .inl (singleton_within hn hr he hx)

local notation "S" => necklaceRadius 5

private theorem necklace_within (he : (disks 5).endpoint x y = ENNReal.ofReal S)
    (hx : ¬ (x ∈ openUnion S ∧ x ∉ fiveNecklace)) : Within 5 S x y 8 := by
  have hr : 0 < S := by linarith [two_lt_necklaceRadius_five]
  apply within_of_small (by decide) hr he
  all_goals
    by_cases h : x ∈ openUnion S
    · have ht : x ∈ fiveNecklace := by_contra fun h' ↦ hx ⟨h, h'⟩
      rw [five_strictOrbit_necklace ht]
      first | exact fiveNecklace_finite | exact fiveNecklace_ncard.le
    · rw [strictOrbit_outside_openUnion (by decide) h]
      simp

private theorem necklace_upper : Certified 5 S 8 := by
  have hr : 0 < S := by linarith [two_lt_necklaceRadius_five]
  intro x y he
  refine ⟨upper_word five_admissible hr (.inr ⟨rfl, rfl⟩) he, ?_⟩
  by_cases hx : x ∈ openUnion S ∧ x ∉ fiveNecklace
  · right
    apply necklace_within (((disks 5).endpoint_comm _ _).trans he)
    intro hy
    obtain ⟨w, rfl⟩ := exists_globalWord he
    obtain ⟨s, hsr, ha⟩ := strict_of_supercritical_endpoints five_admissible (.inr ⟨rfl, rfl⟩)
      ⟨w, rfl⟩ hx.1 hy.1 (fun _ _ ↦ hx.2) (fun _ _ ↦ hy.2)
    exact he.not_lt ((mem_strictOrbit_iff_endpoint_lt (by decide) hr).mp ⟨s, hsr, ha.mem_orbit⟩)
  · exact .inl (necklace_within he hx)

/-- The one-letter exit from the necklace forces all eight sites on its source side.
The target admits no finite barrier at the price. -/
theorem necklace_exit :
    let z := Letter.glob 5 .a fiveContact
    (disks 5).endpoint fiveContact z = ENNReal.ofReal S ∧
      (∀ N, Within 5 S fiveContact z N ↔ 8 ≤ N) ∧ ¬ Fence 5 S z fiveContact := by
  have hr : 0 < S := by linarith [two_lt_necklaceRadius_five]
  refine ⟨endpoint_eq_of_mem (by decide) hr five_exit_radius.2.1.mem_orbit five_exit_not_strict,
    fun N ↦ ?_, fun h ↦ ?_⟩
  · rw [within_iff (by decide) hr, fence_iff (by decide) hr,
      and_iff_left five_exit_not_strict, five_strictOrbit_necklace fiveContact_mem,
      and_iff_right fiveNecklace_finite, fiveNecklace_ncard]
  · have hf := ((fence_iff (by decide) hr).mp h).1
    exact not_closedUnion_subset_orbit hr 5 5 _
      (five_exit_dense.ge.trans (hf.isClosed.closure_subset.trans (strictOrbit_subset_orbit _ _ _)))

theorem certified_five_iff : Certified 5 S N ↔ 8 ≤ N := by
  refine ⟨fun h ↦ ?_, necklace_upper.mono⟩
  rcases (h _ _ necklace_exit.1).2 with hx | ⟨K, hK, _⟩
  · exact (necklace_exit.2.1 _).mp hx
  · exact (necklace_exit.2.2 ⟨K, hK⟩).elim

end TDCSG.Walls.FiniteCut

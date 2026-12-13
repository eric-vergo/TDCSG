/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LagWalk
public import TDCSG.CriticalRadius.SmallDifferenceThreshold
import TDCSG.CriticalRadius.LagBridges
import TDCSG.CriticalRadius.LagTile
import TDCSG.CriticalRadius.PrefixThresholdEquivalence
import TDCSG.CriticalRadius.QuarticReturns

/-!
# The bounded lag threshold

Pasting equal-length tile bridges realizes a switch walk with a uniform lag bound at
every bounded coset radius. Consequently the bounded lag, bounded coset, and small
difference thresholds have the same radii, including at the critical endpoint.
-/

@[expose] public section

open Complex Metric Set
open scoped Pointwise Real

namespace TDCSG.CriticalRadius

/-- The first segment supplies ticks before `L`. The second starts at tick `L`. -/
private def appendSegments {X : Type*} (L : ℕ) (f g : ℕ → X) (i : ℕ) : X :=
  if i < L then f i else g (i - L)

/-- Matching endpoints let two segments share a single copy of their joining state. -/
private theorem appendSegments_spec {X : Type*} {L : ℕ} (hL : 0 < L) {f g : ℕ → X}
    (hmatch : f L = g 0) {P : X → Prop} {R : X → X → Prop}
    (hf : ∀ i, P (f i)) (hg : ∀ i, P (g i))
    (hfstep : ∀ i, R (f i) (f (i + 1))) (hgstep : ∀ i, R (g i) (g (i + 1))) :
    appendSegments L f g 0 = f 0 ∧
      (∀ j, appendSegments L f g (L + j) = g j) ∧
      (∀ i, P (appendSegments L f g i)) ∧
      ∀ i, R (appendSegments L f g i) (appendSegments L f g (i + 1)) := by
  refine ⟨ite_eq_left hL, ?_, ?_, ?_⟩
  · intro j
    simp [appendSegments, show ¬ L + j < L by omega]
  · intro i
    by_cases hi : i < L
    · simpa only [appendSegments, ite_eq_left hi] using hf i
    · simpa only [appendSegments, ite_eq_right hi] using hg (i - L)
  · intro i
    by_cases hi : i < L
    · by_cases hs : i + 1 < L
      · simpa only [appendSegments, ite_eq_left hi, ite_eq_left hs] using hfstep i
      · have heq : i + 1 = L := by omega
        simpa only [appendSegments, ite_eq_left hi, heq, ite_eq_right (Nat.lt_irrefl L),
          Nat.sub_self, hmatch] using hfstep i
    · have hs : ¬ i + 1 < L := by omega
      have hsub : i + 1 - L = i - L + 1 := by omega
      simpa only [appendSegments, ite_eq_right hi, ite_eq_right hs, hsub] using hgstep (i - L)

/-- Pasting successive equal-length segments preserves their step relation. -/
private theorem step_of_pasteSegments {X : Type*} {L : ℕ} (hL : 0 < L)
    {f : ℕ → ℕ → X} {R : X → X → Prop}
    (hmatch : ∀ i, f i L = f (i + 1) 0)
    (hstep : ∀ i j, R (f i j) (f i (j + 1))) (i : ℕ) :
    R (f (i / L) (i % L)) (f ((i + 1) / L) ((i + 1) % L)) := by
  have heq : i + 1 = (i % L + 1) + L * (i / L) := by
    rw [add_right_comm, Nat.mod_add_div]
  have hdiv : (i + 1) / L = (i % L + 1) / L + i / L := by
    conv_lhs => rw [heq, Nat.add_mul_div_left _ _ hL]
  have hmod : (i + 1) % L = (i % L + 1) % L := by
    conv_lhs => rw [heq, Nat.add_mul_mod_self_left]
  rw [hdiv, hmod]
  by_cases hi : i % L + 1 < L
  · simpa only [Nat.div_eq_of_lt hi, zero_add, Nat.mod_eq_of_lt hi] using hstep (i / L) (i % L)
  · have hlast : i % L + 1 = L := by have := Nat.mod_lt i hL; omega
    simpa only [hlast, Nat.div_self hL, Nat.add_comm 1 (i / L), Nat.mod_self, hmatch]
      using hstep (i / L) (i % L)

/-- At order zero the centre differs from the disk label by one fixed constant. -/
private theorem order_ne_zero_of_infinite_switch_walk {n : ℕ} {a c : ℕ → ℂ}
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ CosetWalk.DiskCenter)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    n ≠ 0 := by
  rintro rfl
  apply hinf
  have hconstant (i : ℕ) : a i - c i = a 0 - c 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨m, hm⟩ := hstep i
      simp only [Nat.cast_zero, div_zero, neg_zero, exp_zero, one_pow, one_mul] at hm
      calc
        a (i + 1) - c (i + 1) = a i - c i := by linear_combination hm
        _ = a 0 - c 0 := ih
  have hfinite : CosetWalk.DiskCenter.Finite := (finite_singleton rightCenter).insert leftCenter
  refine (hfinite.image (fun b ↦ (a 0 - c 0) + b)).subset ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨c i, hcenter i, ?_⟩
  change (a 0 - c 0) + c i = a i
  rw [← hconstant i, sub_add_cancel]

/-- Every bounded coset radius admits an infinite-range switch walk with a uniform lag
bound at the same radius. -/
theorem hasBoundedLagWalk_of_mem_boundedCosetRadii {n : ℕ} {r : ℝ}
    (hr : r ∈ boundedCosetRadii n) : HasBoundedLagWalk n r := by
  classical
  obtain ⟨p, a, c, A, H, h, hproper, _, hinf, hcenter, hactive, hstep, hcover⟩ :=
    mem_boundedCosetRadii_iff_exists_injective_switch_walk_with_finite_coset_cover.mp hr
  have hn := order_ne_zero_of_infinite_switch_walk hinf hcenter hstep
  have hcoset (i : ℕ) : ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖(0 : Fin 0 → ℝ)‖ ≤ 0 := by
    obtain ⟨b, hb, hz⟩ := hcover i
    exact ⟨b, hb, ⟨a i - b, hz⟩, by simp [add_sub_cancel], by simp⟩
  obtain ⟨x, v, w, d, F, S, L, hF, ⟨u₀, hu₀⟩, _, hL, ⟨α, β, hα, hβ, hd⟩, hne, hbridge⟩ :=
    exists_uniform_tile_bridges_of_bounded_transverse_walk hn A H h (0 : H →+ (Fin 0 → ℝ)) 0
      (fun M R ↦ (hproper M R).subset fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
      hinf (by simpa only [AddMonoidHom.zero_apply] using hcoset) hcenter hactive hstep
  let z := lagTile v w d α β
  choose g₁ g₂ hg₁ hg₂ hnext hcoords using fun i ↦ exists_lagTile_step hα hβ hd i
  let O : Set ℂ := {0, d, d + -v}
  let E := O + F
  have hE : E.Finite := (((finite_singleton (d + -v)).insert d).insert 0).add hF
  let mark (y : ℂ) (u : S) : ℂ × ℂ := (y + u.1.1, u.1.2)
  let vertex (F' : Set ℂ) (y : ℂ) (u : ℂ × ℂ) : Prop :=
    u.1 - y ∈ F' ∧ u.2 ∈ CosetWalk.DiskCenter ∧ dist x u.1 ≤ r
  let step (u u' : ℂ × ℂ) : Prop :=
    ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (u'.1 - u.1) = u'.2 - u.2
  -- A side correction of zero is a constant segment of the same length.
  have bridge (i : ℕ) {y g : ℂ}
      (hy : y ∈ ({z i, z i + d, z i + d + g₁ i, z (i + 1)} : Set ℂ))
      (hg : g = 0 ∨ g ∈ ({-v, -w, d} : Set ℂ)) (u : S) :
      ∃ (u' : S) (f : ℕ → ℂ × ℂ), f 0 = mark y u ∧ f L = mark (y + g) u' ∧
        (∀ j, vertex F y (f j)) ∧ ∀ j, step (f j) (f (j + 1)) := by
    obtain ⟨s, hs, t, ht, rfl⟩ := hcoords i y hy
    rcases hg with rfl | hg
    · obtain ⟨_, _, f, hf₀, _, hfF, hfc, hfa, _⟩ :=
        hbridge s hs t ht u.1 u.2 d (by simp)
      refine ⟨u, fun _ ↦ mark (s • v + t • w) u, rfl, by rw [add_zero], ?_, ?_⟩
      · intro j
        obtain ⟨b, hb, hb₀⟩ := hfF 0
        have hf : vertex F (s • v + t • w) (f 0) :=
          ⟨by simpa only [hb₀, add_sub_cancel_left] using hb, hfc 0, hfa 0⟩
        simpa only [hf₀, mark] using hf
      · intro j
        exact ⟨0, by simp⟩
    · obtain ⟨u', hu', f, hf₀, hfL, hfF, hfc, hfa, hfs⟩ := hbridge s hs t ht u.1 u.2 g hg
      refine ⟨⟨u', hu'⟩, f, hf₀, hfL, ?_, hfs⟩
      intro j
      obtain ⟨b, hb, hbj⟩ := hfF j
      exact ⟨by simpa only [hbj, add_sub_cancel_left] using hb, hfc j, hfa j⟩
  have transfer {i : ℕ} {y : ℂ} (hy : y - z i ∈ O) {u : ℂ × ℂ} (hu : vertex F y u) :
      vertex E (z i) u := by
    refine ⟨?_, hu.2⟩
    change u.1 - z i ∈ O + F
    rw [show u.1 - z i = (y - z i) + (u.1 - y) by abel]
    exact Set.add_mem_add hy hu.1
  have block (i : ℕ) (u : S) :
      ∃ (u' : S) (f : ℕ → ℂ × ℂ), f 0 = mark (z i) u ∧ f (3 * L) = mark (z (i + 1)) u' ∧
        (∀ j, vertex E (z i) (f j)) ∧ ∀ j, step (f j) (f (j + 1)) := by
    have hg₁' : g₁ i = 0 ∨ g₁ i ∈ ({-v, -w, d} : Set ℂ) := by
      rcases hg₁ i with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    have hg₂' : g₂ i = 0 ∨ g₂ i ∈ ({-v, -w, d} : Set ℂ) := by
      rcases hg₂ i with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    obtain ⟨u₁, f₀, h₀start, h₀end, h₀verts, h₀step⟩ :=
      bridge i (y := z i) (g := d) (by simp) (Or.inr (by simp)) u
    obtain ⟨u₂, f₁, h₁start, h₁end, h₁verts, h₁step⟩ :=
      bridge i (y := z i + d) (by simp) hg₁' u₁
    obtain ⟨u₃, f₂, h₂start, h₂end, h₂verts, h₂step⟩ :=
      bridge i (y := z i + d + g₁ i) (by simp) hg₂' u₂
    have h₀offset : z i - z i ∈ O := by simp [O]
    have h₁offset : z i + d - z i ∈ O := by simp [O]
    have h₂offset : z i + d + g₁ i - z i ∈ O := by
      rw [add_assoc, add_sub_cancel_left]
      rcases hg₁ i with h | h <;> simp [O, h]
    obtain ⟨hfirst₀₁, hlast₀₁, hverts₀₁, hstep₀₁⟩ :=
      appendSegments_spec hL (h₀end.trans h₁start.symm)
        (fun j ↦ transfer h₀offset (h₀verts j)) (fun j ↦ transfer h₁offset (h₁verts j))
        h₀step h₁step
    obtain ⟨hfirst, hlast, hverts, hstep⟩ :=
      appendSegments_spec (L := L + L) (by omega) ((hlast₀₁ L).trans (h₁end.trans h₂start.symm))
        hverts₀₁ (fun j ↦ transfer h₂offset (h₂verts j)) hstep₀₁ h₂step
    refine ⟨u₃, appendSegments (L + L) (appendSegments L f₀ f₁) f₂,
      hfirst.trans (hfirst₀₁.trans h₀start), ?_, hverts, hstep⟩
    have hend : z (i + 1) = z i + d + g₁ i + g₂ i := hnext i
    rw [show 3 * L = L + L + L by omega, hend]
    exact (hlast L).trans h₂end
  choose next f hfirst hlast hverts hsteps using block
  let source (i : ℕ) : S := Nat.rec ⟨u₀, hu₀⟩ (fun j u ↦ next j u) i
  let segment (i : ℕ) := f i (source i)
  let K := 3 * L
  have hK : 0 < K := by omega
  let walk (i : ℕ) := segment (i / K) (i % K)
  have hmatch (i : ℕ) : segment i K = segment (i + 1) 0 :=
    (hlast i (source i)).trans (hfirst (i + 1) (source (i + 1))).symm
  have hwalk (i : ℕ) : vertex E (z (i / K)) (walk i) := hverts _ _ _
  have hlag : HasBoundedLagDisplacements z := ⟨4, lagDisplacements_lagTile v w d α β⟩
  obtain ⟨hinf', hlag'⟩ := infinite_range_and_hasBoundedLagDisplacements_of_block_offsets
    hK hE (lagTile_injective hne) hlag (fun i ↦ (hwalk i).1)
  exact ⟨x, (fun i ↦ (walk i).1), (fun i ↦ (walk i).2), hinf',
    (fun i ↦ (hwalk i).2.1), (fun i ↦ (hwalk i).2.2),
    (fun i ↦ step_of_pasteSegments hK hmatch (fun j ↦ hsteps j (source j)) i), hlag'⟩

/-- The bounded lag criterion and bounded coset prefixes characterize the same radii. -/
theorem hasBoundedLagWalk_iff_mem_boundedCosetRadii {n : ℕ} {r : ℝ} :
    HasBoundedLagWalk n r ↔ r ∈ boundedCosetRadii n := by
  refine ⟨?_, hasBoundedLagWalk_of_mem_boundedCosetRadii⟩
  rintro ⟨p, a, c, hinf, hcenter, hactive, hstep, hbound⟩
  exact mem_boundedCosetRadii_of_hasBoundedLagWalk
    (order_ne_zero_of_infinite_switch_walk hinf hcenter hstep)
    ⟨p, a, c, hinf, hcenter, hactive, hstep, hbound⟩

/-- The critical radius admits a bounded lag walk exactly when the small difference
threshold is attained. -/
theorem hasBoundedLagWalk_criticalRadius_iff_mem_smallDifferenceRadii (n : ℕ) :
    HasBoundedLagWalk n (criticalRadius n) ↔ criticalRadius n ∈ smallDifferenceRadii n := by
  rw [smallDifferenceRadii_eq_boundedCosetRadii, hasBoundedLagWalk_iff_mem_boundedCosetRadii]

/-- For an order with infinite radii, every strictly supercritical radius admits an
infinite-range switch walk with a uniform lag bound. -/
theorem hasBoundedLagWalk_of_criticalRadius_lt {n : ℕ} {r : ℝ}
    (hn : (infiniteRadii n).Nonempty) (hr : criticalRadius n < r) : HasBoundedLagWalk n r := by
  exact hasBoundedLagWalk_of_mem_boundedCosetRadii
    (Ioi_criticalRadius_subset_boundedCosetRadii hn hr)

/-- For the four quartic orders, bounded lag walks exist precisely at the radii with an
infinite group. -/
theorem hasBoundedLagWalk_iff_mem_infiniteRadii_of_quartic_order {n : ℕ} {r : ℝ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    HasBoundedLagWalk n r ↔ r ∈ infiniteRadii n := by
  rw [hasBoundedLagWalk_iff_mem_boundedCosetRadii, boundedCosetRadii_eq_infiniteRadii hn]

/-- At each quartic order, some switch walk at the critical radius has infinite range
and a uniform lag bound. -/
theorem hasBoundedLagWalk_criticalRadius_of_quartic_order {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    HasBoundedLagWalk n (criticalRadius n) := by
  exact hasBoundedLagWalk_of_mem_boundedCosetRadii
    (criticalRadius_mem_boundedCosetRadii_and_smallDifferenceRadii hn).1

end TDCSG.CriticalRadius

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.OrbitSphere
public import TDCSG.Family.FrameChain
import TDCSG.CriticalRadius.ChainEquivalence
import TDCSG.CriticalRadius.MinimalStrict
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord
import TDCSG.Supercritical.OverlapReplay

/-!
# Centres of legal rotations

An affine word fixing a point need only be legal at that point. Its rotation
factor survives conjugation by any path in the orbit. At an infinite critical
seed a persistent chain loop of a nonidentity factor is equivalent to limits
of exact centres of that factor at every larger radius.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.RotationCentres

open Set Metric Family Supercritical

/-- Fixed points of active closed-disk words with the prescribed linear factor.
The identity factor admits the empty word everywhere. -/
def sites (n : ℕ) (r : ℝ) (u : ℂ) : Set ℂ := {p | p ∈ frameEndpoints n r p u}

variable {n : ℕ} {r s ε : ℝ} {p q u v : ℂ}

/-- All the prefix tests persist under enlargement. -/
theorem mono (hrs : r ≤ s) : sites n r u ⊆ sites n s u := by
  rintro _ ⟨w, hw, he⟩
  exact ⟨w, hw.mono hrs, he⟩

theorem pow_eq_one (hn : n ≠ 0) (hp : p ∈ sites n r u) : u ^ n = 1 :=
  pow_eq_one_of_mem_frameEndpoints hn hp

/-- Composition in chronological order, with the second factor on the left. -/
private theorem comp {x : ℂ} (hq : q ∈ frameEndpoints n r p u)
    (hx : x ∈ frameEndpoints n r q v) : x ∈ frameEndpoints n r p (v * u) := by
  obtain ⟨w, hw, he⟩ := hq
  obtain ⟨t, ht, hf⟩ := hx
  refine ⟨w ++ t, (wordValid_append_iff _ _ _).mpr ⟨hw, by simpa [he] using ht⟩, fun z ↦ ?_⟩
  rw [globalWord_append, hf, he, add_sub_cancel_right, mul_assoc]

/-- Powers of a legal return stay legal at the same centre. -/
theorem pow (hp : p ∈ sites n r u) (k : ℕ) : p ∈ sites n r (u ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact mem_frameEndpoints_self _ _ _
  | succ k ih => rw [pow_succ]; exact comp hp ih

/-- At prime order any nonidentity root generates the same set of centres. -/
theorem sites_eq_of_prime (hn : n.Prime) (hu : u ^ n = 1) (hu' : u ≠ 1)
    (hv : v ^ n = 1) (hv' : v ≠ 1) : sites n r u = sites n r v := by
  classical
  have : NeZero n := ⟨hn.ne_zero⟩
  have incl {u v : ℂ} (ha : u ^ n = 1) (hb : u ≠ 1) (hc : v ^ n = 1) :
      sites n r u ⊆ sites n r v := by
    have h := isPrimitiveRoot_of_mem_nthRootsFinset hn
      ((Polynomial.mem_nthRootsFinset hn.pos _).mpr ha) hb
    obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one hc
    exact fun _ hp ↦ pow hp i
  exact Subset.antisymm (incl hu hu' hv) (incl hv hv' hu)

/-- Conjugating by a valid path preserves the linear factor and moves the centre. -/
theorem orbit_subset (hn : n ≠ 0) (hp : p ∈ sites n r u) : orbit n n r r p ⊆ sites n r u := by
  rw [← image_reachableFrames_eq_orbit hn]
  rintro q ⟨⟨v, b⟩, hf, rfl⟩
  have hq : v * p + b ∈ frameEndpoints n r p v :=
    (mem_frameEndpoints_iff_reachableFrame hn).mpr (by rwa [add_sub_cancel_left])
  have hv := norm_ne_zero_iff.mp ((Complex.norm_eq_one_of_pow_eq_one
    (pow_eq_one_of_mem_frameEndpoints hn hq) hn).trans_ne one_ne_zero)
  have h := comp (comp (mem_frameEndpoints_symm hn hq) hp) hq
  rwa [mul_left_comm, mul_inv_cancel₀ hv, mul_one] at h

/-- The translation coefficient divided by the defect of the factor gives the centre. -/
theorem mem_field (hn : n ≠ 0) (hu : u ≠ 1) (hp : p ∈ sites n r u) :
    p ∈ cyclotomicField n := by
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp
    (show p ∈ frameEndpoints n r p u from hp)
  have he : (p - u * p) / (1 - u) = p :=
    (div_eq_iff (sub_ne_zero.mpr hu.symm)).mpr (by ring)
  exact he ▸ (cyclotomicField n).div_mem hf.mem_cyclotomicField_snd
    (sub_mem (one_mem _) hf.mem_cyclotomicField_fst)

/-- Every centre of a nonidentity legal rotation is algebraic. -/
theorem algebraic (hn : n ≠ 0) (hu : u ≠ 1) (hp : p ∈ sites n r u) : IsAlgebraic ℚ p :=
  isAlgebraic_of_mem_cyclotomicField (mem_field hn hu hp)

/-- A nontrivial return has a first letter and must start inside one of the disks. -/
theorem subset_disks (hu : u ≠ 1) :
    sites n r u ⊆ closedBall leftCenter r ∪ closedBall rightCenter r := by
  rintro x ⟨w, hw, he⟩
  cases w with
  | nil =>
    have h : x + 1 = u + x := by simpa [globalWord] using he (x + 1)
    exact (hu (by linear_combination -h)).elim
  | cons l w =>
    have hm : x ∈ closedBall l.center r := hw.1
    cases l
    · exact Or.inl hm
    · exact Or.inl hm
    · exact Or.inr hm
    · exact Or.inr hm

/-- Infinitely many centres of one nontrivial factor give arbitrarily close pairs. -/
theorem close_pair (hu : u ≠ 1) (h : (sites n r u).Infinite) (hε : 0 < ε) :
    ∃ p ∈ sites n r u, ∃ q ∈ sites n r u, p ≠ q ∧ dist p q < ε := by
  by_contra! hsep
  have hc := (isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)
  obtain ⟨T, hT, hcov⟩ := totallyBounded_iff.mp hc.totallyBounded (ε / 2) (half_pos hε)
  have hf (c : ℂ) (_ : c ∈ T) : (sites n r u ∩ ball c (ε / 2)).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hne
    exact (hsep x hx.1 y hy.1 hne).not_gt
      ((dist_triangle_right x y c).trans_lt (by linarith [mem_ball.mp hx.2, mem_ball.mp hy.2]))
  apply h
  apply (hT.biUnion hf).subset
  intro x hx
  obtain ⟨c, hc, hx'⟩ := mem_iUnion₂.mp (hcov (subset_disks hu hx))
  exact mem_iUnion₂.mpr ⟨c, hc, hx, hx'⟩

/-- Correct a near return to an exact rotation centre, moving the seed and
enlarging the radius by the same amount. -/
theorem centre_of_endpoint (hu : u ≠ 1) (hq : q ∈ frameEndpoints n r p u) :
    ∃ x ∈ sites n (r + dist p q / ‖1 - u‖) u, dist p x = dist p q / ‖1 - u‖ := by
  obtain ⟨w, hw, he⟩ := hq
  let d := (q - p) / (1 - u)
  have hd : ‖d‖ = dist p q / ‖1 - u‖ := by rw [dist_comm, dist_eq_norm, norm_div]
  have hv := wordValid_add (v := d) hw
  rw [hd] at hv
  refine ⟨p + d, ⟨w, hv, fun z ↦ ?_⟩, ?_⟩
  · rw [he]
    have h : (1 - u) * d = q - p := mul_div_cancel₀ _ (sub_ne_zero.mpr hu.symm)
    linear_combination -h
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hd]

/-- Replay a fixing word at a displaced seed. -/
theorem replay (hq : q ∈ sites n r u) (h : dist p q ≤ s - r) :
    u * (p - q) + q ∈ frameEndpoints n s p u := by
  obtain ⟨w, hw, he⟩ := hq
  have hv := wordValid_add (v := p - q) hw
  rw [add_sub_cancel, ← dist_eq_norm] at hv
  refine ⟨w, hv.mono (by linarith), fun z ↦ ?_⟩
  rw [he]
  ring

/-- The difference of two rotations with the same factor, in seed coordinates. -/
theorem frameShift (hn : n ≠ 0) (hp : p ∈ sites n r u) (hq : q ∈ sites n r u) :
    FrameShift n (r + dist p q) p ((1 - u) * (q - p) / u) := by
  have hp' : p ∈ frameEndpoints n (r + dist p q) p u :=
    mono (le_add_of_nonneg_right dist_nonneg) hp
  have hq' := replay (p := p) (s := r + dist p q) hq (by linarith)
  convert frameShift_of_mem_frameEndpoints hn hp' hq' using 1
  ring

/-- With arbitrary radius slack, near returns and nearby exact centres are equivalent. -/
theorem closure_iff (hu : u ≠ 1) :
    (∀ s > r, p ∈ closure (frameEndpoints n s p u)) ↔
      ∀ s > r, p ∈ closure (sites n s u) := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
  constructor
  · intro h s hs
    obtain ⟨t, ht, ht'⟩ := exists_between hs
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.mp (h t ht) _
      (mul_pos (lt_min hε (sub_pos.mpr ht')) hn)
    obtain ⟨x, hx, he⟩ := centre_of_endpoint hu hq
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ((div_lt_iff₀ hn).mpr hd)
    exact ⟨x, mono (by linarith) hx, he.trans_lt h₁⟩
  · intro h s hs
    obtain ⟨t, ht, ht'⟩ := exists_between hs
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.mp (h t ht) _
      (lt_min (div_pos hε hn) (sub_pos.mpr ht'))
    refine ⟨_, replay hq (lt_min_iff.mp hd).2.le, ?_⟩
    rw [dist_eq_norm, show p - (u * (p - q) + q) = (p - q) * (1 - u) by ring,
      norm_mul, ← dist_eq_norm]
    exact (lt_div_iff₀ hn).mp (lt_min_iff.mp hd).1

/-- At an infinite critical seed, exact centres in every enlargement detect
arbitrarily fine chain loops of the same prescribed factor. -/
theorem chain_iff (hu : u ≠ 1)
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) :
    (∀ ε > 0, FrameChain n (criticalRadius n) ε p p u) ↔
      ∀ s > criticalRadius n, p ∈ closure (sites n s u) :=
  (forall_gt_mem_closure_frameEndpoints_iff_forall_pos_frameChain hp hp).symm.trans (closure_iff hu)

/-- Persistent loops give exact centres with infinite orbits as close as desired
to the critical seed. The centre and its orbit use the same enlarged radius. -/
theorem near_infinite (hu : u ≠ 1)
    (h : ∀ ε > 0, FrameChain n (criticalRadius n) ε p p u)
    (hs : criticalRadius n < s) (hε : 0 < ε) :
    ∃ q ∈ sites n s u, dist p q < ε ∧ (orbit n n s s q).Infinite := by
  have hp := (h 1 one_pos).infinite_left
  have hn := Nat.pos_of_ne_zero (order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩)
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.mp ((chain_iff hu hp).mp h s hs) _
    (lt_min hε (sub_pos.mpr hs))
  exact ⟨q, hq, (lt_min_iff.mp hd).1, infinite_orbit_of_dist_le_radius_sub hn hn
    (by rw [dist_comm]; exact (lt_min_iff.mp hd).2.le) hp⟩

/-- A single seed supports the loop at every scale exactly when every enlargement
allows an exact centre of that factor with an infinite orbit. -/
theorem exists_chain_iff (hu : u ≠ 1) :
    (∃ p, ∀ ε > 0, FrameChain n (criticalRadius n) ε p p u) ↔
      ∀ s > criticalRadius n, ∃ p ∈ sites n s u, (orbit n n s s p).Infinite := by
  constructor
  · rintro ⟨p, h⟩ s hs
    obtain ⟨q, hq, -, hi⟩ := near_infinite hu h hs one_pos
    exact ⟨q, hq, hi⟩
  intro h
  let I := Ioi (criticalRadius n)
  let A (s : I) := closure (sites n s u) ∩ {x | (orbit n n s s x).Infinite}
  have hc (s : I) : IsCompact (A s) :=
    (isCompact_setOf_infinite_orbit n s).inter_left isClosed_closure
  have hm {s t : I} (hst : s ≤ t) : A s ⊆ A t :=
    fun x hx ↦ ⟨closure_mono (mono hst) hx.1,
      Set.Infinite.mono (orbit_mono n n hst hst x) hx.2⟩
  have hne (s : I) : (A s).Nonempty := by
    obtain ⟨p, hp, hi⟩ := h s s.2
    exact ⟨p, subset_closure hp, hi⟩
  have : Nonempty I := ⟨_, lt_add_one _⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
    (fun a b ↦ ⟨min a b, hm (min_le_left _ _), hm (min_le_right _ _)⟩)
    hne hc (fun s ↦ (hc s).isClosed)
  have hi (s : ℝ) (hs : criticalRadius n < s) : (orbit n n s s p).Infinite :=
    (mem_iInter.mp hp ⟨s, hs⟩).2
  have hcrit : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite := by
    by_contra! hf
    obtain ⟨δ, hδ, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hf
    exact hi _ (lt_add_of_pos_right _ hδ)
      (finite_of_encard_le_coe (hN p (mem_ball_self hδ) _ le_rfl))
  exact ⟨p, (chain_iff hu hcrit).mpr fun s hs ↦ (mem_iInter.mp hp ⟨s, hs⟩).1⟩

end TDCSG.CriticalRadius.RotationCentres

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PreferredSwitch
public import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.CriticalRadius.DisjointLimits
import TDCSG.CriticalRadius.FrameCollision
import TDCSG.CriticalRadius.MandatoryDetours
import TDCSG.CriticalRadius.SyncReach

/-!
# Strict physical orbits of switch rays with boundary contact

At a transcendental radius, a boundary contact makes evaluation on reachable frames
injective from any state of the ray. A strict physical orbit connection between two
strict states therefore uses their translation frame and lifts to a strict switch path.
-/

@[expose] public section

open Metric Relation Set

namespace TDCSG.CriticalRadius

/-- On a switch ray with a boundary contact at a transcendental radius, two strict states
whose evaluations lie in a common strict orbit are connected by strict switches. -/
theorem IsSwitchRay.reachable_strict_of_mem_strictOrbit {n : ℕ} {r : ℝ} {p : ℂ}
    {a c : ℕ → ℂ} (h : IsSwitchRay n r p a c) (hr : ¬ IsAlgebraic ℚ r) {b i j : ℕ}
    (hb : dist p (a b) = r) (hi : dist p (a i) < r) (hj : dist p (a j) < r)
    (hmem : c j + (p - a j) ∈ strictOrbit n r (c i + (p - a i))) :
    ReflTransGen (SwitchWalk.restrictedAdj n r p (ball p r)) (a i, c i) (a j, c j) := by
  let E (t : ℕ) := c t + (p - a t)
  have hb' : E b ∈ diskBoundary r := mem_diskBoundary_iff.mpr ⟨c b, h.center b, by
    simpa only [E, mem_sphere, dist_eq_norm, add_sub_cancel_left] using hb⟩
  have hi' : ¬ IsAlgebraic ℚ (E i) := by
    intro halg
    have hd : IsAlgebraic ℚ (E b - E i) :=
      (h.reachable_between_branches h.order_ne_zero h rfl i b).isAlgebraic_snd h.order_ne_zero
    exact not_isAlgebraic_of_mem_diskBoundary hr hb' (by simpa using halg.add hd)
  have hinj : (reachableFrames n r (E i)).InjOn (fun f ↦ f.1 * E i + f.2) := by
    by_contra hcollision
    exact hi' (isAlgebraic_of_mem_cyclotomicField
      (show HasFrameCollision n r (E i) from hcollision).mem_cyclotomicField)
  obtain ⟨s, hs, hmem⟩ := hmem
  let t := max s (max (dist p (a i)) (dist p (a j)))
  have ht : t < r := max_lt hs (max_lt hi hj)
  have hmem' : E j ∈ orbit n n t t (E i) :=
    orbit_mono n n (le_max_left _ _) (le_max_left _ _) (E i) hmem
  rw [← image_reachableFrames_eq_orbit h.order_ne_zero] at hmem'
  obtain ⟨f, hf, he⟩ := hmem'
  have hf' : ReachableFrame n t (E i) f := hf
  have htrans := h.reachable_between_branches h.order_ne_zero h rfl i j
  have heq : f = (1, E j - E i) := hinj (hf'.mono ht.le) htrans (by simpa using he)
  have hpath := detour_reach_of_reachableFrame (a := a) (U := ∅) (h.center i) (h.center j)
    ((le_max_left _ _).trans (le_max_right s _))
    ((le_max_right _ _).trans (le_max_right s _)) (heq ▸ hf')
  apply ReflTransGen.mono _ _ _ hpath
  intro u v huv
  have hallowed {z : ℂ × ℂ} (hz : detourVertex p t a ∅ z) :
      z.1 ∈ ball p r ∧ dist p z.1 ≤ r ∧ z.2 ∈ CosetWalk.DiskCenter := by
    have hd : dist p z.1 ≤ t := hz.2.resolve_right fun hbad ↦ hbad.2
    have hlt := hd.trans_lt ht
    exact ⟨mem_ball.2 ((dist_comm _ _).trans_lt hlt), hlt.le, hz.1⟩
  exact ⟨hallowed huv.1, hallowed huv.2.1, huv.2.2⟩

/-- The strict switch separation of two tails through a boundary state also separates
their strict physical orbits at a transcendental radius. -/
theorem disjoint_strict_orbits_of_separated_switch_tails {n : ℕ} {r : ℝ} {p : ℂ}
    {x : ℤ → ℂ × ℂ} (hr : ¬ IsAlgebraic ℚ r)
    (hray : ∀ t : ℤ, IsSwitchRay n r p (fun u ↦ (x (t + u)).1) (fun u ↦ (x (t + u)).2))
    (hb : dist p (x 0).1 = r) {i j : ℤ} (hi₀ : i ≤ 0) (hij : i ≤ j)
    (hi : dist p (x i).1 < r) (hj : dist p (x j).1 < r)
    (hsep : ¬ ReflTransGen (SwitchWalk.restrictedAdj n r p (ball p r)) (x i) (x j)) :
    Disjoint (strictOrbit n r ((x i).2 + (p - (x i).1)))
      (strictOrbit n r ((x j).2 + (p - (x j).1))) := by
  apply strictOrbit_disjoint_of_notMem
  intro hmem
  have hroot : i + ((-i).toNat : ℤ) = 0 := by omega
  have hend : i + ((j - i).toNat : ℤ) = j := by omega
  have hreach := (hray i).reachable_strict_of_mem_strictOrbit hr
    (b := (-i).toNat) (i := 0) (j := (j - i).toNat)
    (by simpa only [hroot] using hb)
    (by simpa only [Nat.cast_zero, add_zero] using hi)
    (by simpa only [hend] using hj)
    (by simpa only [Nat.cast_zero, add_zero, hend] using hmem)
  apply hsep
  simpa only [Nat.cast_zero, add_zero, hend, Prod.mk.eta] using hreach

end TDCSG.CriticalRadius

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PreferredSwitch
public import TDCSG.CriticalRadius.RayFork
import TDCSG.CriticalRadius.SyncReach

/-!
# Strict paths across limiting cut windows

A finite path of strict switches in a limiting window can be translated to the corresponding
perturbed phase and radius. As a result, recurrently opposite cut membership at two indices
rules out strict reachability between their limiting states.
-/

@[expose] public section

open Filter Metric Relation Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}

/-- In a fixed pair of window coordinates, a sufficiently late window agrees with the limit
up to a common translation of the pulled-back centres. -/
private theorem IsSwitchRay.eventually_translate_window (h : IsSwitchRay n r p a c)
    {x : ℤ → ℂ × ℂ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hx : Tendsto (window a c ∘ k) atTop (𝓝 x)) (i j : ℤ) :
    ∀ᶠ l in atTop, ∃ v : ℂ, ∀ t : ℤ, t = i ∨ t = j →
      window a c (k l) t = ((x t).1 + v, (x t).2) := by
  let b := min i j
  let m := (max i j - b).toNat
  let y (t : ℕ) := x (b + t)
  obtain ⟨U, hU, hy, hmatch⟩ := h.exists_block_neighbourhood h.order_ne_zero y m one_pos
  have hshift : Tendsto (fun l (t : ℕ) ↦ window a c (k l) (b + t)) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun t ↦ tendsto_pi_nhds.mp hx (b + t)
  filter_upwards [hshift.eventually (hU.mem_nhds hy), hk.eventually_ge_atTop b.natAbs]
    with l hl hl'
  have hindex (t : ℕ) : ((k l : ℤ) + b).toNat + t = ((k l : ℤ) + (b + t)).toNat := by
    omega
  have hU' : switchRayShift a c ((k l : ℤ) + b).toNat ∈ U := by
    have heq : switchRayShift a c ((k l : ℤ) + b).toNat =
        fun t : ℕ ↦ window a c (k l) (b + t) := by
      funext t
      simp only [switchRayShift, window, hindex]
    exact heq ▸ hl
  obtain ⟨v, -, hv⟩ := hmatch _ hU'
  refine ⟨v, fun t ht ↦ ?_⟩
  have hbt : b ≤ t := ht.elim (· ▸ min_le_left _ _) (· ▸ min_le_right _ _)
  have htm : t ≤ max i j := ht.elim (· ▸ le_max_left _ _) (· ▸ le_max_right _ _)
  have htm' : (t - b).toNat ≤ m := Int.toNat_le_toNat (sub_le_sub_right htm _)
  have heq : b + ((t - b).toNat : ℤ) = t := by omega
  obtain ⟨ha, hc⟩ := hv _ htm'
  simp only [y, heq, hindex] at ha hc
  exact Prod.ext ha hc

/-- Opposite cut membership arbitrarily far along a converging sequence of perturbed windows
prevents a strict path from the first limiting state to the second. -/
theorem IsSwitchRay.not_reachable_of_cut_window (h : IsSwitchRay n r p a c)
    {x : ℤ → ℂ × ℂ} {k : ℕ → ℕ} {q : ℕ → ℂ} {s : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hq : Tendsto q atTop (𝓝 p)) (hs : Tendsto s atTop (𝓝 r))
    (hx : Tendsto (window a c ∘ k) atTop (𝓝 x)) {i j : ℤ}
    (hcut : ∃ᶠ l in atTop, cutMember n (s l) (q l) a c ((k l : ℤ) + i).toNat ∧
      ¬ cutMember n (s l) (q l) a c ((k l : ℤ) + j).toNat) :
    ¬ ReflTransGen (SwitchWalk.restrictedAdj n r p (ball p r)) (x i) (x j) := by
  intro hreach
  let v (l : ℕ) := (window a c (k l) i).1 - (x i).1
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [v, Function.comp_apply, sub_self] using
      (tendsto_pi_nhds.mp hx i).fst_nhds.sub_const (x i).1
  let P (z : ℂ × ℂ) (l : ℕ) : Prop :=
    dist (q l) (z.1 + v l) ≤ s l ∧
      z.2 + (q l - (z.1 + v l)) ∈ orbit n n (s l) (s l) (c 0 + (q l - a 0))
  have hactive {z : ℂ} (hz : z ∈ ball p r) : ∀ᶠ l in atTop, dist (q l) (z + v l) ≤ s l := by
    have hdist := hq.dist ((tendsto_const_nhds (x := z)).add hv)
    rw [add_zero] at hdist
    exact (hdist.eventually_lt hs ((dist_comm _ _).trans_lt (mem_ball.mp hz))).mono
      (fun _ hlt ↦ hlt.le)
  have htransport {z : ℂ × ℂ}
      (hz : ReflTransGen (SwitchWalk.restrictedAdj n r p (ball p r)) (x i) z) :
      ∀ᶠ l in atTop, P (x i) l → P z l := by
    induction hz with
    | refl => exact Eventually.of_forall fun _ hp ↦ hp
    | @tail u w _ huw ih =>
      obtain ⟨⟨_, _, hcu⟩, ⟨hw, _, hcw⟩, m, hm⟩ := huw
      filter_upwards [ih, hactive hw] with l hl hlw hp
      have hlu := hl hp
      have hm' : Complex.exp (-(2 * Real.pi * Complex.I / n)) ^ m *
          ((w.1 + v l) - (u.1 + v l)) = w.2 - u.2 := by simpa using hm
      exact ⟨hlw, (orbit_eq_of_mem hlu.2).subset <|
        CosetWalk.switch_eval_mem_orbit hcu hcw hlu.1 hlw hm'⟩
  have hends : ∀ᶠ l in atTop, ∀ t : ℤ, t = i ∨ t = j →
      ((x t).1 + v l, (x t).2) = window a c (k l) t := by
    filter_upwards [h.eventually_translate_window hk hx i j] with l hl
    obtain ⟨w, hw⟩ := hl
    have he : v l = w := by
      simp only [v, hw i (Or.inl rfl), add_sub_cancel_left]
    intro t ht
    rw [he, hw t ht]
  obtain ⟨l, ⟨hpos, hneg⟩, hpass, he⟩ :=
    (hcut.and_eventually ((htransport hreach).and hends)).exists
  have hcut' (t : ℤ) (ht : t = i ∨ t = j) :
      P (x t) l ↔ cutMember n (s l) (q l) a c ((k l : ℤ) + t).toNat := by
    have ha := congrArg Prod.fst (he t ht)
    have hc := congrArg Prod.snd (he t ht)
    change (x t).1 + v l = a ((k l : ℤ) + t).toNat at ha
    change (x t).2 = c ((k l : ℤ) + t).toNat at hc
    simp only [P, cutMember, ha, hc]
  exact hneg ((hcut' j (Or.inr rfl)).1 (hpass ((hcut' i (Or.inl rfl)).2 hpos)))

end TDCSG.CriticalRadius

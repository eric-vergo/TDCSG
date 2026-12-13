/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Attainment
public import TDCSG.Continuation.GermDomain
import TDCSG.Continuation.AttainmentWalk
import TDCSG.Continuation.AttainmentLattice

/-!
# Recentering arbitrary global words

Assume small translations in every rotated direction are strictly available on a
slightly enlarged pair of unit disks. After each turn, use their integral combinations
to move the endpoint back near zero. The total correction remains in the same group.
When the prescribed endpoint is near zero too, remove the correction in one final walk.
-/

public section

open Metric TDCSG.Supercritical TDCSG.Family

namespace TDCSG.Continuation

variable {n : ℕ} {r δ : ℝ} {g f : ℂ → ℂ} {x y v : ℂ}

theorem strict_comp (hg : x ∈ strictDomain n r g) (hf : g x ∈ strictDomain n r f) :
    x ∈ strictDomain n r (f ∘ g) := by
  obtain ⟨s, hs, ha⟩ := hg
  obtain ⟨t, ht, hb⟩ := hf
  exact ⟨_, max_lt hs ht, (ha.mono (le_max_left _ _)).comp (hb.mono (le_max_right _ _))⟩

theorem strict_inverse (hg : x ∈ strictDomain n r g) :
    ∃ f, g x ∈ strictDomain n r f ∧ Function.LeftInverse f g ∧ Function.RightInverse f g := by
  obtain ⟨s, hs, ha⟩ := hg
  obtain ⟨f, hf, he, he'⟩ := ha.exists_inverse
  exact ⟨f, ⟨s, hs, hf⟩, he, he'⟩

private theorem strict_sub (h : x - v ∈ strictDomain n r (fun z ↦ z + v)) :
    x ∈ strictDomain n r (fun z ↦ z - v) := by
  obtain ⟨f, hf, he, -⟩ := strict_inverse h
  have he' : f = fun z ↦ z - v := funext fun z ↦ by simpa using he (z - v)
  simpa [he'] using hf

private theorem near_center (l : Letter) (h : ‖x‖ ≤ δ) : ‖x - l.center‖ ≤ 1 + δ := by
  have hc : ‖l.center‖ = 1 := by cases l <;> simp [Letter.center, leftCenter, rightCenter]
  linarith [norm_sub_le x l.center]

private theorem mem_center (l : Letter) (h : ‖x - l.center‖ ≤ r) : x ∈ closedUnion r := by
  have hm := mem_closedBall.mpr (by rwa [dist_eq_norm] : dist x l.center ≤ r)
  cases l <;> first | exact Or.inl hm | exact Or.inr hm

private theorem strict_correction (hn : 3 ≤ n) (hδ : 0 < δ)
    (hv : (2 * n + 1 : ℝ) * ‖v‖ ≤ δ)
    (hs : ∀ k : ℕ, ∀ z ∈ closedUnion (1 + 5 * δ),
      z ∈ strictDomain n r (fun w ↦ w + Letter.factor n .a ^ k * v))
    (l : Letter) (hx : ‖x - l.center‖ ≤ 1 + δ) (hy : ‖x + y - l.center‖ ≤ 1 + δ)
    (hc : Correction n v y) : x ∈ strictDomain n r (fun z ↦ z + y) := by
  let u := x - l.center
  let a (i : Fin n) := Letter.factor n .a ^ (i : ℕ) * v
  let P (p : ℂ) := x ∈ strictDomain n r (fun z ↦ z + (p - u))
  have hi : P u := by
    refine ⟨r - 1, by linarith, [], ?_, trivial⟩
    funext z
    simp [globalWord]
  have ha (i : Fin n) : ‖a i‖ ≤ ‖v‖ := by simp [a, norm_pow, Letter.norm_factor]
  have step (p : ℂ) (hp : P p) (hb : ‖p‖ ≤ 1 + δ + 2 * n * ‖v‖) (i : Fin n) :
      P (p + a i) ∧ P (p - a i) := by
    have he : x + (p - u) - l.center = p := by unfold u; abel
    have h₁ : x + (p - u) ∈ closedUnion (1 + 5 * δ) := by
      apply mem_center l
      rw [he]
      linarith [norm_nonneg v]
    have h₂ : x + (p - u) - a i ∈ closedUnion (1 + 5 * δ) := by
      apply mem_center l
      rw [sub_right_comm, he]
      linarith [norm_sub_le p (a i), ha i]
    constructor
    · convert strict_comp hp (hs i _ h₁) using 2
      funext z
      simp only [a, Function.comp_apply]
      abel
    · have hm : x + (p - u) ∈ strictDomain n r (fun z ↦ z - a i) :=
        strict_sub (hs i _ h₂)
      convert strict_comp hp hm using 2
      funext z
      simp only [Function.comp_apply]
      abel
  obtain ⟨b, he⟩ := hc.exists_coefficients hn
  have he' : y = ∑ i, (b i : ℂ) * a i := he
  have hb : ‖u + ∑ i, (b i : ℂ) * a i‖ ≤ 1 + δ := by
    rw [← he', show u + y = x + y - l.center by unfold u; abel]
    exact hy
  have hp := bounded_lattice_walk (norm_nonneg v) ha P step b u hi hx hb
  simpa only [P, ← he', add_sub_cancel_left] using hp

private theorem strict_corrected_word (hn : 3 ≤ n) (hδ : 0 < δ) (hr : 1 + δ < r)
    (hv : 0 < ‖v‖) (hb : (2 * n + 1 : ℝ) * ‖v‖ ≤ δ)
    (hs : ∀ k : ℕ, ∀ z ∈ closedUnion (1 + 5 * δ),
      z ∈ strictDomain n r (fun w ↦ w + Letter.factor n .a ^ k * v))
    (hx : ‖x‖ ≤ δ) (w : List Letter) :
    ∃ c, Correction n v c ∧ ‖globalWord n w x + c‖ ≤ δ ∧
      x ∈ strictDomain n r (fun z ↦ globalWord n w z + c) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0, .zero, by simpa [globalWord], 1 + δ, hr, [], ?_, trivial⟩
    funext z
    simp [globalWord]
  | append_singleton w l ih =>
    obtain ⟨c, hc, hp, hg⟩ := ih
    let p := globalWord n w x + c
    have hl : p ∈ closedBall l.center (1 + δ) :=
      mem_closedBall.mpr (by rw [dist_eq_norm]; exact near_center l hp)
    have ha : p ∈ strictDomain n r (l.glob n) := ⟨_, hr, [l], rfl, hl, hl, trivial⟩
    obtain ⟨d, hd, hm⟩ := Correction.exists_near hn hv (l.glob n p)
    have hsmall : ‖l.glob n p + d‖ ≤ δ := by
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hk : ‖l.glob n p - l.center‖ ≤ 1 + δ := by
      rw [← dist_eq_norm, l.dist_glob]
      exact hl
    have ht := strict_correction hn hδ hb hs l hk (near_center l hsmall) hd
    have he (z : ℂ) : globalWord n (w ++ [l]) z + (l.factor n * c + d) =
        l.glob n (globalWord n w z + c) + d := by
      rw [globalWord_append]
      simp only [globalWord, Letter.glob]
      ring
    refine ⟨_, (hc.turn hn l).add hd, by rw [he]; exact hsmall, ?_⟩
    simp only [he]
    exact strict_comp (strict_comp hg ha) ht

/-- Small translations on both thickened disks let any represented global motion connect
two sufficiently small endpoints, with strict activation at every step. -/
theorem strict_of_small_endpoints (hn : 3 ≤ n) (hδ : 0 < δ) (hr : 1 + δ < r)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ v : ℂ, 0 < ‖v‖ ∧ ‖v‖ < ε ∧
      ∀ k : ℕ, ∀ z ∈ closedUnion (1 + 5 * δ),
        z ∈ strictDomain n r (fun w ↦ w + Letter.factor n .a ^ k * v))
    (hg : ∃ w, globalWord n w = g) (hx : ‖x‖ ≤ δ) (hy : ‖g x‖ ≤ δ) :
    x ∈ strictDomain n r g := by
  obtain ⟨w, rfl⟩ := hg
  obtain ⟨v, hv, hb, ht⟩ := hs (δ / (2 * n + 1)) (by positivity)
  have hv' := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * n + 1)).mp hb
  obtain ⟨c, hc, hp, ha⟩ := strict_corrected_word hn hδ hr hv hv'.le ht hx w
  have he : ‖globalWord n w x + c + -c‖ ≤ δ := by simpa
  have hk := strict_correction hn hδ hv'.le ht .a (near_center .a hp) (near_center .a he) hc.neg
  simpa only [Function.comp_def, add_neg_cancel_right] using strict_comp ha hk

end TDCSG.Continuation

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenBridgeRoutes

/-!
# Transport across a short decagonal edge by long edges
-/

@[expose] public section

open Complex Metric
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG.Supercritical.GoldenBridge

variable {z p q : ℂ} {R : ℝ} {i : ℕ} {P : ℂ → Prop}

private def Preserves (f : ℂ → ℂ) : Prop :=
  (∀ u v, dist (f u) (f v) = dist u v) ∧
    ∀ j : ℕ, ∃ k : ℕ, ∀ u, f (u + step j) = f u + step k

private theorem Preserves.active {f : ℂ → ℂ} (hf : Preserves f) (hp : Active z R p) :
    Active (f z) R (f p) := by
  obtain ⟨hp, j, hj⟩ := hp
  obtain ⟨k, hk⟩ := hf.2 j
  refine ⟨?_, k, ?_⟩
  · rwa [mem_closedBall, hf.1, ← mem_closedBall]
  · change f p + step k ∈ _
    rwa [← hk, mem_closedBall, hf.1, ← mem_closedBall]

private theorem Preserves.pullback {f g : ℂ → ℂ} (hf : Preserves f) (hg : ∀ u, f (g u) = u)
    (h : Invariant z R P) : Invariant (g z) R (P ∘ f) := by
  have mem {u : ℂ} (hu : u ∈ closedBall (g z) R) : f u ∈ closedBall z R := by
    have h' := hf.1 u (g z)
    rw [hg] at h'
    rwa [mem_closedBall, h', ← mem_closedBall]
  intro u j hu hv
  obtain ⟨k, hk⟩ := hf.2 j
  have hw := mem hv
  rw [hk] at hw
  simp only [Function.comp_apply, hk]
  exact h _ k (mem hu) hw

private theorem preserves_conj : Preserves (conj : ℂ → ℂ) := by
  constructor
  · intro u v
    rw [dist_eq_norm, ← map_sub, Complex.norm_conj, dist_eq_norm]
  · intro j
    refine ⟨9 * j, fun u ↦ ?_⟩
    rw [map_add, step, step, map_mul, map_mul, map_ofNat, conj_ofReal, map_pow, conj_η,
      pow_mul]

private theorem preserves_neg : Preserves (fun u ↦ -u) := by
  refine ⟨dist_neg_neg, fun j ↦ ⟨j + 5, fun u ↦ ?_⟩⟩
  rw [step_add_five]
  ring

private theorem preserves_frame (b : ℂ) (n : ℕ) :
    Preserves (fun u ↦ b + u * η ^ n) := by
  constructor
  · intro u v
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_mul, norm_mul, norm_pow, norm_η, one_pow,
      mul_one, dist_eq_norm]
  · intro j
    refine ⟨j + n, fun u ↦ ?_⟩
    rw [step, step, pow_add]
    ring

private theorem upper (hR : 2 * √(4 - √5) ≤ R) (hx : 0 ≤ z.re) (hy : 0 ≤ z.im)
    (hp : Active z R (-1)) (hq : Active z R 1) (h : Invariant z R P) : P (-1) ↔ P 1 := by
  have he : point z.re (z.im / height) = z := by
    apply Complex.ext
    · rfl
    · exact mul_div_cancel₀ _ height_pos.ne'
  refine quadrant hR hx (div_nonneg hy height_pos.le) ?_ ?_ ?_
  · rw [he]
    exact hp.1
  · rwa [he]
  · rwa [he]

private theorem right (hR : 2 * √(4 - √5) ≤ R) (hx : 0 ≤ z.re)
    (hp : Active z R (-1)) (hq : Active z R 1) (h : Invariant z R P) : P (-1) ↔ P 1 := by
  rcases le_total 0 z.im with hy | hy
  · exact upper hR hx hy hp hq h
  have hp' := preserves_conj.active hp
  have hq' := preserves_conj.active hq
  rw [map_neg, map_one] at hp'
  rw [map_one] at hq'
  have hy' : 0 ≤ (conj z).im := by rw [conj_im]; exact neg_nonneg.mpr hy
  simpa only [Function.comp_apply, map_neg, map_one] using
    upper (z := conj z) hR hx hy' hp' hq' (preserves_conj.pullback conj_conj h)

private theorem horizontal (hR : 2 * √(4 - √5) ≤ R) (hp : Active z R (-1))
    (hq : Active z R 1) (h : Invariant z R P) : P (-1) ↔ P 1 := by
  rcases le_total 0 z.re with hx | hx
  · exact right hR hx hp hq h
  have hp' := preserves_neg.active hp
  rw [neg_neg] at hp'
  have hx' : 0 ≤ (-z).re := by rw [neg_re]; exact neg_nonneg.mpr hx
  simpa only [Function.comp_apply, neg_neg] using
    (right hR hx' (preserves_neg.active hq) hp' (preserves_neg.pullback neg_neg h)).symm

/-- All invariants of the long edges agree across a short edge between
active vertices, including when a route touches the rim. -/
theorem invariant_iff (hR : 2 * √(4 - √5) ≤ R) (hp : Active z R p) (hq : Active z R q)
    (he : q = p + 2 * η ^ i) (h : Invariant z R P) : P p ↔ P q := by
  let b := p + η ^ i
  let f := fun u : ℂ ↦ b + u * η ^ i
  let g := fun u : ℂ ↦ -(b * η ^ (9 * i)) + u * η ^ (9 * i)
  have hi : η ^ (9 * i) * η ^ i = 1 := by
    rw [← pow_add, show 9 * i + i = 10 * i by omega, pow_mul, η_pow_ten, one_pow]
  have hf : Preserves f := preserves_frame _ _
  have hg : Preserves g := preserves_frame _ _
  have hfg (u : ℂ) : f (g u) = u := by
    unfold f g
    linear_combination (u - b) * hi
  have hgf (u : ℂ) : g (f u) = u := by
    unfold f g
    linear_combination u * hi
  have hfp : f (-1) = p := by unfold f b; ring
  have hfq : f 1 = q := by unfold f b; rw [he]; ring
  have hp' := hg.active hp
  have hq' := hg.active hq
  rw [← hfp, hgf] at hp'
  rw [← hfq, hgf] at hq'
  simpa only [Function.comp_apply, hfp, hfq] using
    horizontal hR hp' hq' (hf.pullback hfg h)

/-- Transport along long edges suffices to cross a short edge between active vertices. -/
theorem propagate (hR : 2 * √(4 - √5) ≤ R) (hp : Active z R p) (hq : Active z R q)
    (he : q = p + 2 * η ^ i)
    (h : ∀ (u : ℂ) (j : ℕ), u ∈ closedBall z R →
      u + 2 * (φ : ℂ) * η ^ j ∈ closedBall z R → P u → P (u + 2 * (φ : ℂ) * η ^ j))
    (hP : P p) : P q := by
  refine (invariant_iff hR hp hq he (P := P) ?_).mp hP
  intro u j hu hv
  refine ⟨h u j hu hv, ?_⟩
  have e : u + step j + step (j + 5) = u := by rw [step_add_five, add_neg_cancel_right]
  have h' : ∀ (v : ℂ) (k : ℕ), v ∈ closedBall z R →
      v + step k ∈ closedBall z R → P v → P (v + step k) := h
  simpa only [e] using h' _ (j + 5) hv (by rwa [e])

/-- The golden bridge in predicate form. -/
theorem transport : Transport := fun hR hp hq he h hP ↦ propagate hR hp hq he h hP

end TDCSG.Supercritical.GoldenBridge

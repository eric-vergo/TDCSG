/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.BlockOrbit
import TDCSG.Walls.FiniteErrors
import TDCSG.CriticalRadius.StrictOrbit

/-!
# The midpoint radius of an orbit with equal stabilizers

The midpoint has a smaller disk budget than either endpoint. Each turn
moving the pair also moves or fixes its midpoint by the same rotation
at the reduced radius. At the critical radius the orbit of an ordered
pair of distinct sites with equal stabilizers is therefore finite.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- The full ordered pair orbit under the diagonal disk action. -/
def pairOrbit (r : ℝ) (p q : ℂ) : Set (ℂ × ℂ) :=
  range fun g : GG 5 5 r r ↦ (g.val p, g.val q)

variable {r : ℝ} {p q : ℂ}

private theorem midpoint_closedBall {c : ℂ} (hp : p ∈ closedBall c r)
    (hq : q ∈ closedBall c r) :
    (p + q) / 2 ∈ closedBall c (Real.sqrt (r ^ 2 - ‖q - p‖ ^ 2 / 4)) := by
  rw [mem_closedBall, dist_eq_norm] at hp hq ⊢
  apply Real.le_sqrt_of_sq_le
  have he : ‖(p + q) / 2 - c‖ ^ 2 + ‖q - p‖ ^ 2 / 4 =
      (‖p - c‖ ^ 2 + ‖q - c‖ ^ 2) / 2 := by
    have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      linarith [Complex.sq_norm_sub_sq_re z]
    rw [show (p + q) / 2 - c = (p - c + (q - c)) / 2 by ring, norm_div, Complex.norm_two,
      div_pow]
    simp only [hn, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  linarith [pow_le_pow_left₀ (norm_nonneg _) hp 2, pow_le_pow_left₀ (norm_nonneg _) hq 2]

/-- Delete common idle letters and use the same rotations on the midpoint
at the reduced radius. -/
theorem SameStabilizer.midpoint_mem_orbit (h : SameStabilizer r p q) (w : List Letter) :
    let s := Real.sqrt (r ^ 2 - ‖q - p‖ ^ 2 / 4)
    (applyWord 5 r w p + applyWord 5 r w q) / 2 ∈ orbit 5 5 s s ((p + q) / 2) := by
  induction w generalizing p q with
  | nil => exact mem_orbit_self ..
  | cons l w ih =>
    let g : GG 5 5 r r := ⟨_, l.perm_mem_GG 5 r⟩
    rw [applyWord, applyWord]
    by_cases hf : l.perm 5 r p = p
    · have hf' : l.perm 5 r q = q := (h g).mp hf
      rw [hf, hf']
      exact ih h
    have hf' : l.perm 5 r q ≠ q := mt (h g).mpr hf
    have hp := mem_closedBall_of_moved hf
    have hq := mem_closedBall_of_moved hf'
    have hh := ih (p := l.perm 5 r p) (q := l.perm 5 r q) (h.map g)
    let s := Real.sqrt (r ^ 2 - ‖q - p‖ ^ 2 / 4)
    have hd : ‖l.perm 5 r q - l.perm 5 r p‖ = ‖q - p‖ := by
      rw [Letter.perm_apply_of_mem hq, Letter.perm_apply_of_mem hp, Letter.glob, Letter.glob,
        add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Letter.norm_factor, one_mul,
        sub_sub_sub_cancel_right]
    have hm : (l.perm 5 r p + l.perm 5 r q) / 2 = l.perm 5 s ((p + q) / 2) := by
      rw [Letter.perm_apply_of_mem hp, Letter.perm_apply_of_mem hq,
        Letter.perm_apply_of_mem (midpoint_closedBall hp hq)]
      unfold Letter.glob
      ring
    dsimp only at hh ⊢
    rw [hd, hm, orbit_eq_of_mem (apply_mem_orbit (l.perm_mem_GG 5 s)
      (mem_orbit_self 5 5 s s ((p + q) / 2)))] at hh
    exact hh

/-- An infinite ordered orbit gives an infinite midpoint orbit, since
each midpoint has at most five possible displacement vectors. -/
theorem SameStabilizer.midpoint_infinite (h : SameStabilizer r p q)
    (hi : (pairOrbit r p q).Infinite) :
    let s := Real.sqrt (r ^ 2 - ‖q - p‖ ^ 2 / 4)
    (orbit 5 5 s s ((p + q) / 2)).Infinite := by
  intro s hf
  let lift (z : ℂ × Fin 5) :=
    (z.1 - dir z.2 * (q - p) / 2, z.1 + dir z.2 * (q - p) / 2)
  apply hi
  refine ((hf.prod (finite_univ (α := Fin 5))).image lift).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨w, rfl⟩ := FiniteErrors.exists_wordPerm_eq g
  simp only [FiniteErrors.wordPerm_apply]
  have hw : (applyWord 5 r w p, applyWord 5 r w q) ∈ pairWordBall r p q w.length :=
    ⟨w, le_rfl, rfl, rfl⟩
  obtain ⟨d, _, -, -, he⟩ := h.affine_of_mem_pairWordBall hw
  refine ⟨(_, d), ⟨h.midpoint_mem_orbit w, mem_univ _⟩, ?_⟩
  dsimp only [lift]
  rw [he]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- A nonzero chord in an infinite synchronized orbit incurs a positive
squared-radius cost in addition to the critical radius squared. -/
theorem SameStabilizer.midpoint_bound (h : SameStabilizer r p q)
    (hi : (pairOrbit r p q).Infinite) :
    criticalRadius 5 ^ 2 + ‖q - p‖ ^ 2 / 4 ≤ r ^ 2 := by
  have hg := infinite_GG_of_infinite_orbit (h.midpoint_infinite hi)
  have hr := criticalRadius_le hg
  have hp := zero_lt_one.trans_le (one_le_criticalRadius ⟨_, hg⟩)
  have he := Real.sqrt_pos.mp (hp.trans_le hr)
  have ht := pow_le_pow_left₀ hp.le hr 2
  rw [Real.sq_sqrt he.le] at ht
  linarith

/-- At equality all distinct synchronized pairs have finite orbits. -/
theorem SameStabilizer.finite_pairOrbit (h : SameStabilizer (criticalRadius 5) p q)
    (hne : p ≠ q) : (pairOrbit (criticalRadius 5) p q).Finite := by
  by_contra hi
  linarith [h.midpoint_bound hi, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))]

end TDCSG.Five.Label

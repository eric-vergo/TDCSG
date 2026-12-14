/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.TangentBounds
import TDCSG.Smoothing.RimContraction

/-!
# Two-sided physical orbits at tangency

An integer winding and one side determine an entire trajectory when the
adjacent winding labels stay inside the selected triangle.
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Tangent

noncomputable section

variable {N : ℕ} {h : ℝ} {p q : Path} {z w : ℤ → ℂ}

/-- Convert the centred cube coordinate into a logistic activation. -/
private def coord (N : ℕ) (p : Path) (e : ℤ → ℝ) (i : ℤ) : ℝ :=
  ((p i).1 + e i / 12) / N

private theorem mul_coord (hN : (0 : ℝ) < N) (e : ℤ → ℝ) (i : ℤ) :
    N * coord N p e i = (p i).1 + e i / 12 := by
  unfold coord
  rw [mul_div_cancel₀ _ hN.ne']

private theorem coords_admissible (hN : 3 ≤ N) (hp : Legal N p)
    {e : ℤ → ℝ} (he : Horseshoe.Rim.Box e) (i : ℤ) :
    Admissible N (coord N p e i) (coord N p e (i - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hhalf : (N : ℝ) * (1 / (2 * N)) = 1 / 2 := by field_simp
  have htop : (N : ℝ) * (1 - 1 / (2 * N)) = (N : ℝ) - 1 / 2 := by
    rw [mul_sub, mul_one, hhalf]
  have hi (j : ℤ) : coord N p e j ∈ Icc (1 / (2 * (N : ℝ))) (1 - 1 / (2 * (N : ℝ))) := by
    have hb : (1 : ℝ) ≤ (p j).1 := by exact_mod_cast (hp j).1
    have hu : ((p j).1 : ℝ) ≤ (N : ℝ) - 2 := by exact_mod_cast (hp j).2.1
    have hj := abs_le.mp (he j)
    refine ⟨le_of_mul_le_mul_left ?_ hn, le_of_mul_le_mul_left ?_ hn⟩
    · rw [hhalf, mul_coord hn]
      linarith
    · rw [htop, mul_coord hn]
      linarith
  refine ⟨hi i, hi (i - 1), le_of_mul_le_mul_left ?_ hn⟩
  have hs : ((p (i - 1)).1 : ℝ) + (p i).1 ≤ (N : ℝ) - 1 := by
    exact_mod_cast (hp i).2.2
  rw [mul_add, htop, mul_coord hn, mul_coord hn]
  linarith [(abs_le.mp (he i)).2, (abs_le.mp (he (i - 1))).2]

private theorem coord_close (hN : (0 : ℝ) < N) {e f : ℤ → ℝ} {d : ℝ}
    (hd : ∀ i, |e i - f i| ≤ d) (i : ℤ) :
    |coord N p e i - coord N p f i| ≤ d / (12 * N) := by
  rw [coord, coord, ← sub_div, add_sub_add_left_eq_sub, ← sub_div, div_div, abs_div,
    abs_of_pos (by positivity : 0 < (12 : ℝ) * N)]
  exact div_le_div_of_nonneg_right (hd i) (by positivity)

private def reconstruct (N : ℕ) (h : ℝ) (p : Path) (e : ℤ → ℝ) (i : ℤ) : ℂ :=
  vertex h (p i).2 (coord N p e i) (coord N p e (i - 1))

private def update (N : ℕ) (h : ℝ) (p : Path) (e : ℤ → ℝ) (i : ℤ) : ℝ :=
  12 * (angle (1 - reconstruct N h p e (i + 1)) - angle (reconstruct N h p e i))

private theorem update_box (hN : 3 ≤ N) (hh : 0 < h) (hw : 4096 * (N : ℝ) ^ 3 * h ≤ 1)
    (hp : Legal N p) {e : ℤ → ℝ} (he : Horseshoe.Rim.Box e) :
    Horseshoe.Rim.Box (update N h p e) := by
  intro i
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₁ := (angle_bounds hn hh hw (coords_admissible hN hp he i) (p i).2).1
  have h₂ := (angle_bounds hn hh hw (coords_admissible hN hp he (i + 1)) (p (i + 1)).2).2
  change |angle (reconstruct N h p e i)| ≤ 1 / (64 * N) at h₁
  change |angle (1 - reconstruct N h p e (i + 1))| ≤ 1 / (64 * N) at h₂
  have hden : 1 / (64 * (N : ℝ)) ≤ 1 / 64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [update, abs_mul, show |(12 : ℝ)| = 12 by norm_num]
  have he' := abs_sub (angle (1 - reconstruct N h p e (i + 1))) (angle (reconstruct N h p e i))
  linarith [h₁.trans hden, h₂.trans hden]

private theorem update_close (hN : 3 ≤ N) (hh : 0 < h) (hw : 4096 * (N : ℝ) ^ 3 * h ≤ 1)
    (hp : Legal N p) {e f : ℤ → ℝ} (he : Horseshoe.Rim.Box e) (hf : Horseshoe.Rim.Box f)
    {d : ℝ} (hd : ∀ i, |e i - f i| ≤ d) (i : ℤ) :
    |update N h p e i - update N h p f i| ≤ d / 18 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hclose (j : ℤ) := angle_close hn hh hw (coords_admissible hN hp he j)
    (coords_admissible hN hp hf j) (coord_close (by positivity) hd j)
    (coord_close (by positivity) hd (j - 1)) (p j).2
  have ha : |angle (reconstruct N h p e i) - angle (reconstruct N h p f i)| ≤
      d / (12 * N) / 16 := (hclose i).1
  have hb : |angle (1 - reconstruct N h p e (i + 1)) -
      angle (1 - reconstruct N h p f (i + 1))| ≤ d / (12 * N) / 16 := (hclose (i + 1)).2
  have hsum : |update N h p e i - update N h p f i| ≤ d / (8 * N) := by
    unfold update
    rw [← mul_sub, abs_mul, show |(12 : ℝ)| = 12 by norm_num, sub_sub_sub_comm]
    have he' := (abs_sub _ _).trans (add_le_add hb ha)
    linarith [show d / (8 * (N : ℝ)) = 12 * (2 * (d / (12 * N) / 16)) by ring]
  refine hsum.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hn' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_left (by linarith) ((abs_nonneg _).trans (hd i))

private theorem vertex_sq {x y : ℝ} (s : Bool) (ha : 0 ≤ heightSq h x y) :
    ‖vertex h s x y‖ ^ 2 = 1 / 4 + h * logOdds x := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  change horizontal h x y ^ 2 + (side s * √(heightSq h x y)) ^ 2 = _
  have hs : side s ^ 2 = 1 := by cases s <;> norm_num [side]
  rw [mul_pow, hs, one_mul, Real.sq_sqrt ha]
  unfold horizontal heightSq
  ring

private theorem vertex_opposite_sq {x y : ℝ} (s : Bool) (ha : 0 ≤ heightSq h x y) :
    ‖1 - vertex h s x y‖ ^ 2 = 1 / 4 + h * logOdds y := by
  rw [Horseshoe.Rim.opposite_sq, vertex_sq s ha]
  change 1 + (1 / 4 + h * logOdds x) - 2 * horizontal h x y = _
  unfold horizontal
  ring

private theorem vertex_sign {x y : ℝ} (s : Bool) (ha : 0 < heightSq h x y) :
    0 < side s * (vertex h s x y).im := by
  change 0 < side s * (side s * √(heightSq h x y))
  rw [← mul_assoc, ← sq, show side s ^ 2 = 1 by cases s <;> norm_num [side], one_mul]
  exact Real.sqrt_pos.2 ha

private theorem eq_vertex {x y : ℝ} {s : Bool} {a : ℂ} (ha : 0 < heightSq h x y)
    (hx : ‖a‖ ^ 2 = 1 / 4 + h * logOdds x) (hy : ‖1 - a‖ ^ 2 = 1 / 4 + h * logOdds y)
    (hi : 0 < side s * a.im) : a = vertex h s x y := by
  have hre : a.re = (vertex h s x y).re := by
    change a.re = horizontal h x y
    rw [Horseshoe.Rim.opposite_sq, hx] at hy
    unfold horizontal
    linarith
  have he := hx.trans (vertex_sq s ha.le).symm
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hre,
    add_right_inj, ← sq, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at he
  exact Complex.ext hre (he.resolve_right fun he' ↦ by
    rw [he', mul_neg] at hi
    linarith [vertex_sign s ha])

private theorem polar (a : ℂ) : phase (angle a) * ‖a‖ = a := by
  have he : 2 * π * angle a = a.arg := by unfold angle; field_simp
  rw [phase, Circle.coe_exp, he, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I a

private theorem step_of_winding {a b : ℂ} {k : ℤ} (hr : ‖1 - b‖ = ‖a‖)
    (he : N * activation h ‖a‖ = k + angle (1 - b) - angle a) : step N h a = b := by
  have he' : N * activation h ‖a‖ + angle a = k + angle (1 - b) := by linarith
  have hk : phase k = 1 := phase_eq_one_iff.mpr ⟨k, rfl⟩
  have hp : phase (N * activation h ‖a‖) * a = 1 - b := by
    calc
      _ = phase (N * activation h ‖a‖) * (phase (angle a) * ‖a‖) := by rw [polar]
      _ = phase (N * activation h ‖a‖ + angle a) * ‖a‖ := by rw [phase_add, mul_assoc]
      _ = phase (angle (1 - b)) * ‖1 - b‖ := by rw [he', phase_add, hk, one_mul, hr]
      _ = _ := polar _
  simp [step, Horseshoe.step, twist, hp]

/-- Every legal two-sided itinerary has exactly one trajectory in its boxes. -/
theorem unique_orbit (hN : 3 ≤ N) (hh : 0 < h) (hw : 4096 * (N : ℝ) ^ 3 * h ≤ 1)
    (hp : Legal N p) : ∃! z, Orbit N h z ∧ Reads N h p z := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨e, ⟨he, hfix⟩, hu⟩ := Horseshoe.Rim.unique_fixed
    (f := update N h p) (fun _ ↦ update_box hN hh hw hp)
    (fun _ _ ha hb _ ↦ update_close hN hh hw hp ha hb)
  let a := reconstruct N h p e
  have hheight (i : ℤ) : 0 < heightSq h (coord N p e i) (coord N p e (i - 1)) :=
    (show 0 < h / (4 * (N : ℝ)) by positivity).trans_le
      (geometry_bounds hn hh hw (coords_admissible hN hp he i)).2.2.1
  have hac (i : ℤ) : activation h ‖a i‖ = coord N p e i :=
    activation_of_sq hh (mem_unit hn (coords_admissible hN hp he i).1)
      (vertex_sq (p i).2 (hheight i).le)
  have ha (i : ℤ) : N * activation h ‖a i‖ = (p i).1 + e i / 12 := by
    rw [hac, mul_coord (by positivity)]
  have hwind (i : ℤ) :
      N * activation h ‖a i‖ = (p i).1 + angle (1 - a (i + 1)) - angle (a i) := by
    have hf : 12 * (angle (1 - a (i + 1)) - angle (a i)) = e i := congrFun hfix i
    rw [ha]
    linarith
  have hread : Reads N h p a := by
    intro i
    refine ⟨?_, vertex_sign (p i).2 (hheight i), hwind i⟩
    rw [ha, add_sub_cancel_left, abs_div, show |(12 : ℝ)| = 12 by norm_num]
    linarith [he i]
  refine ⟨a, ⟨?_, hread⟩, ?_⟩
  · intro i
    apply step_of_winding _ (hwind i)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖1 - vertex h _ _ _‖ ^ 2 = ‖vertex h _ _ _‖ ^ 2
    rw [vertex_opposite_sq _ (hheight (i + 1)).le, vertex_sq _ (hheight i).le, add_sub_cancel_right]
  · rintro b ⟨hb, hr⟩
    let f : ℤ → ℝ := fun i ↦ 12 * (N * activation h ‖b i‖ - (p i).1)
    have hf : Horseshoe.Rim.Box f := by
      intro i
      change |12 * (N * activation h ‖b i‖ - (p i).1)| ≤ _
      rw [abs_mul, show |(12 : ℝ)| = 12 by norm_num]
      linarith [(hr i).1]
    have hcoord (i : ℤ) : coord N p f i = activation h ‖b i‖ := by
      have heq := mul_coord (p := p) (by positivity : (0 : ℝ) < N) f i
      dsimp [f] at heq
      apply mul_left_cancel₀ (show (N : ℝ) ≠ 0 by positivity)
      linarith
    have hb' : b = reconstruct N h p f := by
      funext i
      change b i = vertex h _ _ _
      refine eq_vertex ((show 0 < h / (4 * (N : ℝ)) by positivity).trans_le
        (geometry_bounds hn hh hw (coords_admissible hN hp hf i)).2.2.1) ?_ ?_ (hr i).2.1
      · rw [hcoord, ← activation_sq hh]
      · rw [hcoord, ← activation_sq hh, hb.prev]
    have hfix' : update N h p f = f := by
      funext i
      unfold update
      rw [← hb']
      dsimp [f]
      linarith [(hr i).2.2]
    rw [hb', hu f ⟨hf, hfix'⟩]

theorem step_injective (N : ℕ) (h : ℝ) : Function.Injective (step N h) :=
  fun _ _ he ↦ twist_injective 0 _ (sub_right_injective he)

theorem Orbit.eq_of_zero (hz : Orbit N h z) (hw : Orbit N h w) (he : z 0 = w 0) : z = w := by
  funext i
  induction i using Int.induction_on with
  | zero => exact he
  | succ i ih => rw [← hz, ← hw, ih]
  | pred i ih =>
    apply step_injective N h
    rw [hz, hw, sub_add_cancel, ih]

theorem Orbit.translate (hz : Orbit N h z) (k : ℤ) :
    Orbit N h (fun i ↦ z (k + i)) :=
  fun i ↦ by simpa [add_assoc] using hz (k + i)

theorem Reads.translate (hr : Reads N h p z) (k : ℤ) :
    Reads N h (fun i ↦ p (k + i)) (fun i ↦ z (k + i)) :=
  fun i ↦ by simpa [add_assoc] using hr (k + i)

theorem Reads.eq (hp : Reads N h p z) (hq : Reads N h q z) : p = q := by
  funext i
  refine Prod.ext ?_ ?_
  · have he : ((p i).1 : ℝ) = (q i).1 := by linarith [(hp i).2.2, (hq i).2.2]
    exact_mod_cast he
  · have ha := (hp i).2.1
    have hb := (hq i).2.1
    cases hpi : (p i).2 <;> cases hqi : (q i).2 <;>
      simp [side, hpi, hqi] at ha hb ⊢ <;> linarith

/-- The coded sequence and its physical half-step trajectory have the same periods. -/
theorem periodic_iff (hN : 3 ≤ N) (hh : 0 < h) (hw : 4096 * (N : ℝ) ^ 3 * h ≤ 1)
    (hp : Legal N p) (hz : Orbit N h z) (hr : Reads N h p z) (k : ℤ) :
    Function.Periodic z k ↔ Function.Periodic p k := by
  constructor
  · intro hk
    have he : (fun i ↦ z (k + i)) = z := funext fun i ↦ by rw [add_comm, hk i]
    have hr' := hr.translate k
    rw [he] at hr'
    intro i
    simpa only [add_comm i k] using congrFun (hr'.eq hr) i
  · intro hk
    have he : (fun i ↦ p (k + i)) = p := funext fun i ↦ by rw [add_comm, hk i]
    have hr' := hr.translate k
    rw [he] at hr'
    have ez := (unique_orbit hN hh hw hp).unique ⟨hz.translate k, hr'⟩ ⟨hz, hr⟩
    intro i
    simpa only [add_comm i k] using congrFun ez i

theorem Orbit.iterate (hz : Orbit N h z) (k : ℕ) : (step N h)^[k] (z 0) = z k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, hz, Nat.cast_succ]

/-- A marked itinerary of even half-step period gives one seed of the actual disk word. -/
theorem unique_periodic_seed {q m : ℕ} (hq : q ≠ 0) (hN : 3 ≤ N) (hh : 0 < h)
    (hw : 4096 * (N : ℝ) ^ 3 * h ≤ 1) (hp : Legal N p)
    (hk : Function.Periodic p (2 * (m : ℤ))) :
    ∃! a, (word q N h)^[m] a = a ∧ ∃ z, Orbit N h z ∧ Reads N h p z ∧ z 0 = a := by
  obtain ⟨z, ⟨hz, hr⟩, hu⟩ := unique_orbit hN hh hw hp
  have hz' := (periodic_iff hN hh hw hp hz hr _).mpr hk 0
  refine ⟨z 0, ⟨?_, z, hz, hr, rfl⟩, ?_⟩
  · rw [word_eq_step_sq hq, ← Function.iterate_mul, hz.iterate]
    simpa using hz'
  · rintro _ ⟨_, w, hw', hr', rfl⟩
    rw [hu w ⟨hw', hr'⟩]

end

end TDCSG.Smoothing.Tangent

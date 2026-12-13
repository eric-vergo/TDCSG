/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeInverse
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SmallFrameRank
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Holonomy of the cyclic quotient

Off the centre, the branches of the inverse of `z ↦ (z - c) ^ n` form a torsor for
the cyclic group of rotations. Analytic continuation around a loop acts on the
values of the inverse by one of these rotations.
-/

@[expose] public section

open Filter Set Topology Metric TDCSG.CriticalRadius TDCSG.Continuation.Element
open scoped Real

namespace TDCSG.Continuation.Cyclic

noncomputable section

variable {n : ℕ} {c x : ℂ} {r : ℝ} {e d : Element}

/-- The coordinate on the quotient. -/
def coord (n : ℕ) (c z : ℂ) : ℂ := (z - c) ^ n

/-- A power of the disk rotation on the source. -/
def turn (n : ℕ) (c : ℂ) (k : ℕ) (z : ℂ) : ℂ := c + Letter.factor n .a ^ k * (z - c)

theorem analytic_coord (n : ℕ) (c z : ℂ) : AnalyticAt ℂ (coord n c) z :=
  (analyticAt_id.sub analyticAt_const).pow _

theorem analytic_turn (n : ℕ) (c : ℂ) (k : ℕ) (z : ℂ) : AnalyticAt ℂ (turn n c k) z :=
  analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

theorem regular (hn : n ≠ 0) (hx : x ≠ c) : deriv (coord n c) x ≠ 0 := by
  have hd := (((hasDerivAt_id' x).sub_const c).fun_pow n).deriv
  unfold coord
  rw [hd, mul_one]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ (sub_ne_zero.mpr hx))

theorem coord_turn (hn : n ≠ 0) (c : ℂ) (k : ℕ) (z : ℂ) :
    coord n c (turn n c k z) = coord n c z := by
  rw [turn, coord, add_sub_cancel_left, mul_pow, pow_right_comm,
    (isPrimitiveRoot_factor hn).pow_eq_one, one_pow, one_mul]
  rfl

theorem strict_turn (hn : n ≠ 0) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hx : x ∈ ball c r) (k : ℕ) : x ∈ strictDomain n r (turn n c k) := by
  have ha := (active_iff_reachableFrame hn).mpr
    (reachableFrame_rotation_pow hc (mem_closedBall.mpr le_rfl : x ∈ closedBall c (dist x c)) k)
  refine ⟨_, mem_ball.mp hx, ?_⟩
  convert ha using 1
  funext z
  unfold turn
  ring

theorem inverts_turn (hn : n ≠ 0) (h : Inverts (analytic_coord n c) e) (k : ℕ) :
    Inverts (analytic_coord n c) (post (analytic_turn n c k) e) := by
  rcases e with ⟨z, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  apply (inverts_of_iff _ (hf := (analytic_turn n c k _).comp hf)).mpr
  filter_upwards [(inverts_of_iff _ (hf := hf)).mp h] with w hw
  exact (coord_turn hn c k (f w)).trans hw

/-- A branch is determined by its value, and two branches over the same point
are related by one and only one power modulo the order. -/
theorem branches (hn : n ≠ 0) (he : Inverts (analytic_coord n c) e)
    (hd : Inverts (analytic_coord n c) d) (hx : e.value ≠ c) (hb : d.base = e.base) :
    ∃! k : Fin n, d = post (analytic_turn n c k) e := by
  let : NeZero n := ⟨hn⟩
  have hp : (d.value - c) ^ n = (e.value - c) ^ n := hd.apply.trans (hb.trans he.apply.symm)
  have hu : ((d.value - c) / (e.value - c)) ^ n = 1 := by
    rw [div_pow, hp, div_self (pow_ne_zero _ (sub_ne_zero.mpr hx))]
  obtain ⟨k, hk, heq⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hu
  have hv : turn n c k e.value = d.value := by
    rw [turn, heq, div_mul_cancel₀ _ (sub_ne_zero.mpr hx), add_sub_cancel]
  refine ⟨⟨k, hk⟩, ?_, ?_⟩
  · exact (hd.eq_branch hd.regular rfl).trans ((inverts_turn hn he k).eq_branch hd.regular
      ((value_post _ _).trans hv)).symm
  · intro j hj
    have h : turn n c j e.value = turn n c k e.value :=
      (value_post _ _).symm.trans ((congrArg Element.value hj).symm.trans hv.symm)
    exact Fin.ext ((isPrimitiveRoot_factor hn).pow_inj j.isLt hk
      (mul_right_cancel₀ (sub_ne_zero.mpr hx) (add_left_cancel h)))

theorem loop (hn : n ≠ 0) (s : C(unitInterval, Element))
    (he : Inverts (analytic_coord n c) (s 0)) (hx : (s 0).value ≠ c)
    (hb : (s 1).base = (s 0).base) :
    ∃! k : Fin n, s 1 = post (analytic_turn n c k) (s 0) :=
  branches hn he (he.along s 1) hx hb

/-- Travel through `k/n` clockwise turns upstairs. -/
def arc (n : ℕ) (c x : ℂ) (k : ℕ) (t : unitInterval) : ℂ :=
  c + Complex.exp (((-(t.val * k * 2 * π / n) : ℝ) : ℂ) * Complex.I) * (x - c)

theorem arc_dist (n : ℕ) (c x : ℂ) (k : ℕ) (t : unitInterval) :
    dist (arc n c x k t) c = dist x c := by
  rw [arc, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, dist_eq_norm]

theorem arc_zero (n : ℕ) (c x : ℂ) (k : ℕ) : arc n c x k 0 = x := by
  simp [arc]

theorem arc_one (n : ℕ) (c x : ℂ) (k : ℕ) : arc n c x k 1 = turn n c k x := by
  simp only [arc, turn, Letter.factor, ← Complex.exp_nat_mul,
    show (1 : unitInterval).val = 1 from rfl]
  push_cast
  congr 3
  ring

/-- Every branch change occurs. The projected path is a loop off zero, and the
moving value stays on its original circle. -/
theorem realize (hn : n ≠ 0) (he : Inverts (analytic_coord n c) e)
    (hx : e.value ≠ c) (k : ℕ) :
    ∃ s : C(unitInterval, Element), s 0 = e ∧ (s 1).base = e.base ∧
      s 1 = post (analytic_turn n c k) e ∧
      ∀ t, (s t).base ≠ 0 ∧ (s t).value = arc n c e.value k t := by
  let γ := arc n c e.value k
  have hγ : Continuous γ := by unfold γ arc; fun_prop
  have ha (t) : γ t ≠ c := dist_pos.mp ((arc_dist n c e.value k t).symm ▸ dist_pos.mpr hx)
  have hr (t) := regular hn (ha t)
  let s : C(unitInterval, Element) :=
    ⟨fun t ↦ branch (analytic_coord n c) (hr t),
      (continuous_branch (analytic_coord n c)).comp (hγ.subtype_mk hr)⟩
  have h₀ : e.value = γ 0 := (arc_zero ..).symm
  have h₁ : (post (analytic_turn n c k) e).value = γ 1 :=
    (value_post _ _).trans (arc_one ..).symm
  have ht : s 1 = post (analytic_turn n c k) e :=
    ((inverts_turn hn he k).eq_branch (hr 1) h₁).symm
  refine ⟨s, (he.eq_branch (hr 0) h₀).symm, by rw [ht]; rfl, ht, fun t ↦ ?_⟩
  exact ⟨pow_ne_zero _ (sub_ne_zero.mpr (ha t)), value_branch (analytic_coord n c) (hr t)⟩

/-- On either generating disk, every loop of inverse germs acts on the entire
initial germ by postcomposition with a strict disk word. -/
theorem strict_loop (hn : n ≠ 0) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (s : C(unitInterval, Element)) (he : Inverts (analytic_coord n c) (s 0))
    (hx : (s 0).value ≠ c) (hr : (s 0).value ∈ ball c r) (hb : (s 1).base = (s 0).base) :
    ∃ a : Motion n r (s 0).value (s 1).value, s 1 = post a.analyticAt (s 0) := by
  obtain ⟨k, hk, -⟩ := loop hn s he hx hb
  obtain ⟨a, ha⟩ := (strict_active_iff_motion hn).mp (strict_turn hn hc hr k)
  have hv : turn n c k (s 0).value = (s 1).value :=
    (value_post _ _).symm.trans (congrArg Element.value hk.symm)
  suffices ∀ y, turn n c k (s 0).value = y →
      ∃ b : Motion n r (s 0).value y, s 1 = post b.analyticAt (s 0) from this _ hv
  rintro _ rfl
  exact ⟨a, hk.trans (by congr 1; exact ha.symm)⟩

/-- A genuine change of branch. No motion on the *base* can implement it by
pullback, even allowing any radius. -/
theorem changing_loop (hn : 1 < n) (he : Inverts (analytic_coord n c) e)
    (hx : e.value ≠ c) :
    ∃ s : C(unitInterval, Element), s 0 = e ∧ (s 1).base = e.base ∧
      (s 1).value ≠ e.value ∧ ∀ (r : ℝ) (a : Motion n r (s 0).base (s 1).base),
        s 1 ≠ push a (by omega) (s 0) := by
  have hn' : n ≠ 0 := by omega
  obtain ⟨s, h₀, hb, ht, -⟩ := realize hn' he hx 1
  have hv : (s 1).value ≠ e.value := by
    rw [ht, value_post]
    intro h
    have heq : turn n c 1 e.value = turn n c 0 e.value := by simpa [turn] using h
    have h₁ := (isPrimitiveRoot_factor hn').pow_inj hn (Nat.zero_lt_of_ne_zero hn')
      (mul_right_cancel₀ (sub_ne_zero.mpr hx) (add_left_cancel heq))
    omega
  exact ⟨s, h₀, hb, hv, fun _ ↦ obstruction hn' s (by rwa [h₀])⟩

end

end TDCSG.Continuation.Cyclic

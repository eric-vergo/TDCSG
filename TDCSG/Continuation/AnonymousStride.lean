/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.StableStride

/-!
# Recovering a stride extension from one coefficient row

The observed row is indexed by positive strides and uses the actual unit
basis. Its periods constrain the modulus even when the two basis positions
are unknown.
-/

@[expose] public section

noncomputable section

open Module

namespace TDCSG.Continuation.AnonymousStride

open StableStride

variable {R : Type*} [CommRing R] [DecidableEq Rˣ]

/-- The entry at row one and column `w` in the unit basis. -/
def entry (B : R →* End ℂ (Space R)) (w : Rˣ) (j : R) : ℂ :=
  B j (Pi.single w 1) 1

/-- Unit covariance expresses every labelled entry in terms of a single entry sequence. -/
theorem entry_recover {B : R →* End ℂ (Space R)} (h : Extends B)
    (w x y : Rˣ) (j : R) :
    B j (Pi.single y 1) x = entry B w (↑(x * (w / y)) * j) := by
  have hy : translate (w / y) (Pi.single w 1) = Pi.single y (1 : ℂ) := by
    funext t
    change (Pi.single w 1 : Space R) (t * (w / y)) = (Pi.single y 1 : Space R) t
    simp only [Pi.single_apply]
    have hwy : y * (w / y) = w := by
      rw [← mul_div_assoc, mul_comm y w, mul_div_cancel_right]
    have ht : t * (w / y) = w ↔ t = y := by
      refine ⟨fun he ↦ mul_right_cancel (he.trans hwy.symm), ?_⟩
      rintro rfl
      exact hwy
    simp only [ht]
  have hx (f : Space R) : translate x f 1 = f x := by
    change f (1 * x) = f x
    rw [one_mul]
  unfold entry
  rw [Units.val_mul, mul_right_comm _ _ j, map_mul, map_mul, h x, h (w / y),
    mul_apply_eq_comp, mul_apply_eq_comp, hx, hy]

/-- The entry on a unit stride is a Kronecker delta at the coordinate ratio. -/
theorem entry_unit {B : R →* End ℂ (Space R)} (h : Extends B) (w u : Rˣ) :
    entry B w ↑u = if u = w then 1 else 0 := by
  rw [entry, h u]
  change Pi.single w 1 (1 * u) = _
  rw [one_mul, Pi.single_apply]

variable {N M : ℕ} [NeZero N] [NeZero M]
  {B C : ZMod N →* End ℂ (Space (ZMod N))}
  {D : ZMod M →* End ℂ (Space (ZMod M))}

/-- The repeated sequence obtained from the block indexed by strides one through the modulus. -/
def row (B : ZMod N →* End ℂ (Space (ZMod N))) (w : (ZMod N)ˣ) (n : ℕ) : ℂ :=
  entry B w n

/-- All matrix operators inherit every positive-stride period of the scalar row. -/
theorem operators_periodic (h : Extends B) (w : (ZMod N)ˣ) {d : ℕ}
    (hp : Function.Periodic (row B w) d) :
    Function.Periodic (fun n : ℕ ↦ B n) d := by
  intro n
  refine LinearMap.ext_on (Pi.basisFun ℂ ((ZMod N)ˣ)).span_eq ?_
  rintro _ ⟨y, rfl⟩
  funext x
  rw [Pi.basisFun_apply]
  dsimp only
  rw [entry_recover h w, entry_recover h w]
  let u : (ZMod N)ˣ := x * (w / y)
  have he := hp.nat_mul ((u : ZMod N).val) (((u : ZMod N).val) * n)
  change row B w (((u : ZMod N).val) * n + ((u : ZMod N).val) * d) =
    row B w (((u : ZMod N).val) * n) at he
  simpa only [row, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, mul_add, add_comm, u]
    using he

/-- Two identical rows at a known modulus have the same ratio and the same extension. -/
theorem recover_same_level (h : Extends B) (g : Extends C) (w v : (ZMod N)ˣ)
    (he : row B w = row C v) : w = v ∧ B = C := by
  have hv := congrFun he ((w : ZMod N).val)
  simp only [row, ZMod.natCast_zmod_val, entry_unit h, entry_unit g, ite_true] at hv
  have hw : w = v := by
    by_contra hn
    simp [hn] at hv
  subst v
  refine ⟨rfl, MonoidHom.ext fun j ↦ ?_⟩
  refine LinearMap.ext_on (Pi.basisFun ℂ ((ZMod N)ˣ)).span_eq ?_
  rintro _ ⟨y, rfl⟩
  funext x
  rw [Pi.basisFun_apply, entry_recover h w, entry_recover g w]
  simpa only [row, ZMod.natCast_zmod_val] using
    congrFun he ((↑(x * (w / y)) * j : ZMod N).val)

/-- A period strictly below the modulus can only be its odd half, with the
idempotent that discards the two component acting as the identity. -/
theorem smaller_period (h : Extends B) (w : (ZMod N)ˣ) {d : ℕ}
    (hd : 0 < d) (hlt : d < N) (hp : Function.Periodic (row B w) d) :
    N = 2 * d ∧ Odd d ∧ B (1 + (d : ZMod N)) = 1 := by
  have hid : B (1 + (d : ZMod N)) = 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, map_one] using operators_periodic h w hp 1
  obtain ⟨h₂, h₁⟩ := h.offset d hid
  have hdiv : N ∣ 2 * d := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h₂)
  refine ⟨(Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)).symm,
    Nat.not_even_iff_odd.mp ?_, hid⟩
  intro hm
  obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hm
  have hz := h₁ ⟨j, by rw [hj, Nat.cast_mul, Nat.cast_ofNat]⟩
  exact hlt.not_ge (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff _ _).mp hz))

/-- At an odd doubling the half period exists exactly when the discarding idempotent
keeps every line. This includes the doubled level two. -/
theorem doubled_period_iff (h : Extends B) (w : (ZMod N)ˣ) {d : ℕ}
    (hN : N = 2 * d) (hd : Odd d) :
    Function.Periodic (row B w) d ↔ B (1 + (d : ZMod N)) = 1 := by
  constructor
  · intro hp
    have hpos := NeZero.pos N
    exact (smaller_period h w (by omega) (by omega) hp).2.2
  · intro he n
    have hz : (1 + (d : ZMod N)) * (d : ZMod N) = 0 := by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, d + 1 = 2 * k := by
        obtain ⟨t, ht⟩ := hd
        exact ⟨t + 1, by omega⟩
      have hdiv : N ∣ (1 + d) * d := ⟨k, by rw [hN, add_comm 1 d, hk]; ring⟩
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    have hn : (1 + (d : ZMod N)) * ((n : ZMod N) + d) =
        (1 + (d : ZMod N)) * (n : ZMod N) := by rw [mul_add, hz, add_zero]
    have hB := congrArg B hn
    rw [map_mul, map_mul, he, one_mul, one_mul] at hB
    simpa only [row, entry, Nat.cast_add] using congrArg (fun T : End ℂ (Space (ZMod N)) ↦
      T (Pi.single w 1) 1) hB

/-- The least positive period is the actual modulus unless the odd-half descent
is possible. In the latter case it is exactly that odd half. -/
theorem reduced_period (h : Extends B) (w : (ZMod N)ˣ) :
    ∃ d : ℕ, 0 < d ∧ Function.Periodic (row B w) d ∧
      (∀ e : ℕ, 0 < e → Function.Periodic (row B w) e → d ≤ e) ∧
      (d = N ∨ (N = 2 * d ∧ Odd d ∧ B (1 + (d : ZMod N)) = 1)) := by
  classical
  have hp : ∃ d : ℕ, 0 < d ∧ Function.Periodic (row B w) d :=
    ⟨N, NeZero.pos N, fun n ↦ by simp [row]⟩
  obtain ⟨hpos, hper⟩ := Nat.find_spec hp
  have hmin (e : ℕ) (he : 0 < e) (hep : Function.Periodic (row B w) e) :
      Nat.find hp ≤ e := Nat.find_min' hp ⟨he, hep⟩
  refine ⟨Nat.find hp, hpos, hper, hmin, ?_⟩
  rcases lt_or_eq_of_le (hmin N (NeZero.pos N) (fun n ↦ by simp [row])) with hh | hh
  · exact Or.inr (smaller_period h w hpos hh hper)
  · exact Or.inl hh

/-- Equal rows across increasing moduli require an actual odd doubling with
the full two-component idempotent retained. -/
theorem different_level (h : Extends B) (w : (ZMod N)ˣ) (v : (ZMod M)ˣ)
    (hlt : M < N) (he : row B w = row D v) :
    N = 2 * M ∧ Odd M ∧ B (1 + (M : ZMod N)) = 1 := by
  refine smaller_period h w (NeZero.pos M) hlt ?_
  rw [he]
  intro i
  simp [row]

end TDCSG.Continuation.AnonymousStride

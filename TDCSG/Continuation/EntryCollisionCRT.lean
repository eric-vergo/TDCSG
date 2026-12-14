/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.EntryCollisionLaw

/-!
# Calibrated entries on three coprime factors

The last two unit factors use only their own unit tests. An auxiliary gate can force
the first factor to forget its input as well. The resulting complex operators are
extensions in the sense of `StableStride`, including at the prime power four.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TDCSG.Continuation.EntryCollision

open StableStride

namespace Law

variable {M X Y : Type} [Monoid M] [Monoid X] [Monoid Y] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]

/-- At this stride the law acts as right translation by the specified label. -/
def Moves (B : Law M X) (n : M) (u : X) : Prop :=
  ∀ x y, B.mass n x y = if x * u = y then 1 else 0

theorem Moves.tensor {B : Law M X} {C : Law M Y} {n : M} {u : X} {v : Y}
    (h : B.Moves n u) (k : C.Moves n v) : (B.tensor C).Moves n (u, v) := by
  intro x y
  unfold Moves at h k
  simp only [Law.tensor, h, k, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
  split_ifs <;> simp_all

theorem Moves.reindex {B : Law M X} (e : Y ≃* X) {n : M} {u : Y}
    (h : B.Moves n (e u)) : (B.reindex e.toEquiv).Moves n u := by
  intro x y
  unfold Moves at h
  simp [Law.reindex, h, ← map_mul]

theorem moves_coordinate {R S : Type} [CommMonoid R] [CommMonoid S]
    [Fintype Rˣ] [DecidableEq Rˣ] (f : M →* R) (g : M →* S) (u : Mˣ) :
    (coordinate f g).Moves ↑u (Units.map f u) := by
  intro x y
  have h := u.isUnit.map f
  have he : h.unit = Units.map f u := Units.ext h.unit_spec
  simpa only [coordinate, he] using prob_unit f g ⟨h, u.isUnit.map g⟩ x y

end Law

/-- Stride operators in the calibrated unit basis. -/
abbrev Strides (N : ℕ) := ZMod N →* End ℂ (Space (ZMod N))

/-- Each transition row is a probability vector with rational coordinates. -/
def Stochastic {N : ℕ} [NeZero N] (B : Strides N) : Prop :=
  ∀ n x, (∀ y, ∃ a : ℚ, 0 ≤ a ∧ B n (Pi.single y 1) x = a) ∧
    ∑ y, B n (Pi.single y 1) x = 1

variable {N d p r a : ℕ} [NeZero N] [NeZero d] [NeZero p] [NeZero r]

theorem Law.stochastic (B : Law (ZMod N) (ZMod N)ˣ) : Stochastic B.op := by
  intro n x
  refine ⟨fun y ↦ ⟨_, B.nonneg n x y, B.op_single n x y⟩, ?_⟩
  simp only [Law.op_single, ← Rat.cast_sum, B.total, Rat.cast_one]

theorem Law.extends_units (B : Law (ZMod N) (ZMod N)ˣ) (h : ∀ u : (ZMod N)ˣ, B.Moves u u) :
    Extends B.op := by
  intro u
  apply LinearMap.ext
  intro f
  funext x
  change ∑ y, (B.mass u x y : ℂ) * f y = f (x * u)
  unfold Law.Moves at h
  simp [h u, apply_ite Rat.cast]

/-- Ring coordinates with their ordering fixed. -/
abbrev Split (N d p r : ℕ) := ZMod N ≃+* (ZMod d × ZMod p) × ZMod r

/-- The two successive Chinese remainder decompositions. -/
def crt (h : d.Coprime p) (k : (d * p).Coprime r) : Split (d * p * r) d p r :=
  (ZMod.chineseRemainder k).trans
    (RingEquiv.prodCongr (ZMod.chineseRemainder h) (RingEquiv.refl _))

namespace Split

variable (e : Split N d p r)

/-- First projection. -/
def left : ZMod N →+* ZMod d := (RingHom.fst _ _).comp ((RingHom.fst _ _).comp e.toRingHom)

/-- Second projection. -/
def mid : ZMod N →+* ZMod p := (RingHom.snd _ _).comp ((RingHom.fst _ _).comp e.toRingHom)

/-- Third projection. -/
def right : ZMod N →+* ZMod r := (RingHom.snd _ _).comp e.toRingHom

/-- The same coordinates on unit labels. -/
def labels : (ZMod N)ˣ ≃* ((ZMod d)ˣ × (ZMod p)ˣ) × (ZMod r)ˣ :=
  (Units.mapEquiv e.toMulEquiv).trans (MulEquiv.prodUnits.trans
    (MulEquiv.prodCongr MulEquiv.prodUnits (MulEquiv.refl _)))

/-- Impose the gate `g` on just the first coordinate. -/
def law (g : ZMod N →+* ZMod a) : Law (ZMod N) (ZMod N)ˣ :=
  let D := Law.coordinate e.left.toMonoidHom g.toMonoidHom
  let P := Law.coordinate e.mid.toMonoidHom e.mid.toMonoidHom
  let R := Law.coordinate e.right.toMonoidHom e.right.toMonoidHom
  ((D.tensor P).tensor R).reindex e.labels.toEquiv

theorem extends_units (g : ZMod N →+* ZMod a) : Extends (e.law g).op := by
  apply Law.extends_units
  intro u
  exact Law.Moves.reindex e.labels
    (((Law.moves_coordinate e.left.toMonoidHom g.toMonoidHom u).tensor
      (Law.moves_coordinate e.mid.toMonoidHom e.mid.toMonoidHom u)).tensor
      (Law.moves_coordinate e.right.toMonoidHom e.right.toMonoidHom u))

/-- Scalar test of one retained or randomized factor. -/
def factor (d a n w : ℕ) : ℚ :=
  if n.Coprime d ∧ n.Coprime a then
    if n % d = w % d then 1 else 0
  else (d.totient : ℚ)⁻¹

omit [NeZero N] in
private theorem factor_eq (f : ZMod N →+* ZMod d) (g : ZMod N →+* ZMod a)
    (n w : ℕ) (u : (ZMod N)ˣ) (hu : ↑u = (w : ZMod N)) :
    Law.prob f.toMonoidHom g.toMonoidHom n 1 (Units.map f.toMonoidHom u) =
      factor d a n w := by
  have h : IsUnit (f.toMonoidHom n) ∧ IsUnit (g.toMonoidHom n) ↔
      n.Coprime d ∧ n.Coprime a := by
    simp [ZMod.isUnit_iff_coprime]
  unfold factor
  by_cases hk : n.Coprime d ∧ n.Coprime a
  · rw [Law.prob_unit _ _ (h.mpr hk), one_mul, ite_eq_left hk]
    simp only [← Units.val_inj, IsUnit.unit_spec, Units.coe_map, hu]
    change (if f n = f w then (1 : ℚ) else 0) = _
    simp only [map_natCast, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  rw [Law.prob_lost _ _ (mt h.mp hk), ite_eq_right hk, ZMod.card_units_eq_totient]

/-- The tensor formula for the observed entry, with exactly the same unit in every law. -/
theorem mass (g : ZMod N →+* ZMod a) (n w : ℕ) (u : (ZMod N)ˣ)
    (hu : ↑u = (w : ZMod N)) :
    (e.law g).mass n 1 u = factor d a n w * factor p p n w * factor r r n w := by
  rw [← factor_eq e.left g n w u hu, ← factor_eq e.mid e.mid n w u hu,
    ← factor_eq e.right e.right n w u hu]
  simp only [law, Law.reindex]
  rw [show e.labels.toEquiv 1 = 1 from map_one e.labels]
  rfl

end Split

end TDCSG.Continuation.EntryCollision

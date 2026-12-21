/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.CriticalRadius.Five.Cyclotomic
public import TDCSG.InfiniteOrder.Exchange

/-!
# Exact certificates for elements of infinite order in `GG n n r r`

Let `g` be a word in the two generators of `GG n n r r`, and consider the line `P + τ U` with `P`
and `U` in a ring of cyclotomic integers, up to a common integer scale `N`. The left boundary
circle cuts the line at a parameter `τ = c`, and `r` is a function of `c`. This file sets up a
finite certificate, checked in integer arithmetic, that for all `c` in an interval (possibly
unbounded) powers of `g` exchange two adjacent segments of the line. Together with
`TDCSG.orderOf_eq_zero_of_exchange` this gives elements of infinite order at all radii of an
interval at once.

## The disk tests

Write a point of the line as `τ = c + X`. After some letters of the word the point is
`(a + τ u) / N` with `a, u` in the ring and `|u| = |U|`, and the difference between the squared
distance to a centre and `r²` is, up to the factor `N²`,

`F (X, c) = |a' + (c + X) u|² - |B + c U|²`,

where `a'` and `B` are `a` and `P` relative to the centres. The terms in `c²` cancel. Hence `F` is
affine in `c` and convex in `X`, and it is affine in each of the variables `X` and `Y = 2 c + X`.
So the sign of `F` on a box is decided at the corners: `F ≤ 0` (the letter acts) by the corners in
`(X, c)` or in `(X, Y)`, and `F > 0` (the letter does not act) by the corners in `(X, Y)`. The
second test needs no convexity of the complement of the disk.

The arithmetic of the ring enters through a structure `TDCSG.InfiniteOrder.Model`: lattice points
with their embedding into the plane and the rotation, and numbers `p + q θ` with `p, q ∈ ℤ` and `θ`
irrational, in which the squared absolute values lie. `TDCSG.InfiniteOrder.Models` has the models
for the orders `5`, `8`, `10` and `12`.

## Main definitions

* `TDCSG.InfiniteOrder.wordPerm`: the element of `GG n n r r` given by a word.
* `TDCSG.InfiniteOrder.Model`: the arithmetic of the ring.
* `TDCSG.InfiniteOrder.Line`: the line, the word and the two translations.
* `TDCSG.InfiniteOrder.Box`: a region of the `(X, c)`-plane.
* `TDCSG.InfiniteOrder.Cert`: certificates, and `TDCSG.InfiniteOrder.Line.check`, their checker.

## Main statements

* `TDCSG.InfiniteOrder.Line.exists_pow_of_check`: the checker is sound.
* `TDCSG.InfiniteOrder.Line.orderOf_wordPerm`: two checked certificates, one for each segment,
  give an element of infinite order.
* `TDCSG.InfiniteOrder.Line.orderOf_of_mem_range`, `TDCSG.InfiniteOrder.Line.orderOf_of_le`: the
  same for all radii in an interval or a half-line.
-/

@[expose] public section

open Complex Metric
open Equiv (Perm)
open scoped Real

namespace TDCSG.InfiniteOrder

/-! ### Words -/

/-- A power of a generator: `(false, i)` is `a ^ i` and `(true, i)` is `b ^ i`. -/
abbrev Syllable : Type := Bool × ℕ

/-- The centre of the disk of a syllable: `-1` for `a` and `1` for `b`. -/
def sideCenter (s : Bool) : ℤ := if s then 1 else -1

/-- The element of `GG n n r r` that a syllable stands for. -/
noncomputable def sylPerm (n : ℕ) (r : ℝ) (l : Syllable) : Perm ℂ :=
  (if l.1 then permB n r else permA n r) ^ l.2

/-- The element of `GG n n r r` given by a word, read left to right: the first syllable is applied
first. -/
noncomputable def wordPerm (n : ℕ) (r : ℝ) : List Syllable → Perm ℂ
  | [] => 1
  | l :: w => wordPerm n r w * sylPerm n r l

/-- A word stands for an element of the group. -/
theorem wordPerm_mem_GG (n : ℕ) (r : ℝ) (w : List Syllable) : wordPerm n r w ∈ GG n n r r := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons l w ih =>
    refine Subgroup.mul_mem _ ih (Subgroup.pow_mem _ ?_ _)
    split_ifs
    exacts [permB_mem_GG n n r r, permA_mem_GG n n r r]

/-- A syllable acts by the disk rotation about its centre. -/
theorem sylPerm_apply (n : ℕ) (r : ℝ) (l : Syllable) (z : ℂ) :
    sylPerm n r l z = (diskRotation n (sideCenter l.1 : ℂ) r)^[l.2] z := by
  obtain ⟨s, i⟩ := l
  have h : (if s then permB n r else permA n r) = diskPerm n (sideCenter s : ℂ) r := by
    cases s <;> simp [sideCenter, permA, permB, leftCenter, rightCenter]
  rw [sylPerm, h, ← Perm.iterate_eq_pow]
  rfl

/-- Inside its disk a syllable acts as a rotation. -/
theorem sylPerm_of_mem {n : ℕ} {r : ℝ} {l : Syllable} {z : ℂ} (h : ‖z - sideCenter l.1‖ ≤ r) :
    sylPerm n r l z = sideCenter l.1 + exp (-(2 * π * I / n)) ^ l.2 * (z - sideCenter l.1) := by
  rw [sylPerm_apply, iterate_diskRotation_of_mem (by rwa [mem_closedBall, dist_eq_norm]),
    iterate_rotation]

/-- Outside its disk a syllable acts trivially. -/
theorem sylPerm_of_notMem {n : ℕ} {r : ℝ} {l : Syllable} {z : ℂ} (h : r < ‖z - sideCenter l.1‖) :
    sylPerm n r l z = z := by
  rw [sylPerm_apply, iterate_diskRotation_of_notMem (by
    rw [mem_closedBall, dist_eq_norm]; exact h.not_ge)]

/-! ### Models of the arithmetic -/

/-- Exact arithmetic for the rotations of order `n`: a type `Λ` of lattice points of the plane that
is stable under the rotation and under multiplication by the numbers `p + q θ`, `p, q ∈ ℤ`, for an
irrational number `θ`, and in which squared absolute values have this form. -/
structure Model (n : ℕ) (Λ : Type) [Add Λ] [Sub Λ] where
  /-- The generator of the real numbers of the model. -/
  θ : ℝ
  /-- The point of the plane that a lattice point stands for. -/
  embed : Λ → ℂ
  /-- The integers as lattice points. -/
  int : ℤ → Λ
  /-- Integer multiples. -/
  smul : ℤ → Λ → Λ
  /-- Multiplication by `exp (-2πi / n)`, the rotation factor of `a` and `b`. -/
  rot : Λ → Λ
  /-- The multiple `(p + q θ) V`. -/
  lin : Λ → ℤ × ℤ → Λ
  /-- The squared absolute value. -/
  nsq : Λ → ℤ × ℤ
  /-- An exact test for `0 ≤ p + q θ`. -/
  nonneg : ℤ × ℤ → Bool
  /-- The number `θ` is irrational. -/
  irrational : Irrational θ
  /-- The embedding is additive. -/
  embed_add (v w : Λ) : embed (v + w) = embed v + embed w
  /-- The embedding commutes with subtraction. -/
  embed_sub (v w : Λ) : embed (v - w) = embed v - embed w
  /-- The embedding of an integer. -/
  embed_int (k : ℤ) : embed (int k) = k
  /-- The embedding commutes with integer multiples. -/
  embed_smul (k : ℤ) (v : Λ) : embed (smul k v) = k * embed v
  /-- `rot` is multiplication by `exp (-2πi / n)`. -/
  embed_rot (v : Λ) : embed (rot v) = exp (-(2 * π * I / n)) * embed v
  /-- `lin V (p, q)` is `(p + q θ) V`. -/
  embed_lin (V : Λ) (p : ℤ × ℤ) : embed (lin V p) = (p.1 + p.2 * θ : ℝ) * embed V
  /-- `nsq` is the squared absolute value. -/
  val_nsq (v : Λ) : (nsq v).1 + (nsq v).2 * θ = ‖embed v‖ ^ 2
  /-- The sign test is sound. -/
  nonneg_sound (p : ℤ × ℤ) (h : nonneg p = true) : 0 ≤ p.1 + p.2 * θ

namespace Model

variable {n : ℕ} {Λ : Type} [Add Λ] [Sub Λ] (R : Model n Λ)

/-- The real number `p + q θ` represented by a pair of integers. -/
noncomputable def val (p : ℤ × ℤ) : ℝ := p.1 + p.2 * R.θ

@[simp] theorem val_add (p q : ℤ × ℤ) : R.val (p + q) = R.val p + R.val q := by
  simp only [val, Prod.fst_add, Prod.snd_add]; push_cast; ring

@[simp] theorem val_sub (p q : ℤ × ℤ) : R.val (p - q) = R.val p - R.val q := by
  simp only [val, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

@[simp] theorem val_neg (p : ℤ × ℤ) : R.val (-p) = -R.val p := by
  simp only [val, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

@[simp] theorem val_zero : R.val 0 = 0 := by simp [val]

@[simp] theorem val_one : R.val (1, 0) = 1 := by simp [val]

theorem val_nsq' (v : Λ) : R.val (R.nsq v) = ‖R.embed v‖ ^ 2 := R.val_nsq v

theorem embed_lin' (V : Λ) (p : ℤ × ℤ) : R.embed (R.lin V p) = (R.val p : ℂ) * R.embed V :=
  R.embed_lin V p

/-- An exact test for `p ≤ q`. -/
def leB (p q : ℤ × ℤ) : Bool := R.nonneg (q - p)

theorem val_le_of_leB {p q : ℤ × ℤ} (h : R.leB p q = true) : R.val p ≤ R.val q := by
  have := R.nonneg_sound _ h
  rw [← sub_nonneg, ← R.val_sub]
  exact this

/-- A pair of integers is determined by the number that it represents. -/
theorem val_injective : Function.Injective R.val := by
  intro p q h
  have h' : ((q.1 - p.1 : ℤ) : ℝ) + ((q.2 - p.2 : ℤ) : ℝ) * R.θ = 0 := by
    simp only [val] at h
    push_cast
    linarith
  have h₂ : q.2 - p.2 = 0 := by
    by_contra h₂
    have := (R.irrational.intCast_mul h₂).intCast_add (q.1 - p.1)
    rw [h'] at this
    exact not_irrational_zero this
  rw [h₂, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h'
  exact Prod.ext (by omega) (by omega)

theorem val_lt_of_leB {p q : ℤ × ℤ} (h : R.leB p q = true) (hne : p ≠ q) : R.val p < R.val q :=
  (R.val_le_of_leB h).lt_of_ne (R.val_injective.ne hne)

/-- A lattice point of positive squared absolute value is not `0`. -/
theorem embed_ne_zero {v : Λ} (h : R.leB 0 (R.nsq v) = true) (h' : 0 ≠ R.nsq v) :
    R.embed v ≠ 0 := by
  intro h0
  have := R.val_lt_of_leB h h'
  simp [val_nsq', h0] at this

end Model

/-! ### Squared distances along a line -/

/-- The squared distance to `0` along a line is a quadratic polynomial, with coefficients read off
at the points `0` and `1` of the line and from the direction. -/
theorem norm_add_mul_sq (a u : ℂ) (s : ℝ) :
    ‖a + s * u‖ ^ 2 = ‖u‖ ^ 2 * s ^ 2 + (‖a + u‖ ^ 2 - ‖a‖ ^ 2 - ‖u‖ ^ 2) * s + ‖a‖ ^ 2 := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im]
  ring

/-! ### Lines, boxes and certificates -/

variable {n : ℕ} {Λ : Type} [Add Λ] [Sub Λ] {R : Model n Λ}

/-- The data of an exchange: a line `(P + τ U) / N`, a word, and the two translation lengths. -/
structure Line (R : Model n Λ) where
  /-- The base point of the line, multiplied by `N`. -/
  P : Λ
  /-- The direction of the line, multiplied by `N`. -/
  U : Λ
  /-- The scale. -/
  N : ℕ
  /-- The word. -/
  word : List Syllable
  /-- The length of the segment outside the left disk, by which the other segment moves
  forward. -/
  fwd : ℤ × ℤ
  /-- The length of the segment inside the left disk, by which the other segment moves
  backward. -/
  bwd : ℤ × ℤ

/-- The region `x₀ < X < x₁`, `c₀ ≤ c ≤ c₁`, `y₀ < 2 c + X < y₁`. A missing upper bound stands for
`∞`. -/
structure Box where
  /-- The lower bound of `X`. -/
  x₀ : ℤ × ℤ
  /-- The upper bound of `X`. -/
  x₁ : ℤ × ℤ
  /-- The lower bound of `c`. -/
  c₀ : ℤ × ℤ
  /-- The upper bound of `c`. -/
  c₁ : Option (ℤ × ℤ)
  /-- The lower bound of `Y`. -/
  y₀ : ℤ × ℤ
  /-- The upper bound of `Y`. -/
  y₁ : Option (ℤ × ℤ)

/-- Membership in a box. -/
structure Box.Mem (R : Model n Λ) (b : Box) (X c : ℝ) : Prop where
  x₀ : R.val b.x₀ < X
  x₁ : X < R.val b.x₁
  c₀ : R.val b.c₀ ≤ c
  c₁ : ∀ m ∈ b.c₁, c ≤ R.val m
  y₀ : R.val b.y₀ < 2 * c + X
  y₁ : ∀ m ∈ b.y₁, 2 * c + X < R.val m

/-- Certificates: a tree of cuts of the box and of case distinctions on the position of the
current point, whose branches follow the word. -/
inductive Cert
  /-- The word has been completed and the point has moved by the expected translation. -/
  | done
  /-- Follow the word for the given number of syllables; the checker decides whether they act. -/
  | walk (n : ℕ) (t : Cert)
  /-- Distinguish whether the next syllable acts, and remember the answer. -/
  | test (t₁ t₂ : Cert)
  /-- Cut the box at a value of `X`. -/
  | cutX (m : ℤ × ℤ) (t₁ t₂ : Cert)
  /-- Cut the box at a value of `c`. -/
  | cutC (m : ℤ × ℤ) (t₁ t₂ : Cert)
  /-- Cut the box at a value of `Y = 2 c + X`. -/
  | cutY (m : ℤ × ℤ) (t₁ t₂ : Cert)

/-- The state of the checker: the current point is `(a + τ u) / N`, the syllables `rest` of the
current round of the word are still to be applied, and `mem` lists the disk tests decided by case
distinctions. -/
structure State (Λ : Type) where
  /-- The constant term of the current point. -/
  a : Λ
  /-- The current direction of the line. -/
  u : Λ
  /-- The remaining syllables of the current round. -/
  rest : List Syllable
  /-- The disk tests decided so far. -/
  mem : List (Λ × Λ × Bool)

namespace Line

variable (L : Line R)

/-- The base point relative to the centre of the left disk. -/
def B : Λ := L.P + R.int L.N

/-- The radius at which the left boundary circle cuts the line at `τ = c`. -/
noncomputable def radius (c : ℝ) : ℝ := ‖R.embed L.B + c * R.embed L.U‖ / L.N

/-- The function `F (X, c)` for a point `w + τ u` relative to a centre. -/
noncomputable def F (w u : Λ) (X c : ℝ) : ℝ :=
  ‖R.embed w + (c + X : ℝ) * R.embed u‖ ^ 2 - ‖R.embed L.B + c * R.embed L.U‖ ^ 2

/-- The value `F (x, c)` at a lattice point. -/
def valC (w u : Λ) (x c : ℤ × ℤ) : ℤ × ℤ :=
  R.nsq (w + R.lin u (c + x)) - R.nsq (L.B + R.lin L.U c)

/-- The value `4 F (x, (y - x) / 2)` at a lattice point. -/
def valY (w u : Λ) (x y : ℤ × ℤ) : ℤ × ℤ :=
  R.nsq (R.smul 2 w + R.lin u (y + x)) - R.nsq (R.smul 2 L.B + R.lin L.U (y - x))

theorem val_valC (w u : Λ) (x c : ℤ × ℤ) :
    R.val (L.valC w u x c) = L.F w u (R.val x) (R.val c) := by
  simp [valC, F, R.val_nsq', R.embed_add, R.embed_lin']

theorem val_valY (w u : Λ) (x y : ℤ × ℤ) :
    R.val (L.valY w u x y) = 4 * L.F w u (R.val x) ((R.val y - R.val x) / 2) := by
  have h (a b : ℂ) (s : ℝ) : ‖2 * a + (2 * s : ℝ) * b‖ ^ 2 = 4 * ‖a + s * b‖ ^ 2 := by
    rw [show 2 * a + (2 * s : ℝ) * b = 2 * (a + s * b) by push_cast; ring, norm_mul, mul_pow]
    norm_num
  rw [F, mul_sub, ← h, ← h, valY, R.val_sub, R.val_nsq', R.val_nsq']
  simp only [R.embed_add, R.embed_smul, R.embed_lin', R.val_add, R.val_sub]
  push_cast
  ring_nf

/-- The values at the two ends of a range of a variable: at the ends themselves, or, for an
unbounded range, the value at the lower end and the slope. -/
def ends (f : ℤ × ℤ → ℤ × ℤ) (lo : ℤ × ℤ) : Option (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ)
  | some hi => (f lo, f hi)
  | none => (f lo, f (lo + (1, 0)) - f lo)

/-- The test that a letter acts on the whole box. -/
def insideB (b : Box) (w u : Λ) : Bool :=
  let test (f : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ) (lo : ℤ × ℤ) (hi : Option (ℤ × ℤ)) : Bool :=
    let p := ends (f b.x₀) lo hi
    let q := ends (f b.x₁) lo hi
    R.leB p.1 0 && R.leB p.2 0 && R.leB q.1 0 && R.leB q.2 0
  test (L.valC w u) b.c₀ b.c₁ || test (L.valY w u) b.y₀ b.y₁

/-- The test that a letter acts on no point of the box. -/
def outsideB (b : Box) (w u : Λ) : Bool :=
  let p := ends (L.valY w u b.x₀) b.y₀ b.y₁
  let q := ends (L.valY w u b.x₁) b.y₀ b.y₁
  R.leB 0 p.1 && R.leB 0 p.2 && R.leB 0 q.1 && R.leB 0 q.2 &&
    (decide (p.1 ≠ 0) || decide (q.1 ≠ 0) ||
      b.y₁.isSome && (decide (p.2 ≠ 0) || decide (q.2 ≠ 0)))

/-- The test that the disk test for `w + τ u` was decided before with the answer `s`. -/
def memB (_L : Line R) (mem : List (Λ × Λ × Bool)) (w u : Λ) (s : Bool) : Bool :=
  mem.any fun e ↦ decide (e.2.2 = s) && decide (R.nsq e.1 = R.nsq w) &&
    decide (R.nsq e.2.1 = R.nsq u) && decide (R.nsq (e.1 + e.2.1) = R.nsq (w + u))

/-- The constant term relative to the centre of a syllable. -/
def rel (a : Λ) (s : Bool) : Λ := a - R.int (sideCenter s * L.N)

/-- The state after a syllable that acts. -/
def act (S : State Λ) (l : Syllable) (w : List Syllable) : State Λ :=
  ⟨R.rot^[l.2] (L.rel S.a l.1) + R.int (sideCenter l.1 * L.N), R.rot^[l.2] S.u, w,
    S.mem⟩

/-- The next syllable and the syllables after it; a new round of the word starts when the current
one is completed. -/
def next (S : State Λ) : Option (Syllable × List Syllable) :=
  match S.rest with
  | l :: w => some (l, w)
  | [] => match L.word with
    | l :: w => some (l, w)
    | [] => none

/-- One syllable of the word, if its disk test is decided. -/
def step (b : Box) (S : State Λ) : Option (State Λ) :=
  match L.next S with
  | none => none
  | some (l, w) =>
    if R.nsq S.u = R.nsq L.U then
      if L.insideB b (L.rel S.a l.1) S.u || L.memB S.mem (L.rel S.a l.1) S.u true then
        some (L.act S l w)
      else if L.outsideB b (L.rel S.a l.1) S.u || L.memB S.mem (L.rel S.a l.1) S.u false then
        some { S with rest := w }
      else none
    else none

/-- Several syllables of the word. -/
def walk (b : Box) : ℕ → State Λ → Option (State Λ)
  | 0, S => some S
  | n + 1, S => (L.step b S).bind (walk b n)

end Line

namespace Box

/-- Replace the bounds of `Y` by the bounds that follow from those of `X` and `c`, where these are
better. -/
def tighten (R : Model n Λ) (b : Box) : Box :=
  let y₀ := b.c₀ + b.c₀ + b.x₀
  { b with
    y₀ := if R.leB b.y₀ y₀ then y₀ else b.y₀
    y₁ := match b.c₁, b.y₁ with
      | some c, some y => if R.leB (c + c + b.x₁) y then some (c + c + b.x₁) else some y
      | some c, none => some (c + c + b.x₁)
      | none, y => y }

/-- The box `x₀ < X < x₁`, `c₀ ≤ c ≤ c₁`. -/
def mk' (R : Model n Λ) (x₀ x₁ c₀ : ℤ × ℤ) (c₁ : Option (ℤ × ℤ)) : Box :=
  tighten R ⟨x₀, x₁, c₀, c₁, c₀ + c₀ + x₀, none⟩

end Box

/-- The checker of certificates: `shift` is the expected translation. -/
def Line.check [DecidableEq Λ] (L : Line R) (shift : ℤ × ℤ) : Cert → Box → State Λ → Bool
  | .done, _, S => S.rest.isEmpty && decide (S.a = L.P + R.lin L.U shift) && decide (S.u = L.U)
  | .walk n t, b, S => match L.walk b n S with
    | some S' => L.check shift t b S'
    | none => false
  | .test t₁ t₂, b, S => match L.next S with
    | none => false
    | some (l, w) =>
      L.check shift t₁ b
        { L.act S l w with mem := (L.rel S.a l.1, S.u, true) :: S.mem } &&
      L.check shift t₂ b { S with rest := w, mem := (L.rel S.a l.1, S.u, false) :: S.mem }
  | .cutX m t₁ t₂, b, S =>
    L.check shift t₁ (Box.tighten R { b with x₁ := m }) S &&
      L.check shift t₂ (Box.tighten R { b with x₀ := m }) S
  | .cutC m t₁ t₂, b, S =>
    L.check shift t₁ (Box.tighten R { b with c₁ := some m }) S &&
      L.check shift t₂ (Box.tighten R { b with c₀ := m }) S
  | .cutY m t₁ t₂, b, S =>
    L.check shift t₁ { b with y₁ := some m } S && L.check shift t₂ { b with y₀ := m } S

/-- The state at the beginning of the word. -/
def Line.start (L : Line R) : State Λ := ⟨L.P, L.U, [], []⟩

/-! ### Soundness of the disk tests -/

/-- A quadratic polynomial with nonnegative leading coefficient lies below its chord. -/
theorem quadratic_nonpos {W M A x₀ x₁ X : ℝ} (hW : 0 ≤ W) (h₀ : W * x₀ ^ 2 + M * x₀ + A ≤ 0)
    (h₁ : W * x₁ ^ 2 + M * x₁ + A ≤ 0) (hX₀ : x₀ < X) (hX₁ : X < x₁) :
    W * X ^ 2 + M * X + A ≤ 0 := by
  have hd : 0 < x₁ - x₀ := by linarith
  have h : (x₁ - x₀) * (W * X ^ 2 + M * X + A) = (x₁ - X) * (W * x₀ ^ 2 + M * x₀ + A) +
      (X - x₀) * (W * x₁ ^ 2 + M * x₁ + A) - W * ((x₁ - x₀) * ((X - x₀) * (x₁ - X))) := by ring
  have h' : (x₁ - x₀) * (W * X ^ 2 + M * X + A) ≤ 0 := by
    rw [h]
    have e₁ := mul_nonneg (sub_pos.2 hX₁).le (neg_nonneg.2 h₀)
    have e₂ := mul_nonneg (sub_pos.2 hX₀).le (neg_nonneg.2 h₁)
    have e₃ := mul_nonneg hW (mul_pos hd (mul_pos (sub_pos.2 hX₀) (sub_pos.2 hX₁))).le
    linarith
  exact nonpos_of_mul_nonpos_right h' hd

/-- If the values read off at the ends of a range are nonpositive, an affine function is
nonpositive on the range. -/
theorem ends_nonpos {f : ℤ × ℤ → ℤ × ℤ} {α β : ℝ} (hf : ∀ m, R.val (f m) = α * R.val m + β)
    {lo : ℤ × ℤ} {hi : Option (ℤ × ℤ)} (h₀ : R.leB (Line.ends f lo hi).1 0 = true)
    (h₁ : R.leB (Line.ends f lo hi).2 0 = true) {x : ℝ} (hx₀ : R.val lo ≤ x)
    (hx₁ : ∀ m ∈ hi, x ≤ R.val m) : α * x + β ≤ 0 := by
  have h₀ := R.val_le_of_leB h₀
  have h₁ := R.val_le_of_leB h₁
  cases hi with
  | none =>
    have h1 := R.val_one
    simp only [Line.ends, R.val_sub, hf, R.val_add, R.val_zero, h1] at h₀ h₁
    nlinarith
  | some m =>
    have hm := hx₁ m rfl
    simp only [Line.ends, hf, R.val_zero] at h₀ h₁
    rcases le_total 0 α with h | h <;> nlinarith

/-- If the values read off at the ends of a range are nonnegative, an affine function is
nonnegative on the range, and positive inside it if one of the values read off is not `0`. -/
theorem ends_nonneg {f : ℤ × ℤ → ℤ × ℤ} {α β : ℝ} (hf : ∀ m, R.val (f m) = α * R.val m + β)
    {lo : ℤ × ℤ} {hi : Option (ℤ × ℤ)} (h₀ : R.leB 0 (Line.ends f lo hi).1 = true)
    (h₁ : R.leB 0 (Line.ends f lo hi).2 = true) {x : ℝ} (hx₀ : R.val lo < x)
    (hx₁ : ∀ m ∈ hi, x < R.val m) :
    0 ≤ α * x + β ∧ ((Line.ends f lo hi).1 ≠ 0 ∨ hi.isSome ∧ (Line.ends f lo hi).2 ≠ 0 →
      0 < α * x + β) := by
  have h₀' := R.val_le_of_leB h₀
  have h₁' := R.val_le_of_leB h₁
  have p₀ : (Line.ends f lo hi).1 ≠ 0 → 0 < R.val (Line.ends f lo hi).1 := fun h ↦ by
    simpa using R.val_lt_of_leB h₀ h.symm
  have p₁ : (Line.ends f lo hi).2 ≠ 0 → 0 < R.val (Line.ends f lo hi).2 := fun h ↦ by
    simpa using R.val_lt_of_leB h₁ h.symm
  cases hi with
  | none =>
    have h1 := R.val_one
    simp only [Line.ends, R.val_sub, hf, R.val_add, R.val_zero, h1] at h₀' h₁' p₀ p₁
    refine ⟨by nlinarith, ?_⟩
    rintro (h | h)
    · have := p₀ h
      nlinarith
    · simp at h
  | some m =>
    have hm := hx₁ m rfl
    simp only [Line.ends, hf, R.val_zero] at h₀' h₁' p₀ p₁
    have key : (R.val m - R.val lo) * (α * x + β) =
        (R.val m - x) * (α * R.val lo + β) + (x - R.val lo) * (α * R.val m + β) := by ring
    have hd : 0 < R.val m - R.val lo := by linarith
    have e₀ := mul_nonneg (sub_pos.2 hm).le h₀'
    have e₁ := mul_nonneg (sub_pos.2 hx₀).le h₁'
    refine ⟨nonneg_of_mul_nonneg_right (by rw [key]; positivity) hd, ?_⟩
    rintro (h | ⟨-, h⟩)
    · have := mul_pos (sub_pos.2 hm) (p₀ h)
      exact pos_of_mul_pos_right (by rw [key]; linarith) hd.le
    · have := mul_pos (sub_pos.2 hx₀) (p₁ h)
      exact pos_of_mul_pos_right (by rw [key]; linarith) hd.le

namespace Line

variable (L : Line R)

/-- The function `F` is a polynomial of degree `2` in `X` whose terms in `c²` cancel. -/
theorem exists_F_eq {w u : Λ} (hu : R.nsq u = R.nsq L.U) : ∃ W M M' A : ℝ, 0 ≤ W ∧
    ∀ X c, L.F w u X c = W * X ^ 2 + 2 * W * X * c + M * X + M' * c + A := by
  have hu' : ‖R.embed u‖ ^ 2 = ‖R.embed L.U‖ ^ 2 := by rw [← R.val_nsq', hu, R.val_nsq']
  refine ⟨‖R.embed L.U‖ ^ 2, ‖R.embed w + R.embed u‖ ^ 2 - ‖R.embed w‖ ^ 2 - ‖R.embed L.U‖ ^ 2,
    (‖R.embed w + R.embed u‖ ^ 2 - ‖R.embed w‖ ^ 2) -
      (‖R.embed L.B + R.embed L.U‖ ^ 2 - ‖R.embed L.B‖ ^ 2),
    ‖R.embed w‖ ^ 2 - ‖R.embed L.B‖ ^ 2, by positivity, fun X c ↦ ?_⟩
  rw [F, norm_add_mul_sq, norm_add_mul_sq (R.embed L.B), hu']
  ring

/-- The test that a letter acts on the box is sound. -/
theorem F_nonpos_of_insideB {b : Box} {w u : Λ} (hu : R.nsq u = R.nsq L.U)
    (h : L.insideB b w u = true) {X c : ℝ} (hb : b.Mem R X c) : L.F w u X c ≤ 0 := by
  obtain ⟨W, M, M', A, hW, hF⟩ := L.exists_F_eq (w := w) hu
  simp only [insideB, Bool.or_eq_true, Bool.and_eq_true] at h
  rw [hF]
  rcases h with ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ | ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  · have key (x : ℤ × ℤ) (h : R.leB (ends (L.valC w u x) b.c₀ b.c₁).1 0 = true)
        (h' : R.leB (ends (L.valC w u x) b.c₀ b.c₁).2 0 = true) :=
      ends_nonpos (α := 2 * W * R.val x + M') (β := W * R.val x ^ 2 + M * R.val x + A)
        (fun m ↦ by rw [val_valC, hF]; ring) h h' hb.c₀ hb.c₁
    have := quadratic_nonpos (M := 2 * W * c + M) (A := M' * c + A) hW
      (by linarith [key _ h₁ h₂]) (by linarith [key _ h₃ h₄]) hb.x₀ hb.x₁
    linarith
  · have key (x : ℤ × ℤ) (h : R.leB (ends (L.valY w u x) b.y₀ b.y₁).1 0 = true)
        (h' : R.leB (ends (L.valY w u x) b.y₀ b.y₁).2 0 = true) :=
      ends_nonpos (α := 4 * W * R.val x + 2 * M')
        (β := 4 * M * R.val x - 2 * M' * R.val x + 4 * A)
        (fun m ↦ by rw [val_valY, hF]; ring) h h' hb.y₀.le (fun m hm ↦ (hb.y₁ m hm).le)
    have := quadratic_nonpos (W := 0) (M := 4 * W * (2 * c + X) + 4 * M - 2 * M')
      (A := 2 * M' * (2 * c + X) + 4 * A) le_rfl
      (by linarith [key _ h₁ h₂]) (by linarith [key _ h₃ h₄]) hb.x₀ hb.x₁
    linarith

/-- The test that a letter does not act on the box is sound. -/
theorem F_pos_of_outsideB {b : Box} {w u : Λ} (hu : R.nsq u = R.nsq L.U)
    (h : L.outsideB b w u = true) {X c : ℝ} (hb : b.Mem R X c) : 0 < L.F w u X c := by
  obtain ⟨W, M, M', A, hW, hF⟩ := L.exists_F_eq (w := w) hu
  simp only [outsideB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [hF]
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have key (x : ℤ × ℤ) (h : R.leB 0 (ends (L.valY w u x) b.y₀ b.y₁).1 = true)
      (h' : R.leB 0 (ends (L.valY w u x) b.y₀ b.y₁).2 = true) :=
    ends_nonneg (α := 4 * W * R.val x + 2 * M') (β := 4 * M * R.val x - 2 * M' * R.val x + 4 * A)
      (fun m ↦ by rw [val_valY, hF]; ring) h h' hb.y₀ hb.y₁
  obtain ⟨p₀, p₀'⟩ := key _ h₁ h₂
  obtain ⟨p₁, p₁'⟩ := key _ h₃ h₄
  set f₀ := (4 * W * R.val b.x₀ + 2 * M') * (2 * c + X) +
    (4 * M * R.val b.x₀ - 2 * M' * R.val b.x₀ + 4 * A)
  set f₁ := (4 * W * R.val b.x₁ + 2 * M') * (2 * c + X) +
    (4 * M * R.val b.x₁ - 2 * M' * R.val b.x₁ + 4 * A)
  have e₀ : 0 < X - R.val b.x₀ := sub_pos.2 hb.x₀
  have e₁ : 0 < R.val b.x₁ - X := sub_pos.2 hb.x₁
  have hsum : 0 < (R.val b.x₁ - X) * f₀ + (X - R.val b.x₀) * f₁ := by
    have : 0 < f₀ ∨ 0 < f₁ := by tauto
    rcases this with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos e₁ h) (mul_nonneg e₀.le p₁)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg e₁.le p₀) (mul_pos e₀ h)
  have hid : (R.val b.x₁ - X) * f₀ + (X - R.val b.x₀) * f₁ = (R.val b.x₁ - R.val b.x₀) *
      (4 * (W * X ^ 2 + 2 * W * X * c + M * X + M' * c + A)) := by
    simp only [f₀, f₁]; ring
  rw [hid] at hsum
  have := pos_of_mul_pos_right hsum (by linarith)
  linarith

/-- The answers remembered in `mem` are correct at the point `(X, c)`. -/
def MemOK (mem : List (Λ × Λ × Bool)) (X c : ℝ) : Prop :=
  ∀ e ∈ mem, if e.2.2 then L.F e.1 e.2.1 X c ≤ 0 else 0 < L.F e.1 e.2.1 X c

/-- A remembered answer applies to the current test. -/
theorem of_memB {mem : List (Λ × Λ × Bool)} {X c : ℝ} (hm : L.MemOK mem X c) {w u : Λ}
    {s : Bool} (h : L.memB mem w u s = true) :
    if s then L.F w u X c ≤ 0 else 0 < L.F w u X c := by
  simp only [memB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, he, ⟨⟨hs, h₁⟩, h₂⟩, h₃⟩ := h
  have hF : L.F w u X c = L.F e.1 e.2.1 X c := by
    have h₁ := congrArg R.val h₁
    have h₂ := congrArg R.val h₂
    have h₃ := congrArg R.val h₃
    simp only [R.val_nsq', R.embed_add] at h₁ h₂ h₃
    rw [F, F, norm_add_mul_sq, norm_add_mul_sq (R.embed e.1), h₁, h₂, h₃]
  rw [hF, ← hs]
  exact hm e he

/-! ### Soundness of the checker -/

/-- The point of the plane that a state stands for. -/
noncomputable def point (a u : Λ) (τ : ℝ) : ℂ := (R.embed a + τ * R.embed u) / L.N

/-- The distance of a point to a centre. -/
theorem norm_point_sub (hN : L.N ≠ 0) (a u : Λ) (s : Bool) (τ : ℝ) :
    ‖L.point a u τ - sideCenter s‖ = ‖R.embed (L.rel a s) + τ * R.embed u‖ / L.N := by
  have hN' : (L.N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h : L.point a u τ - sideCenter s = (R.embed (L.rel a s) + τ * R.embed u) / L.N := by
    simp only [point, rel, R.embed_sub]
    rw [R.embed_int]
    push_cast
    field_simp
    ring
  rw [h, norm_div, Complex.norm_natCast]

/-- A point lies in the disk of a syllable exactly when `F` is nonpositive. -/
theorem norm_point_sub_le_iff (hN : L.N ≠ 0) (a u : Λ) (s : Bool) (X c : ℝ) :
    ‖L.point a u (c + X) - sideCenter s‖ ≤ L.radius c ↔ L.F (L.rel a s) u X c ≤ 0 := by
  have hN' : (0 : ℝ) < L.N := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [L.norm_point_sub hN, radius, div_le_div_iff_of_pos_right hN', F, sub_nonpos,
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]

/-- Iterated rotation. -/
theorem embed_iterate_rot (i : ℕ) (v : Λ) :
    R.embed (R.rot^[i] v) = exp (-(2 * π * I / n)) ^ i * R.embed v := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', R.embed_rot, ih]; ring

/-- A syllable that acts. -/
theorem sylPerm_point_of_nonpos (hN : L.N ≠ 0) (S : State Λ) (l : Syllable) (w : List Syllable)
    {X c : ℝ} (h : L.F (L.rel S.a l.1) S.u X c ≤ 0) :
    sylPerm n (L.radius c) l (L.point S.a S.u (c + X)) =
      L.point (L.act S l w).a (L.act S l w).u (c + X) := by
  have hN' : (L.N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hs (s : Bool) : R.embed (R.int (sideCenter s * L.N)) = sideCenter s * L.N := by
    simp [R.embed_int]
  rw [sylPerm_of_mem ((L.norm_point_sub_le_iff hN _ _ _ _ _).2 h)]
  simp only [act, point, rel, R.embed_add, embed_iterate_rot, R.embed_sub, hs]
  field_simp
  ring

/-- A syllable that does not act. -/
theorem sylPerm_point_of_pos (hN : L.N ≠ 0) (S : State Λ) (l : Syllable) {X c : ℝ}
    (h : 0 < L.F (L.rel S.a l.1) S.u X c) :
    sylPerm n (L.radius c) l (L.point S.a S.u (c + X)) = L.point S.a S.u (c + X) :=
  sylPerm_of_notMem (not_le.1 fun h' ↦ h.not_ge ((L.norm_point_sub_le_iff hN _ _ _ _ _).1 h'))

/-- The point `z` reaches `z'` after the syllables `rest` and then some rounds of the word. -/
def Reaches (r : ℝ) (rest : List Syllable) (z z' : ℂ) : Prop :=
  ∃ k : ℕ, (wordPerm n r L.word ^ k) (wordPerm n r rest z) = z'

/-- One syllable of the word, across the start of a new round. -/
theorem Reaches.of_next {r : ℝ} {S : State Λ} {l : Syllable} {w : List Syllable}
    (hn : L.next S = some (l, w)) {z z' : ℂ} (h : L.Reaches r w (sylPerm n r l z) z') :
    L.Reaches r S.rest z z' := by
  obtain ⟨k, hk⟩ := h
  unfold next at hn
  split at hn
  · next l' w' hr =>
    obtain ⟨rfl, rfl⟩ : l' = l ∧ w' = w := by simpa using hn
    exact ⟨k, by rw [hr]; exact hk⟩
  · next hr =>
    split at hn
    · next l' w' hw =>
      obtain ⟨rfl, rfl⟩ : l' = l ∧ w' = w := by simpa using hn
      have hz : wordPerm n r L.word z = wordPerm n r w' (sylPerm n r l' z) := by rw [hw]; rfl
      exact ⟨k + 1, by rw [hr, pow_succ, Perm.mul_apply, ← hk, ← hz]; rfl⟩
    · simp at hn

/-- One decided syllable is sound. -/
theorem reaches_of_step (hN : L.N ≠ 0) {b : Box} {S S' : State Λ} {X c : ℝ} (hb : b.Mem R X c)
    (hm : L.MemOK S.mem X c) (h : L.step b S = some S') : L.MemOK S'.mem X c ∧ ∀ z',
      L.Reaches (L.radius c) S'.rest (L.point S'.a S'.u (c + X)) z' →
        L.Reaches (L.radius c) S.rest (L.point S.a S.u (c + X)) z' := by
  unfold step at h
  split at h
  · simp at h
  next l w hn =>
  split_ifs at h with hu h₁ h₂
  · have hF : L.F (L.rel S.a l.1) S.u X c ≤ 0 := by
      rcases Bool.or_eq_true_iff.1 h₁ with h₁ | h₁
      · exact L.F_nonpos_of_insideB hu h₁ hb
      · simpa using L.of_memB hm h₁
    obtain rfl := Option.some.inj h
    refine ⟨hm, fun z' hz ↦ Reaches.of_next L hn ?_⟩
    rw [L.sylPerm_point_of_nonpos hN S l w hF]
    exact hz
  · have hF : 0 < L.F (L.rel S.a l.1) S.u X c := by
      rcases Bool.or_eq_true_iff.1 h₂ with h₂ | h₂
      · exact L.F_pos_of_outsideB hu h₂ hb
      · simpa using L.of_memB hm h₂
    obtain rfl := Option.some.inj h
    refine ⟨hm, fun z' hz ↦ Reaches.of_next L hn ?_⟩
    rw [L.sylPerm_point_of_pos hN S l hF]
    exact hz

/-- Several decided syllables are sound. -/
theorem reaches_of_walk (hN : L.N ≠ 0) {b : Box} {X c : ℝ} (hb : b.Mem R X c) (n : ℕ)
    {S S' : State Λ} (hm : L.MemOK S.mem X c) (h : L.walk b n S = some S') :
    L.MemOK S'.mem X c ∧ ∀ z', L.Reaches (L.radius c) S'.rest (L.point S'.a S'.u (c + X)) z' →
      L.Reaches (L.radius c) S.rest (L.point S.a S.u (c + X)) z' := by
  induction n generalizing S with
  | zero =>
    obtain rfl := Option.some.inj h
    exact ⟨hm, fun _ ↦ id⟩
  | succ n ih =>
    obtain ⟨S₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hm₁, H₁⟩ := L.reaches_of_step hN hb hm h₁
    obtain ⟨hm₂, H₂⟩ := ih hm₁ h₂
    exact ⟨hm₂, fun z' hz ↦ H₁ z' (H₂ z' hz)⟩

end Line

/-- The bounds computed by `TDCSG.InfiniteOrder.Box.tighten` hold. -/
theorem Box.Mem.tighten {b : Box} {X c : ℝ} (h : b.Mem R X c) : (b.tighten R).Mem R X c := by
  refine ⟨h.x₀, h.x₁, h.c₀, h.c₁, ?_, ?_⟩
  · simp only [Box.tighten]
    split_ifs
    · simp only [R.val_add]; linarith [h.x₀, h.c₀]
    · exact h.y₀
  · intro m hm
    have hc := h.c₁
    have hy := h.y₁
    have hx := h.x₁
    simp only [Box.tighten] at hm
    split at hm
    · next c' y' e₁ e₂ =>
      have := hc c' (by rw [e₁]; rfl)
      split_ifs at hm
      · obtain rfl : c' + c' + b.x₁ = m := by simpa using hm
        simp only [R.val_add]; linarith
      · exact hy m (by rw [e₂]; exact hm)
    · next c' e₁ e₂ =>
      have := hc c' (by rw [e₁]; rfl)
      obtain rfl : c' + c' + b.x₁ = m := by simpa using hm
      simp only [R.val_add]; linarith
    · exact hy m hm

/-- The points avoided by the cuts of a certificate: neither `X` nor `2 c + X` lies in `ℤ[φ]`. -/
def Generic (R : Model n Λ) (X c : ℝ) : Prop := ∀ m : ℤ × ℤ, X ≠ R.val m ∧ 2 * c + X ≠ R.val m

/-- The checker is sound. -/
theorem Line.reaches_of_check [DecidableEq Λ] (L : Line R) (hN : L.N ≠ 0) (shift : ℤ × ℤ)
    (t : Cert) {b : Box} {S : State Λ} (h : L.check shift t b S = true) {X c : ℝ} (hb : b.Mem R X c)
    (hg : Generic R X c)
    (hm : L.MemOK S.mem X c) :
    L.Reaches (L.radius c) S.rest (L.point S.a S.u (c + X))
      (L.point L.P L.U (c + X + R.val shift)) := by
  induction t generalizing b S with
  | done =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    refine ⟨0, ?_⟩
    rw [h₁, h₂, h₃]
    simp only [pow_zero, wordPerm, Perm.one_apply, point, R.embed_add, R.embed_lin']
    push_cast
    ring
  | walk n t ih =>
    simp only [check] at h
    split at h
    · next S' hS =>
      obtain ⟨hm', H⟩ := L.reaches_of_walk hN hb n hm hS
      exact H _ (ih h hb hm')
    · simp at h
  | test t₁ t₂ ih₁ ih₂ =>
    simp only [check] at h
    split at h
    · simp at h
    next l w hn =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    refine Line.Reaches.of_next L hn ?_
    rcases le_or_gt (L.F (L.rel S.a l.1) S.u X c) 0 with hF | hF
    · rw [L.sylPerm_point_of_nonpos hN S l w hF]
      exact ih₁ h₁ hb (List.forall_mem_cons.2 ⟨by simpa using hF, hm⟩)
    · rw [L.sylPerm_point_of_pos hN S l hF]
      exact ih₂ h₂ hb (List.forall_mem_cons.2 ⟨by simpa using hF, hm⟩)
  | cutX m t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    rcases lt_or_gt_of_ne (hg m).1 with hx | hx
    · exact ih₁ h₁ (Box.Mem.tighten ⟨hb.x₀, hx, hb.c₀, hb.c₁, hb.y₀, hb.y₁⟩) hm
    · exact ih₂ h₂ (Box.Mem.tighten ⟨hx, hb.x₁, hb.c₀, hb.c₁, hb.y₀, hb.y₁⟩) hm
  | cutC m t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    rcases le_total c (R.val m) with hx | hx
    · exact ih₁ h₁ (Box.Mem.tighten ⟨hb.x₀, hb.x₁, hb.c₀, by simpa using hx, hb.y₀, hb.y₁⟩) hm
    · exact ih₂ h₂ (Box.Mem.tighten ⟨hb.x₀, hb.x₁, hx, hb.c₁, hb.y₀, hb.y₁⟩) hm
  | cutY m t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    rcases lt_or_gt_of_ne (hg m).2 with hx | hx
    · exact ih₁ h₁ ⟨hb.x₀, hb.x₁, hb.c₀, hb.c₁, hb.y₀, by simpa using hx⟩ hm
    · exact ih₂ h₂ ⟨hb.x₀, hb.x₁, hb.c₀, hb.c₁, hx, hb.y₁⟩ hm

/-- A checked certificate for the segment `x₀ < X < x₁` and `c₀ ≤ c ≤ c₁` gives, for every generic
point of the segment, a power of the word that translates it by `shift`. -/
theorem Line.exists_pow_of_check [DecidableEq Λ] (L : Line R) (hN : L.N ≠ 0)
    {shift x₀ x₁ c₀ : ℤ × ℤ} {c₁ : Option (ℤ × ℤ)} {t : Cert}
    (h : L.check shift t (Box.mk' R x₀ x₁ c₀ c₁) L.start = true)
    {X c : ℝ} (hX₀ : R.val x₀ < X) (hX₁ : X < R.val x₁) (hc₀ : R.val c₀ ≤ c)
    (hc₁ : ∀ m ∈ c₁, c ≤ R.val m) (hg : Generic R X c) :
    ∃ k : ℕ, (wordPerm n (L.radius c) L.word ^ k) (L.point L.P L.U (c + X)) =
      L.point L.P L.U (c + X + R.val shift) :=
  L.reaches_of_check hN shift t h
    (Box.Mem.tighten ⟨hX₀, hX₁, hc₀, hc₁, by simp only [R.val_add]; linarith, by simp⟩) hg
    (by simp [MemOK, start])

/-- **Exchange certificates give elements of infinite order.** Suppose two certificates show that
powers of the word exchange the two segments of the line adjacent to `τ = c + d`, for all `c` in a
range, and that the ratio of the lengths of the segments is irrational. Then the word has infinite
order at every radius that belongs to a `c` in the range. -/
theorem Line.orderOf_wordPerm [DecidableEq Λ] (L : Line R) (hN : L.N ≠ 0) (hU : R.embed L.U ≠ 0)
    (hfwd : 0 < R.val L.fwd) (hbwd : 0 < R.val L.bwd)
    (hirr : Irrational (R.val L.bwd / R.val L.fwd))
    {d c₀ : ℤ × ℤ} {c₁ : Option (ℤ × ℤ)} {t t' : Cert}
    (h : L.check L.fwd t (Box.mk' R (d - L.bwd) d c₀ c₁) L.start = true)
    (h' : L.check (-L.bwd) t' (Box.mk' R d (d + L.fwd) c₀ c₁) L.start = true)
    {c : ℝ} (hc₀ : R.val c₀ ≤ c) (hc₁ : ∀ m ∈ c₁, c ≤ R.val m) :
    orderOf (wordPerm n (L.radius c) L.word) = 0 := by
  have hN' : (L.N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hfC : (R.val L.fwd : ℂ) ≠ 0 := by exact_mod_cast hfwd.ne'
  have hpt (u : ℝ) : L.point L.P L.U (c + R.val d) + u * (R.val L.fwd * R.embed L.U / L.N) =
      L.point L.P L.U (c + (R.val d + u * R.val L.fwd)) := by
    simp only [point]
    push_cast
    ring
  have hbad : {u : ℝ | ¬Generic R (R.val d + u * R.val L.fwd) c}.Countable := by
    have : {u : ℝ | ¬Generic R (R.val d + u * R.val L.fwd) c} ⊆
        ⋃ m : ℤ × ℤ, {(R.val m - R.val d) / R.val L.fwd,
          (R.val m - R.val d - 2 * c) / R.val L.fwd} := by
      intro u hu
      simp only [Generic, Set.mem_ofPred_eq, not_forall, not_and_or, not_not] at hu
      obtain ⟨m, hm⟩ := hu
      refine Set.mem_iUnion.2 ⟨m, ?_⟩
      rcases hm with hm | hm
      · exact Or.inl (by rw [eq_div_iff hfwd.ne']; linarith)
      · exact Or.inr (by rw [Set.mem_singleton_iff, eq_div_iff hfwd.ne']; linarith)
    exact (Set.countable_iUnion fun m ↦ (Set.toFinite _).countable).mono this
  refine orderOf_eq_zero_of_exchange (p := L.point L.P L.U (c + R.val d))
    (V := R.val L.fwd * R.embed L.U / L.N) (div_ne_zero (mul_ne_zero hfC hU) hN')
    (div_pos hbwd hfwd) hirr hbad ?_ ?_
  · intro u hu hgen
    have hX : -R.val L.bwd < u * R.val L.fwd := by
      have := hu.1
      rwa [← neg_div, div_lt_iff₀ hfwd] at this
    have hX' : u * R.val L.fwd < 0 := mul_neg_of_neg_of_pos hu.2 hfwd
    obtain ⟨k, hk⟩ := L.exists_pow_of_check hN h (X := R.val d + u * R.val L.fwd) (c := c)
      (by rw [R.val_sub]; linarith) (by linarith) hc₀ hc₁ (not_not.1 hgen)
    refine ⟨k, ?_⟩
    rw [hpt, hpt, hk]
    congr 1
    ring
  · intro u hu hgen
    have hX : 0 < u * R.val L.fwd := mul_pos hu.1 hfwd
    have hX' : u * R.val L.fwd < R.val L.fwd := by nlinarith [hu.2]
    obtain ⟨k, hk⟩ := L.exists_pow_of_check hN h' (X := R.val d + u * R.val L.fwd) (c := c)
      (by linarith) (by rw [R.val_add]; linarith) hc₀ hc₁ (not_not.1 hgen)
    refine ⟨k, ?_⟩
    rw [hpt, hpt, hk]
    congr 1
    rw [R.val_neg, sub_mul, div_mul_cancel₀ _ hfwd.ne']
    ring

/-! ### The radii on a line -/

/-- The radius depends continuously on the cut. -/
theorem Line.continuous_radius (L : Line R) : Continuous L.radius := by
  unfold Line.radius
  fun_prop

/-- The squared radius at a lattice point of the line. -/
theorem Line.radius_val_sq (L : Line R) (m : ℤ × ℤ) :
    L.radius (R.val m) ^ 2 = R.val (R.nsq (L.B + R.lin L.U m)) / L.N ^ 2 := by
  rw [Line.radius, div_pow, R.val_nsq', R.embed_add, R.embed_lin']

/-- Every radius between those at the two ends of a range of cuts is attained in the range. -/
theorem Line.exists_radius_eq (L : Line R) {c₀ c₁ : ℤ × ℤ} (h : R.leB c₀ c₁ = true) {r : ℝ}
    (hr : 0 ≤ r) (h₀ : R.val (R.nsq (L.B + R.lin L.U c₀)) / L.N ^ 2 ≤ r ^ 2)
    (h₁ : r ^ 2 ≤ R.val (R.nsq (L.B + R.lin L.U c₁)) / L.N ^ 2) :
    ∃ c, R.val c₀ ≤ c ∧ c ≤ R.val c₁ ∧ L.radius c = r := by
  have hpos (c : ℝ) : 0 ≤ L.radius c := by unfold Line.radius; positivity
  rw [← L.radius_val_sq] at h₀ h₁
  obtain ⟨c, hc, rfl⟩ := intermediate_value_Icc (R.val_le_of_leB h) L.continuous_radius.continuousOn
    ⟨(pow_le_pow_iff_left₀ (hpos _) hr two_ne_zero).1 h₀,
      (pow_le_pow_iff_left₀ hr (hpos _) two_ne_zero).1 h₁⟩
  exact ⟨c, hc.1, hc.2, rfl⟩

/-- Every radius at least the one at `c₀` is attained at some `c ≥ c₀`. -/
theorem Line.exists_radius_eq_of_le (L : Line R) (hN : L.N ≠ 0) (hU : R.embed L.U ≠ 0) {c₀ : ℤ × ℤ}
    {r : ℝ} (hr : 0 ≤ r) (h₀ : R.val (R.nsq (L.B + R.lin L.U c₀)) / L.N ^ 2 ≤ r ^ 2) :
    ∃ c, R.val c₀ ≤ c ∧ L.radius c = r := by
  have hpos (c : ℝ) : 0 ≤ L.radius c := by unfold Line.radius; positivity
  rw [← L.radius_val_sq] at h₀
  have hN' : (0 : ℝ) < L.N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hU' : 0 < ‖R.embed L.U‖ := norm_pos_iff.2 hU
  set M := max (R.val c₀) ((r * L.N + ‖R.embed L.B‖) / ‖R.embed L.U‖) with hM
  have hM₁ : r * L.N + ‖R.embed L.B‖ ≤ M * ‖R.embed L.U‖ :=
    (div_le_iff₀ hU').1 (le_max_right _ _)
  have hr' : r ≤ L.radius M := by
    rw [Line.radius, le_div_iff₀ hN']
    have h1 : ‖(M : ℂ) * R.embed L.U‖ ≤ ‖R.embed L.B + M * R.embed L.U‖ + ‖R.embed L.B‖ := by
      simpa using norm_sub_le (R.embed L.B + M * R.embed L.U) (R.embed L.B)
    have h2 : M * ‖R.embed L.U‖ ≤ ‖(M : ℂ) * R.embed L.U‖ := by
      rw [norm_mul, norm_real]
      exact mul_le_mul_of_nonneg_right (Real.le_norm_self M) hU'.le
    linarith
  obtain ⟨c, hc, rfl⟩ := intermediate_value_Icc (le_max_left _ _) L.continuous_radius.continuousOn
    ⟨(pow_le_pow_iff_left₀ (hpos _) hr two_ne_zero).1 h₀, hr'⟩
  exact ⟨c, hc.1, rfl⟩

/-! ### Elements of infinite order on ranges of radii -/

/-- Two pairs of integers that are not proportional represent numbers of irrational ratio. -/
theorem Model.irrational_div (R : Model n Λ) {p q : ℤ × ℤ} (h : p.1 * q.2 ≠ p.2 * q.1) :
    Irrational (R.val p / R.val q) := by
  have hq : R.val q ≠ 0 := by
    rw [← R.val_zero]
    exact R.val_injective.ne (by rintro rfl; simp at h)
  rintro ⟨s, hs⟩
  rw [eq_div_iff hq] at hs
  simp only [val] at hs
  by_cases h₂ : (p.2 : ℚ) - s * q.2 = 0
  · have h₂' : (p.2 : ℝ) = s * q.2 := by exact_mod_cast sub_eq_zero.1 h₂
    have h₁' : (p.1 : ℝ) = s * q.1 := by rw [h₂'] at hs; linarith
    refine h ?_
    have : (p.1 * q.2 : ℝ) = p.2 * q.1 := by rw [h₁', h₂']; ring
    exact_mod_cast this
  · refine R.irrational ⟨(s * q.1 - p.1) / (p.2 - s * q.2), ?_⟩
    have h₂' : (p.2 : ℝ) - s * q.2 ≠ 0 := by exact_mod_cast h₂
    push_cast
    rw [div_eq_iff h₂']
    linarith

/-- The squared radius, multiplied by `N ^ 2`, at which the left boundary circle cuts the line at
`τ = c`. -/
def Line.radiusSq (L : Line R) (c : ℤ × ℤ) : ℤ × ℤ := R.nsq (L.B + R.lin L.U c)

/-- The conditions on the data of a line that do not depend on the word: the scale and the
direction are not `0`, the lengths of the segments are positive and their ratio is irrational. -/
def Line.proper (L : Line R) : Bool :=
  decide (L.N ≠ 0) && R.leB 0 (R.nsq L.U) && decide (0 ≠ R.nsq L.U) && R.leB 0 L.fwd &&
    R.leB 0 L.bwd && decide (L.bwd.1 * L.fwd.2 ≠ L.bwd.2 * L.fwd.1)

/-- The version of `TDCSG.InfiniteOrder.Line.orderOf_wordPerm` in which all conditions are
checks. -/
theorem Line.orderOf_of_proper [DecidableEq Λ] (L : Line R) (hL : L.proper = true)
    {d c₀ : ℤ × ℤ} {c₁ : Option (ℤ × ℤ)} {t t' : Cert}
    (h : L.check L.fwd t (Box.mk' R (d - L.bwd) d c₀ c₁) L.start = true)
    (h' : L.check (-L.bwd) t' (Box.mk' R d (d + L.fwd) c₀ c₁) L.start = true)
    {c : ℝ} (hc₀ : R.val c₀ ≤ c) (hc₁ : ∀ m ∈ c₁, c ≤ R.val m) :
    orderOf (wordPerm n (L.radius c) L.word) = 0 := by
  simp only [proper, Bool.and_eq_true, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨hN, hU⟩, hU'⟩, hf⟩, hb⟩, hirr⟩ := hL
  have hf' : 0 ≠ L.fwd := by rintro h0; rw [← h0] at hirr; simp at hirr
  have hb' : 0 ≠ L.bwd := by rintro h0; rw [← h0] at hirr; simp at hirr
  exact L.orderOf_wordPerm hN (R.embed_ne_zero hU hU') (by simpa using R.val_lt_of_leB hf hf')
    (by simpa using R.val_lt_of_leB hb hb') (R.irrational_div hirr) h h' hc₀ hc₁

/-- Two certificates for a bounded range of cuts give an element of infinite order at every radius
of an interval. -/
theorem Line.orderOf_of_mem_range [DecidableEq Λ] (L : Line R) (hL : L.proper = true)
    {d c₀ c₁ : ℤ × ℤ} {t t' : Cert} (hc : R.leB c₀ c₁ = true)
    (h : L.check L.fwd t (Box.mk' R (d - L.bwd) d c₀ (some c₁)) L.start = true)
    (h' : L.check (-L.bwd) t' (Box.mk' R d (d + L.fwd) c₀ (some c₁)) L.start = true)
    {r : ℝ} (hr : 0 ≤ r) (h₀ : R.val (L.radiusSq c₀) / L.N ^ 2 ≤ r ^ 2)
    (h₁ : r ^ 2 ≤ R.val (L.radiusSq c₁) / L.N ^ 2) :
    orderOf (wordPerm n r L.word) = 0 := by
  obtain ⟨c, hc₀, hc₁, rfl⟩ := L.exists_radius_eq hc hr h₀ h₁
  exact L.orderOf_of_proper hL h h' hc₀ (by simpa using hc₁)

/-- Two certificates for an unbounded range of cuts give an element of infinite order at every
sufficiently large radius. -/
theorem Line.orderOf_of_le [DecidableEq Λ] (L : Line R) (hL : L.proper = true)
    {d c₀ : ℤ × ℤ} {t t' : Cert}
    (h : L.check L.fwd t (Box.mk' R (d - L.bwd) d c₀ none) L.start = true)
    (h' : L.check (-L.bwd) t' (Box.mk' R d (d + L.fwd) c₀ none) L.start = true)
    {r : ℝ} (hr : 0 ≤ r) (h₀ : R.val (L.radiusSq c₀) / L.N ^ 2 ≤ r ^ 2) :
    orderOf (wordPerm n r L.word) = 0 := by
  have hL' := hL
  simp only [proper, Bool.and_eq_true, decide_eq_true_eq] at hL'
  obtain ⟨c, hc₀, rfl⟩ := L.exists_radius_eq_of_le hL'.1.1.1.1.1
    (R.embed_ne_zero hL'.1.1.1.1.2 hL'.1.1.1.2) hr h₀
  exact L.orderOf_of_proper hL h h' hc₀ (by simp)

end TDCSG.InfiniteOrder

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Cut
public import TDCSG.Walls.GoldenIsotropyGerm
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Order-ten Taylor records

Each positive degree has eleven orthogonal labels, zero and the tenth roots of unity.
The incidence tensor imposes compatibility along every strict motion between marked
sites. On the earlier cores the order of the return slopes determines the cut ranks.
-/

@[expose] public section

open TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Supercritical.GoldenIsotropy

namespace TDCSG.Tensor.Taylor

noncomputable section

/-- Alphabet of one Taylor coefficient. -/
def Label := {u : ℂ // u = 0 ∨ u ^ 10 = 1}

/-- Slot `j` is the coefficient of degree `j.val + 1`. -/
abbrev Record (D : ℕ) := Fin D → Label

/-- Coordinates free to vary in a record with return order `h`. -/
abbrev Free (D h : ℕ) := {j : Fin D // h ∣ j.val + 1} → Label

open Classical in
/-- The exceptional orbit multiplicity, with order one on the regular locus. -/
def order (r : ℝ) (x : ℂ) : ℕ :=
  if h : ∃ i, x ∈ orbit 10 10 r r (seed i) then multiplicity h.choose else 1

variable {F : Type*} (r : ℝ) (z : F → ℂ) (D : ℕ)

/-- The sample restricts the endpoints, with no restriction on intermediate sites. -/
def related : Setoid F where
  r i j := Nonempty (Motion 10 r (z i) (z j))
  iseqv := ⟨fun i ↦ ⟨Motion.refl ..⟩, fun ⟨m⟩ ↦ ⟨m.symm (by decide)⟩,
    fun ⟨m⟩ ⟨n⟩ ↦ ⟨m.trans n⟩⟩

/-- Nonempty intersections of the full strict orbits with the sample. -/
abbrev Component := Quotient (related r z)

/-- The component of a marked site. -/
abbrev classOf : F → Component r z := Quotient.mk (related r z)

/-- Return order at a representative of the component. -/
def period (c : Component r z) := order r (z c.out)

/-- All arrows, including every loop, act by pullback along their inverse. -/
def Compatible (a : F → Record D) : Prop :=
  ∀ i k, ∀ m : Motion 10 r (z i) (z k), ∀ j : Fin D,
    (a k j).val = (a i j).val * m.slope⁻¹ ^ (j.val + 1)

open Classical in
/-- Unit amplitude on compatible assignments, in the full orthogonal record bases. -/
def tensor (a : F → Record D) : ℂ := if Compatible r z D a then 1 else 0

/-- Enumeration by the tenth roots of unity and zero. -/
def labelEquiv : Label ≃ ↥(insert (0 : ℂ) (Polynomial.nthRootsFinset 10 (1 : ℂ))) := by
  unfold Label
  apply Equiv.subtypeEquivProp
  funext u
  exact propext (by rw [Finset.mem_insert, Polynomial.mem_nthRootsFinset (by decide)])

instance : Fintype Label := Fintype.ofEquiv _ labelEquiv.symm

instance : Zero Label := ⟨⟨0, .inl rfl⟩⟩

instance : Inhabited Label := ⟨0⟩

theorem card_label : Fintype.card Label = 11 := by
  rw [Fintype.card_congr labelEquiv, Fintype.card_coe, Finset.card_insert_of_notMem,
    (Complex.isPrimitiveRoot_exp 10 (by decide)).card_nthRootsFinset]
  rw [Polynomial.mem_nthRootsFinset (by decide)]
  norm_num

theorem card_free (h : ℕ) : Fintype.card (Free D h) = 11 ^ (D / h) := by
  unfold Free
  rw [Fintype.card_fun, card_label, Fintype.card_subtype, ← Nat.card_multiples]
  congr 1
  refine Finset.card_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ e ↦ Fin.ext e) ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩
  · intro j hj
    obtain ⟨hj, hd⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩

variable {r D} {x y w : ℂ}

theorem order_cases (r : ℝ) (x : ℂ) :
    order r x = 1 ∨ order r x = 2 ∨ order r x = 5 ∨ order r x = 10 := by
  unfold order
  split
  next h =>
    generalize h.choose = i
    fin_cases i <;> decide
  next => exact .inl rfl

theorem order_of_mem (hx : x ∈ earlierCore r) {i : Fin 6}
    (hi : x ∈ orbit 10 10 r r (seed i)) :
    order r x = Supercritical.GoldenIsotropy.multiplicity i := by
  obtain ⟨_, ht, ht', -⟩ := hx
  have h : ∃ i, x ∈ orbit 10 10 r r (seed i) := ⟨i, hi⟩
  rw [order, dite_eq_left h]
  congr 1
  exact by_contra fun hn ↦ Set.disjoint_left.mp
    ((six_orbits (ht.trans ht'.le)).2.1 hn) h.choose_spec hi

theorem order_motion (hx : x ∈ earlierCore r) (m : Motion 10 r x y) :
    order r y = order r x := by
  obtain ⟨hy, hm⟩ := (motion_nonempty_iff hx).mp ⟨m⟩
  by_cases h : ∃ i, x ∈ orbit 10 10 r r (seed i)
  · obtain ⟨i, hi⟩ := h
    exact (order_of_mem hy ((orbit_eq_of_mem hi).subset hm)).trans (order_of_mem hx hi).symm
  · have h' : ¬∃ i, y ∈ orbit 10 10 r r (seed i) := by
      rintro ⟨i, hi⟩
      exact h ⟨i, (orbit_eq_of_mem hi).subset ((orbit_eq_of_mem hm).symm.subset
        (mem_orbit_self ..))⟩
    rw [order, dite_eq_right h', order, dite_eq_right h]

/-- Every root of the indicated order occurs as a strict return slope. -/
theorem loop_order_iff (hx : x ∈ earlierCore r) (u : ℂ) :
    (∃ m : Motion 10 r x x, m.slope = u) ↔ u ^ order r x = 1 := by
  by_cases h : ∃ i, x ∈ orbit 10 10 r r (seed i)
  · obtain ⟨i, hi⟩ := h
    rw [order_of_mem hx hi, loop_iff hx i hi]
  rw [order, dite_eq_right h, pow_one, motion_iff hx, and_iff_right hx]
  obtain ⟨t, ht, ht', hx⟩ := hx
  exact (six_orbits (ht.trans ht'.le)).2.2.2 x (core_mono ht'.le hx) (not_exists.mp h) u

/-- Transport of the entire record, including the slots that loops may force to zero. -/
def move (m : Motion 10 r x y) (a : Record D) : Record D := fun j ↦
  ⟨(a j).val * m.slope⁻¹ ^ (j.val + 1), by
    rcases (a j).property with h | h
    · exact .inl (by rw [h, zero_mul])
    · exact .inr (by rw [mul_pow, h, one_mul, pow_right_comm, inv_pow,
        m.slope_pow (by decide), inv_one, one_pow])⟩

@[simp] theorem move_refl (a : Record D) : move (Motion.refl 10 r x) a = a := by
  funext j
  apply Subtype.ext
  simp [move, Motion.refl]

theorem move_trans (m : Motion 10 r x y) (n : Motion 10 r y w) (a : Record D) :
    move (m.trans n) a = move n (move m a) := by
  funext j
  apply Subtype.ext
  simp only [move, Motion.trans, mul_inv_rev, mul_pow, mul_assoc]

theorem move_injective (m : Motion 10 r x y) : Function.Injective (move (D := D) m) := by
  exact Function.LeftInverse.injective (g := move (m.symm (by decide)))
    (fun a ↦ by rw [← move_trans, Motion.trans_symm, move_refl])

/-- Fill the other slots with the zero label. -/
def pad {h : ℕ} (b : Free D h) : Record D :=
  fun j ↦ if hj : h ∣ j.val + 1 then b ⟨j, hj⟩ else 0

theorem pad_injective {h : ℕ} : Function.Injective (pad (D := D) (h := h)) := by
  intro b c he
  funext ⟨j, hj⟩
  simpa [pad, hj] using congrFun he j

theorem move_pad_loop (hx : x ∈ earlierCore r) (m : Motion 10 r x x)
    (b : Free D (order r x)) : move m (pad b) = pad b := by
  have hs := (loop_order_iff hx _).mp ⟨m, rfl⟩
  funext j
  apply Subtype.ext
  change (pad b j).val * m.slope⁻¹ ^ (j.val + 1) = (pad b j).val
  by_cases hj : order r x ∣ j.val + 1
  · obtain ⟨k, hk⟩ := hj
    rw [hk, pow_mul, inv_pow, hs, inv_one, one_pow, mul_one]
  · rw [pad, dite_eq_right hj]
    exact zero_mul _

/-- The loop equations impose exactly the zero slots. -/
theorem fixed_iff (hx : x ∈ earlierCore r) (a : Record D) :
    (∀ m : Motion 10 r x x, move m a = a) ↔ ∃ b : Free D (order r x), pad b = a := by
  constructor
  · intro h
    refine ⟨fun j ↦ a j, ?_⟩
    funext j
    by_cases hj : order r x ∣ j.val + 1
    · rw [pad, dite_eq_left hj]
    rw [pad, dite_eq_right hj]
    apply Subtype.ext
    change (0 : ℂ) = (a j).val
    by_contra hn
    have hp : order r x ≠ 0 := by rcases order_cases r x with h | h | h | h <;> omega
    have hu := Complex.isPrimitiveRoot_exp (order r x) hp
    obtain ⟨m, hm⟩ := (loop_order_iff hx _).mpr hu.pow_eq_one
    have he : (a j).val * m.slope⁻¹ ^ (j.val + 1) = (a j).val :=
      congrArg Subtype.val (congrFun (h m) j)
    apply hj
    apply (hu.pow_eq_one_iff_dvd _).mp
    rw [inv_pow, hm, mul_eq_left₀ (Ne.symm hn), inv_eq_one] at he
    exact he
  · rintro ⟨b, rfl⟩ m
    exact move_pad_loop hx m b

/-- Choosing a different path to a site produces the same local record. -/
theorem move_pad_eq (hx : x ∈ earlierCore r) (m n : Motion 10 r x y)
    (b : Free D (order r x)) : move m (pad b) = move n (pad b) := by
  apply move_injective (n.symm (by decide))
  rw [← move_trans, ← move_trans, move_pad_loop hx, move_pad_loop hx]

variable (r D)

theorem class_eq_iff (i k : F) :
    classOf r z i = classOf r z k ↔ Nonempty (Motion 10 r (z i) (z k)) :=
  Quotient.eq

/-- One choice of strict motion from the chosen representative to a given site. -/
def path (i : F) : Motion 10 r (z (classOf r z i).out) (z i) :=
  Classical.choice ((class_eq_iff r z _ i).mp (Quotient.out_eq _))

theorem period_class (hz : ∀ i, z i ∈ earlierCore r) (i : F) :
    period r z (classOf r z i) = order r (z i) :=
  (order_motion (hz _) (path r z i)).symm

/-- One free alphabet per component. -/
abbrev Alphabet (c : Component r z) := Free D (period r z c)

/-- Undoing this local injection recovers the free labels at the component base. -/
def encode (i : F) (b : Alphabet r z D (classOf r z i)) : Record D :=
  move (path r z i) (pad b)

theorem encode_injective (i : F) : Function.Injective (encode r z D i) :=
  (move_injective (path r z i)).comp pad_injective

/-- Local relabelling and zero padding describe the full support. -/
theorem compatible_iff (hz : ∀ i, z i ∈ earlierCore r) (a : F → Record D) :
    Compatible r z D a ↔
      ∃ d : ∀ c, Alphabet r z D c, ∀ i, encode r z D i (d (classOf r z i)) = a i := by
  constructor
  · intro h
    have hs (i k : F) (m : Motion 10 r (z i) (z k)) : move m (a i) = a k := by
      funext j
      exact Subtype.ext (h i k m j).symm
    have hb (c : Component r z) : ∃ b : Alphabet r z D c, pad b = a c.out :=
      (fixed_iff (hz _) _).mp (hs _ _)
    choose b hb using hb
    refine ⟨b, fun i ↦ ?_⟩
    rw [encode, hb, hs]
  · rintro ⟨d, hd⟩ i k m j
    have he : move m (a i) = a k := by
      rw [← hd i, ← hd k, encode, encode, ← move_trans]
      have aux (c e : Component r z) (h : c = e) (p : Motion 10 r (z c.out) (z k))
          (q : Motion 10 r (z e.out) (z k)) : move p (pad (d c)) = move q (pad (d e)) := by
        subst e
        exact move_pad_eq (hz _) _ _ _
      exact aux _ _ ((class_eq_iff r z i k).mpr ⟨m⟩) _ _
    exact congrArg Subtype.val (congrFun he.symm j)

/-- Embed the shared alphabets into the full record spaces on one side of a cut. -/
def encodeSide (U : Set F) (a : ∀ i : U, Alphabet r z D (classOf r z i)) :
    U → Record D := fun i ↦ encode r z D i (a i)

theorem encodeSide_injective (U : Set F) : Function.Injective (encodeSide r z D U) := by
  intro a b h
  funext i
  exact encode_injective r z D i (congrFun h i)

/-- Disjoint rectangular blocks of ones, indexed by assignments to the split components.
The row and column maps omit only all-zero rows and columns. -/
theorem blocks (hz : ∀ i, z i ∈ earlierCore r) (U : Set F) :
    Blocks (flatten (tensor r z D) U)
      (encodeSide r z D U ∘ sharedRow (classOf r z) (Alphabet r z D) U)
      (encodeSide r z D Uᶜ ∘ sharedCol (classOf r z) (Alphabet r z D) U) := by
  classical
  let p := classOf r z
  let L := Alphabet r z D
  have hs := shared_blocks ℂ p L U
  refine ⟨(encodeSide_injective ..).comp hs.row_inj, (encodeSide_injective ..).comp hs.col_inj,
    ?_, ?_⟩
  · intro a b k
    have he := hs.entry a b k
    simp only [flatten, Matrix.of_apply, shared, ite_eq_left_iff, zero_ne_one,
      imp_false, not_not] at he
    obtain ⟨d, hd⟩ := he
    apply ite_eq_left
    refine (compatible_iff r z D hz _).mpr ⟨d, fun i ↦ ?_⟩
    change encode r z D i (d (p i)) = _
    rw [hd]
    by_cases hi : i ∈ U <;> simp [merge, hi, encodeSide, L, p]
  · intro a b h
    simp only [flatten, Matrix.of_apply, tensor, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at h
    obtain ⟨d, hd⟩ := (compatible_iff r z D hz _).mp h
    refine ⟨fun i ↦ d i, fun i ↦ d i, fun i ↦ d i, ?_, ?_⟩
    · funext ⟨i, hi⟩
      simpa [encodeSide, sharedRow, merge, hi] using hd i
    · funext ⟨i, hi⟩
      change i ∉ U at hi
      simpa [encodeSide, sharedCol, merge, hi] using hd i

variable [Fintype F]

open Classical in
/-- Relabelling and zero padding preserve the rank across every cut. -/
theorem rank_eq_shared (hz : ∀ i, z i ∈ earlierCore r) (U : Set F) :
    (flatten (tensor r z D) U).rank =
      (flatten (shared ℂ (classOf r z) (Alphabet r z D)) U).rank := by
  rw [(blocks r z D hz U).rank, (shared_blocks ..).rank]

open Classical in
/-- Exact Schmidt rank of the Taylor record tensor across an arbitrary site cut. -/
theorem rank_tensor (hz : ∀ i, z i ∈ earlierCore r) (U : Set F) :
    (flatten (tensor r z D) U).rank =
      11 ^ ∑ c : {c // Split (classOf r z) U c}, D / period r z c := by
  rw [rank_eq_shared r z D hz U, rank_shared ℂ (classOf r z) (Alphabet r z D) U]
  simp_rw [Alphabet, card_free]
  rw [Finset.prod_pow_eq_pow_sum]

open Classical in
/-- The integral of binary log rank weights each class by its number of free slots. -/
theorem cutValue_tensor (hz : ∀ i, z i ∈ earlierCore r) :
    cutValue z (tensor r z D) =
      ∑ c, delta (sites z (classOf r z) c) * ↑(D / period r z c) * Real.logb 2 11 := by
  have he : cutValue z (tensor r z D) =
      cutValue z (shared ℂ (classOf r z) (Alphabet r z D)) := by
    simp_rw [cutValue, logRank, rank_eq_shared r z D hz]
  rw [he, cutValue_shared ℂ z (classOf r z) (Alphabet r z D)]
  simp_rw [Alphabet, card_free, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, mul_assoc]

open Classical in
/-- Two labelled registers test connectivity and the return order. -/
theorem rank_pair (z : Bool → ℂ) (hz : ∀ i, z i ∈ earlierCore r) :
    (flatten (tensor r z D) {false}).rank =
      if Nonempty (Motion 10 r (z false) (z true)) then 11 ^ (D / order r (z false)) else 1 := by
  refine Eq.trans ?_ ((rank_tensor r z D hz {false}).trans ?_)
  · exact congrArg (fun t ↦ @Matrix.rank _ _ _ t _ (flatten (tensor r z D) {false}))
      (Subsingleton.elim _ _)
  rw [← class_eq_iff]
  have hs (c : Component r z) : Split (classOf r z) {false} c ↔
      classOf r z false = c ∧ classOf r z true = c := by
    simp [Split, eq_comm]
  split
  next h =>
    let c : {c // Split (classOf r z) {false} c} :=
      ⟨classOf r z false, (hs _).mpr ⟨rfl, h.symm⟩⟩
    rw [Finset.sum_eq_single c]
    · exact congrArg (fun k ↦ 11 ^ (D / k)) (period_class r z hz false)
    · intro b _ hb
      exact (hb (Subtype.ext ((hs _).mp b.property).1.symm)).elim
    · simp
  next h =>
    have : IsEmpty {c // Split (classOf r z) {false} c} := by
      refine ⟨fun c ↦ ?_⟩
      obtain ⟨h₁, h₂⟩ := (hs _).mp c.property
      exact h (h₁.trans h₂.symm)
    simp

open Classical in
/-- The order-ten cutoff suffices. The decoder outputs zero for a disconnected pair
and exactly the return order otherwise, using natural division by zero in the first case. -/
theorem decode_pair (z : Bool → ℂ) (hz : ∀ i, z i ∈ earlierCore r) :
    10 / Nat.log 11 (flatten (tensor r z 10) {false}).rank =
      if Nonempty (Motion 10 r (z false) (z true)) then order r (z false) else 0 := by
  rw [rank_pair r 10 z hz]
  split
  · rw [Nat.log_pow (by decide)]
    rcases order_cases r (z false) with h | h | h | h <;> rw [h]
  · simp

end

end TDCSG.Tensor.Taylor

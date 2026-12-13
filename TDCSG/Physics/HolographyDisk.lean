/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Holography
public import TDCSG.Physics.BoundaryExact
public import TDCSG.Family.SpinLift
import TDCSG.Family.WordIsolation

/-!
# Spin readings on a disk boundary

* A transported reading is the sign of a full spin turn.
* Finite banks localize precisely the finitely isolated seeds. The positive
  region of a word bank has frontier on the corresponding prefix circles.
* Every finite sample of distinct critical infinite-orbit seeds admits a finite
  separating bank. On three explicit seeds the recoverable two-dimensional
  subspace depends on which bank survives.
-/

@[expose] public section

noncomputable section

open TDCSG.Family TDCSG.CriticalRadius Metric

namespace TDCSG.Physics.Holography

/-- A transport and the centre of the disk tested after transport. -/
abbrev Probe (n : ℕ) (r : ℝ) := GG n n r r × ({leftCenter, rightCenter} : Set ℂ)

variable {n : ℕ} {r : ℝ}

open Classical in
/-- True records a negative spin sign. -/
def reading (t : Probe n r) (z : ℂ) : Bool := decide (t ∈ diskTestSignature n r z)

theorem reading_spin (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) (z : ℂ) :
    spinMatrix t.2 (encode n r) ((t.1 : Equiv.Perm ℂ) z) ^ n =
      if reading t z then -1 else 1 := by
  by_cases h : t ∈ diskTestSignature n r z
  · simpa [reading, h] using spinMatrix_encode_pow hn hr
      (show (t.1 : Equiv.Perm ℂ) z ∈ closedBall (t.2 : ℂ) r from h)
  · rw [spinMatrix_of_notMem, one_pow]
    · simp [reading, h]
    · rw [norm_encode_sq n hr.le]
      exact h

/-- All the bits from a finite selection of spin tests. -/
def bank (T : Finset (Probe n r)) (z : ℂ) (t : T) : Bool := reading t.val z

theorem bank_eq_iff (T : Finset (Probe n r)) (p q : ℂ) :
    bank T p = bank T q ↔
      ∀ t ∈ T, t ∈ diskTestSignature n r p ↔ t ∈ diskTestSignature n r q := by
  simp [funext_iff, bank, reading, Subtype.forall]

theorem unique_bank_iff (hn : n ≠ 0) (hr : 0 < r) (p : ℂ) :
    (∃ T : Finset (Probe n r), ∀ q, bank T p = bank T q → q = p) ↔
      ∃ w : List Letter, (∀ z, globalWord n w z = z) ∧ WordValid n r w p p ∧
        ∀ q, WordValid n r w q q → q = p := by
  rw [← finitelyIsolated_iff_returning_word hn hr]
  simp only [bank_eq_iff, FinitelyIsolated]

/-- The active region is selected by the all-true label. -/
theorem word_bank (n : ℕ) (r : ℝ) (w : List Letter) :
    ∃ T : Finset (Probe n r), ∀ q, bank T q = (fun _ ↦ true) ↔ WordValid n r w q q := by
  obtain ⟨T, hT⟩ := exists_wordTests n r w 1
  refine ⟨T, fun q ↦ ?_⟩
  simpa [funext_iff, bank, reading, Subtype.forall] using (hT q).symm

theorem bank_frontier (n : ℕ) (hr : 0 < r) (w : List Letter) :
    ∃ (T : Finset (Probe n r)) (D : Finset ℂ), D.card ≤ w.length ∧
      (∀ a ∈ D, ∃ u l v, w = u ++ l :: v ∧ a = globalWord n (u.reverse.map inverseLetter)
        l.center) ∧
      (∀ q, bank T q = (fun _ ↦ true) ↔ WordValid n r w q q) ∧
      frontier {q | bank T q = (fun _ ↦ true)} =
        (⋂ a ∈ D, closedBall a r) ∩ ⋃ a ∈ D, sphere a r := by
  obtain ⟨T, hT⟩ := word_bank n r w
  obtain ⟨D, hd, ha, hf⟩ := exists_prefix_circles_frontier n w
  exact ⟨T, D, hd, ha, hT, by simp only [hT, hf r hr]⟩

/-- One directed probe per ordered pair suffices, with repetitions removed. -/
theorem separating_bank {X : Type*} [Fintype X] (p : X ↪ ℂ)
    (hp : ∀ x, (orbit n n (criticalRadius n) (criticalRadius n) (p x)).Infinite) :
    ∃ T : Finset (Probe n (criticalRadius n)), T.card ≤ Fintype.card X ^ 2 ∧
      Diagonal (bank T ∘ p) ∧
      (atlas (bank T ∘ p) (fun _ ↦ ())).rank = Fintype.card X := by
  classical
  have h (a : X × X) : ∃ t : Probe n (criticalRadius n),
      reading t (p a.1) = reading t (p a.2) → a.1 = a.2 := by
    by_cases he : a.1 = a.2
    · exact ⟨(1, ⟨leftCenter, by simp⟩), fun _ ↦ he⟩
    obtain ⟨g, hg, c, hc, hx, hy⟩ := exists_separating_disk_test (hp a.1) (p.injective.ne he)
    refine ⟨(⟨g, hg⟩, ⟨c, hc⟩), ?_⟩
    simp only [reading, diskTestSignature, Set.mem_ofPred_eq, hx, hy, decide_true, decide_false]
    simp
  choose t ht using h
  let T := Finset.univ.image t
  have hi : Function.Injective (bank T ∘ p) := by
    intro i j he
    exact ht (i, j) (congrFun he ⟨t (i, j), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  refine ⟨T, ?_, (diagonal_iff _).2 hi, ?_⟩
  · simpa [pow_two] using (Finset.card_image_le (s := Finset.univ) (f := t))
  · rw [rank_atlas, Finset.card_image_of_injective _ hi, Finset.card_univ]

/-- The two untransported disk readings. -/
def pair (n : ℕ) (r : ℝ) (z : ℂ) : Bool × Bool :=
  (reading (n := n) (r := r) (1, ⟨leftCenter, by simp⟩) z,
    reading (n := n) (r := r) (1, ⟨rightCenter, by simp⟩) z)

/-- Three input labels in left-to-right order. -/
def probes (r : ℝ) : Fin 3 → ℂ := ![-(r : ℂ), 0, (r : ℂ)]

theorem pair_probes (n : ℕ) (hr : 1 < r) :
    pair n r ∘ probes r = ![(true, false), (true, true), (false, true)] := by
  have h (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x - y| := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hd (x : ℝ) : pair n r (x : ℂ) =
      (decide (|x - -1| ≤ r), decide (|x - 1| ≤ r)) := by
    simp only [pair, reading, diskTestSignature, Set.mem_ofPred_eq, mem_closedBall]
    change (decide (dist (x : ℂ) leftCenter ≤ r), decide (dist (x : ℂ) rightCenter ≤ r)) = _
    simp [leftCenter, rightCenter,
      ← Complex.ofReal_neg, ← Complex.ofReal_one, h]
  funext i
  fin_cases i <;> simp [probes, ← Complex.ofReal_neg, ← Complex.ofReal_zero, hd, abs_le] <;>
    linarith

/-- The right bank keeps the left and middle labels coherent. The left bank
keeps the middle and right labels coherent. Neither recovers the whole input. -/
theorem subspace_recovery (n : ℕ) (hr : 1 < r) :
    let f := pair n r ∘ probes r
    let a := Prod.fst ∘ f
    let b := Prod.snd ∘ f
    Function.Injective f ∧
      Recoverable (b ∘ ![0, 1]) (a ∘ ![0, 1]) ∧
      Recoverable (a ∘ ![1, 2]) (b ∘ ![1, 2]) ∧
      ¬ Recoverable a b ∧ ¬ Recoverable b a := by
  rw [pair_probes n hr]
  simp only [recoverable_iff, Function.Injective]
  decide

/-- The lift group realizes the sign while acting trivially on the base. -/
theorem reading_lift (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) :
    (1, signPerm {z | reading t z = true}) ∈ spinLiftGroup n r := by
  simp only [reading, decide_eq_true_eq]
  exact signPerm_preimage_mem_spinLiftGroup hn hr t.1.property t.2.property

/-- A finite all-positive reading localizes a critical infinite seed as
accurately as desired. The bank may depend on the tolerance. -/
theorem local_bank {p : ℂ}
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Probe n (criticalRadius n)), bank T p = (fun _ ↦ true) ∧
      ∀ q, bank T p = bank T q → q ∈ ball p ε := by
  obtain ⟨w, -, hw, hu⟩ := exists_returning_word_subset_ball hp hε
  obtain ⟨T, hT⟩ := word_bank n (criticalRadius n) w
  have he := (hT p).2 hw
  exact ⟨T, he, fun q hq ↦ hu q ((hT q).1 (hq.symm.trans he))⟩

end TDCSG.Physics.Holography

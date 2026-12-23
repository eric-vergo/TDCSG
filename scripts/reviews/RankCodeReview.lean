/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

open scoped BigOperators ComplexConjugate
open TDCSG TDCSG.Five TDCSG.Supercritical TDCSG.Physics.Code
open TDCSG.Tiling.Distance TDCSG.Tiling.SwitchCode
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps
open TDCSG.Tensor.Laminar.CrossingExample (reading)

namespace RankCodeReview

noncomputable section

private noncomputable def α : ℂ := (1 + Complex.I) / 2

private theorem α_norm : conj α * α = (1 / 2 : ℂ) := by
  apply Complex.ext <;> norm_num [α, Complex.div_re, Complex.div_im, Complex.normSq]

private theorem α_ne_zero : α ≠ 0 := by
  intro h
  have hn := α_norm
  rw [h] at hn
  norm_num at hn

private noncomputable def pairEnc {m k : ℕ} (P : Fin k × Bool → Word m)
    (i : Fin k) (w : Word m) : ℂ :=
  if w = P (i, false) ∨ w = P (i, true) then α else 0

private theorem pairEnc_on {m k : ℕ} {P : Fin k × Bool → Word m}
    (h : Function.Injective P) (i : Fin k) (p : Fin k × Bool) :
    pairEnc P i (P p) = if p.1 = i then α else 0 := by
  rcases p with ⟨j, b⟩
  cases b <;> simp [pairEnc, h.eq_iff]

private theorem pairEnc_off {m k : ℕ} {P : Fin k × Bool → Word m}
    (i : Fin k) {w : Word m} (hw : w ∉ Set.range P) : pairEnc P i w = 0 := by
  rw [pairEnc, ite_eq_right]
  rintro (he | he)
  · exact hw ⟨(i, false), he.symm⟩
  · exact hw ⟨(i, true), he.symm⟩

private theorem pairEnc_isCode {m k : ℕ} {P : Fin k × Bool → Word m}
    (h : Function.Injective P) : IsCode (pairEnc P) := by
  intro i j
  rw [TDCSG.Physics.Code.overlap, ← Fintype.sum_of_injective P h
    (fun p ↦ conj (pairEnc P i (P p)) * pairEnc P j (P p))
    (fun w ↦ conj (pairEnc P i w) * pairEnc P j w)
    (fun w hw ↦ by simp [pairEnc_off j hw]) (fun _ ↦ rfl)]
  simp only [pairEnc_on h, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Fintype.sum_eq_single i]
  · by_cases he : i = j
    · subst j
      norm_num [α_norm]
    · simp [he]
  · intro l hl
    simp [hl]

private theorem pairEnc_diag {m k : ℕ} {P : Fin k × Bool → Word m}
    (h : Function.Injective P) (hP : ∀ i b t, P (i, b) t = (P (i, false) t ^^ b))
    (t : Fin m) (a : Bool) (i j : Fin k) :
    unitGram (pairEnc P) {t} (fun _ ↦ a) (fun _ ↦ a) i j =
      if i = j then (1 / 2 : ℂ) else 0 := by
  rw [gram_update]
  have same (w : Word m) (hw : w t = a) : Function.update w t a = w := by
    rw [← hw, Function.update_eq_self]
  rw [← Fintype.sum_of_injective P h
    (fun p ↦ if P p t = a then conj (pairEnc P i (P p)) * pairEnc P j (P p) else 0)
    (fun w ↦ if w t = a then conj (pairEnc P i w) * pairEnc P j (Function.update w t a)
      else 0)
    (fun w hw ↦ by simp [pairEnc_off i hw])
    (fun p ↦ by by_cases hp : P p t = a <;> simp [hp, same])]
  simp only [pairEnc_on h, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Fintype.sum_eq_single i]
  · by_cases he : i = j
    · subst j
      simp only [ite_true, hP i true t, Bool.xor_true, α_norm]
      cases hp : P (i, false) t <;> cases a <;> simp
    · simp [he]
  · intro l hl
    simp [hl]

private theorem const_on_singleton {m : ℕ} (t : Fin m) (f : ({t} : Finset (Fin m)) → Bool) :
    f = fun _ ↦ f ⟨t, Finset.mem_singleton_self t⟩ := by
  funext i
  exact congrArg f (Subtype.ext (Finset.mem_singleton.mp i.property))

private theorem pairEnc_recoverable {m k : ℕ} [NeZero k] {P : Fin k × Bool → Word m}
    (h : Function.Injective P) (hP : ∀ i b t, P (i, b) t = (P (i, false) t ^^ b))
    (hgap : ∀ p t, Function.update (P p) t (!(P p t)) ∉ Set.range P) (t : Fin m) :
    Recoverable (pairEnc P) {t} := by
  apply (pairEnc_isCode h).recoverable_iff.mpr
  apply detects_iff.mpr
  intro a b
  rw [const_on_singleton t a, const_on_singleton t b]
  generalize a ⟨t, Finset.mem_singleton_self t⟩ = u
  generalize b ⟨t, Finset.mem_singleton_self t⟩ = v
  by_cases he : u = v
  · subst v
    exact ⟨1 / 2, pairEnc_diag h hP t u⟩
  refine ⟨0, fun i j ↦ ?_⟩
  simp only [ite_self, gram_update]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : w t = u
  · rw [ite_eq_left hw]
    by_cases hp : w ∈ Set.range P
    · obtain ⟨p, rfl⟩ := hp
      have hv : v = !(P p t) := by cases u <;> cases v <;> simp_all
      rw [hv, pairEnc_off j (hgap p t), mul_zero]
    · simp [pairEnc_off i hp]
  · simp [hw]

private theorem pairEnc_supported {m k : ℕ} {P : Fin k × Bool → Word m}
    {T : Fin (2 * m) → Word m} (h : ∀ p, P p ∈ Set.range T) : Supported T (pairEnc P) := by
  intro i w hw
  by_cases he : w = P (i, false) ∨ w = P (i, true)
  · rcases he with rfl | rfl
    · exact h (i, false)
    · exact h (i, true)
  · exact (hw (by simp [pairEnc, he])).elim

private theorem pairEnc_active {m k : ℕ} [NeZero k] {P : Fin k × Bool → Word m}
    (h : Function.Injective P) (hP : ∀ i b t, P (i, b) t = (P (i, false) t ^^ b)) :
    Active (pairEnc P) := by
  intro t b
  let q : Fin k × Bool := (0, P (0, false) t ^^ b)
  refine ⟨0, P q, by simpa [pairEnc_on h, q] using α_ne_zero, ?_⟩
  dsimp [q]
  rw [hP]
  cases P (0, false) t <;> cases b <;> rfl

private def jointOrder : Order 5 :=
  Equiv.ofBijective
    (fun p ↦ if p.2 then ![3, 7, 6, 8, 9] p.1 else ![0, 1, 2, 4, 5] p.1)
    (by decide)

private def jointRows (i : Fin 10) : Word 5 := walk jointOrder (fun _ ↦ false) i.val

private def jointPairs (p : Fin 2 × Bool) : Word 5 :=
  jointRows (if p.2 then ![6, 8] p.1 else ![1, 3] p.1)

private theorem joint_injective : Function.Injective jointRows := by
  unfold Function.Injective
  decide

private theorem joint_local : ∀ t, Local (m := 5) jointRows t := by
  unfold Local
  decide

private theorem joint_reads : Separates fun i : Fin 4 ↦ jointRows (![0, 2, 5, 7] i) := by
  unfold Separates Function.Injective
  decide

private theorem joint_pairs_injective : Function.Injective jointPairs := by
  unfold Function.Injective
  decide

private theorem joint_pairs_complement : ∀ i b t,
    jointPairs (i, b) t = (jointPairs (i, false) t ^^ b) := by decide

private theorem joint_pairs_gap (p : Fin 2 × Bool) (t : Fin 5) :
    Function.update (jointPairs p) t (!(jointPairs p t)) ∉ Set.range jointPairs := by
  rintro ⟨r, hr⟩
  exact (by decide : ∀ p t r, Function.update (jointPairs p) t (!(jointPairs p t)) ≠
    jointPairs r) p t r hr.symm

/-- The same stable cut menu saves one physical read and supports a protected qubit. -/
theorem fourReads_and_qubit {s : ℂ} (hs : s ∈ closedUnion (necklaceRadius 5)) :
    ∃ (e : Order 5) (z : Fin 5 × Site → ℂ) (V : Fin 2 → Word 5 → ℂ),
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) s) ∧
      StableTable z (fun i ↦ walk e (fun _ ↦ false) i.val) ∧
      Function.Injective (fun i : Fin 10 ↦ walk e (fun _ ↦ false) i.val) ∧
      (∀ t, Local (m := 5) (fun i ↦ walk e (fun _ ↦ false) i.val) t) ∧
      (∀ q, Resolves z q ↔ 4 ≤ q) ∧
      Supported (fun i ↦ walk e (fun _ ↦ false) i.val) V ∧
      Active V ∧ IsCode V ∧ ∀ t, Recoverable V {t} := by
  obtain ⟨z, hz, hstable⟩ := exists_orbit_walk (by decide : 0 < 5) s hs jointOrder
    (fun _ ↦ false)
  have hread : Resolves z 4 := resolves_iff.mpr
    ⟨_, fun i ↦ (hstable.at_center.2 _).mpr ⟨![0, 2, 5, 7] i, rfl⟩, joint_reads⟩
  refine ⟨jointOrder, z, pairEnc jointPairs, hz, hstable, joint_injective, joint_local,
    fun q ↦ ⟨five_lower _, fun h ↦ hread.mono h (by decide)⟩, ?_,
    pairEnc_active joint_pairs_injective joint_pairs_complement,
    pairEnc_isCode joint_pairs_injective,
    pairEnc_recoverable joint_pairs_injective joint_pairs_complement joint_pairs_gap⟩
  exact pairEnc_supported (fun p ↦ ⟨if p.2 then ![6, 8] p.1 else ![1, 3] p.1, rfl⟩)

private def sharpOrder : Order 6 :=
  Equiv.ofBijective (fun p ↦ if p.2 then
    ![6, 7, 8, 9, 10, 11] p.1 else ![0, 1, 2, 3, 4, 5] p.1) (by decide)

private def sharpPairs (p : Fin 3 × Bool) : Word 6 :=
  walk sharpOrder (fun _ ↦ false) ((if p.2 then ![6, 8, 10] p.1 else ![0, 2, 4] p.1) : Fin 12).val

private theorem sharp_pairs_injective : Function.Injective sharpPairs := by
  unfold Function.Injective
  decide

private theorem sharp_pairs_complement : ∀ i b t,
    sharpPairs (i, b) t = (sharpPairs (i, false) t ^^ b) := by decide

private theorem sharp_pairs_gap (p : Fin 3 × Bool) (t : Fin 6) :
    Function.update (sharpPairs p) t (!(sharpPairs p t)) ∉ Set.range sharpPairs := by
  rintro ⟨r, hr⟩
  exact (by decide : ∀ p t r, Function.update (sharpPairs p) t (!(sharpPairs p t)) ≠
    sharpPairs r) p t r hr.symm

/-- A width-six code attaining the dimension bound in logical dimension three. -/
theorem widthSix_sharp :
    ∃ (e : Order 6) (V : Fin 3 → Word 6 → ℂ),
      Supported (fun i ↦ walk e (fun _ ↦ false) i.val) V ∧
      Active V ∧ IsCode V ∧ ∀ t, Recoverable V {t} := by
  refine ⟨sharpOrder, pairEnc sharpPairs, ?_,
    pairEnc_active sharp_pairs_injective sharp_pairs_complement,
    pairEnc_isCode sharp_pairs_injective,
    pairEnc_recoverable sharp_pairs_injective sharp_pairs_complement sharp_pairs_gap⟩
  exact pairEnc_supported (fun p ↦ ⟨if p.2 then ![6, 8, 10] p.1 else ![0, 2, 4] p.1, rfl⟩)

/-- A logical qutrit cannot be protected on a width-five walk, regardless of repetitions. -/
theorem widthFive_no_qutrit (e : Order 5) (v : Word 5) (V : Fin 3 → Word 5 → ℂ)
    (hs : Supported (fun i ↦ walk e v i.val) V) (hc : IsCode V) :
    ¬ (∀ t, Recoverable V {t}) := by
  intro hr
  have := walk_dimension_le e v hs hc hr (by decide : 3 ≤ 3)
  omega

private def squarePairs (p : Fin 2 × Bool) : Word 2 := ![p.2, p.2 ^^ decide (p.1 = 1)]

private theorem square_pairs_injective : Function.Injective squarePairs := by
  unfold Function.Injective
  decide

private theorem square_pairs_complement : ∀ i b t,
    squarePairs (i, b) t = (squarePairs (i, false) t ^^ b) := by decide

private theorem square_cross :
    unitGram (pairEnc squarePairs) {0} (fun _ ↦ false) (fun _ ↦ true) 0 1 = (1 / 2 : ℂ) := by
  rw [gram_update, Fintype.sum_eq_single (squarePairs (0, false))]
  · have he : Function.update (squarePairs (0, false)) 0 true = squarePairs (1, true) := by
      decide
    simp only [show squarePairs (0, false) 0 = false by decide, ite_true, he,
      pairEnc_on square_pairs_injective, α_norm]
  · intro w hw
    have hbit : squarePairs (0, true) 0 = true := rfl
    by_cases he : w = squarePairs (0, true)
    · simp [he, hbit]
    · simp [pairEnc, hw, he]

/-- Scalar diagonal compressions can coexist with a detectable erased matrix unit. -/
theorem diagonal_test_insufficient :
    ∃ V : Fin 2 → Word 2 → ℂ,
      IsCode V ∧
      (∀ (t : Fin 2) (a : ↑({t} : Finset (Fin 2)) → Bool), Scalar (unitGram V {t} a a)) ∧
      ¬ Recoverable V {0} := by
  refine ⟨_, pairEnc_isCode square_pairs_injective, ?_, ?_⟩
  · intro t a
    rw [const_on_singleton t a]
    exact ⟨1 / 2, pairEnc_diag square_pairs_injective square_pairs_complement t _⟩
  · intro h
    obtain ⟨c, hc⟩ := detects_iff.mp h.detects (fun _ ↦ false) (fun _ ↦ true)
    have hz := hc 0 1
    rw [square_cross] at hz
    norm_num at hz

/-- The signed restriction is essential even for a rank-saving table with distinct rows. -/
theorem unrestricted_circulation_can_survive :
    ∃ T : Fin (3 + 1) → Word 5, Separates T ∧
      ∃ y : Fin 5 → ℤ, Circulation T y ∧ y ≠ 0 ∧ ¬ Signed y := by
  let T : Fin (3 + 1) → Word 5 := fun i ↦ jointRows (![0, 2, 5, 7] i)
  let y : Fin 5 → ℤ := ![-1, 1, 1, -2, 1]
  refine ⟨T, joint_reads, y, ?_, ?_, ?_⟩
  · unfold Circulation
    decide
  · exact fun h ↦ (show y 0 ≠ 0 by decide) (congrFun h 0)
  · exact fun h ↦ (show y 3 ∉ Set.Icc (-1 : ℤ) 1 by decide) (h 3)

/-- Zero queries distinguish all masks precisely when there are no coordinates. -/
theorem zero_reads_iff {m : ℕ} (z : Fin m × Site → ℂ) : Resolves z 0 ↔ m = 0 := by
  rw [resolves_iff]
  constructor
  · rintro ⟨T, -, ht⟩
    by_contra hm
    have he : (fun _ : Fin m ↦ false) = fun _ ↦ true :=
      ht (funext fun i ↦ Fin.elim0 i)
    exact Bool.false_ne_true (congrFun he ⟨0, Nat.pos_of_ne_zero hm⟩)
  · rintro rfl
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ _ _ ↦ funext fun j ↦ Fin.elim0 j⟩

private def repeatsOrder : Order 2 :=
  Equiv.ofBijective (fun p ↦ if p.2 then ![1, 3] p.1 else ![0, 2] p.1) (by decide)

/-- Repeated rows are allowed in the exact stable physical criterion and the universal bound. -/
theorem repeated_rows_physical {s : ℂ} (hs : s ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin 2 × Site → ℂ, (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) s) ∧
      StableTable z (fun i ↦ walk repeatsOrder (fun _ ↦ false) i.val) ∧
      ¬ Function.Injective (fun i : Fin 4 ↦ walk repeatsOrder (fun _ ↦ false) i.val) ∧
      Resolves z 2 := by
  obtain ⟨z, ho, ht⟩ := exists_orbit_walk (by decide : 0 < 2) s hs repeatsOrder (fun _ ↦ false)
  refine ⟨z, ho, ht, fun hi ↦ ?_, universal repeatsOrder (fun _ ↦ false) (by decide) ht⟩
  exact (by decide : (0 : Fin 4) ≠ 2) (hi (show walk repeatsOrder (fun _ ↦ false) (0 : Fin 4).val =
    walk repeatsOrder (fun _ ↦ false) (2 : Fin 4).val by decide))

/-- A line read of the full target on an admissible line is constant across the menu. -/
theorem full_target_rank {m : ℕ} (z : Fin m × Site → ℂ) (p : Admissible z) :
    reading (target m) (physical z p) = 4 ^ m := by
  obtain ⟨v, b, h⟩ := p.property
  change physical z p = oriented v b at h
  rw [h]
  exact (ranks v b).1

/-- Public read-list criterion at arbitrary anchors and orderings. -/
theorem physical_read_list_iff {m q : ℕ} {e : Order m} {v : Word m}
    {z : Fin m × Site → ℂ} (h : StableTable z (fun i ↦ walk e v i.val)) :
    Resolves z (q + 1) ↔ ∃ f : Fin (q + 1) → Fin (2 * m),
      ∀ y, Signed y → Circulation (fun i ↦ walk e v (f i).val) y → y = 0 :=
  physical_iff e v h

/-- The logarithmic construction saves a read at width seven on every permitted orbit. -/
theorem seven_has_six_reads {s : ℂ} (hs : s ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin 7 × Site → ℂ, Menu s z ∧ Resolves z 6 :=
  logarithmic (k := 2) (by decide) (by decide) hs

#print axioms walk_dimension_le
#print axioms RankGaps.matched
#print axioms RankGaps.exact_iff
#print axioms RankGaps.disjoint_bound
#print axioms fourReads_and_qubit
#print axioms widthSix_sharp
#print axioms widthFive_no_qutrit
#print axioms diagonal_test_insufficient
#print axioms unrestricted_circulation_can_survive
#print axioms zero_reads_iff
#print axioms repeated_rows_physical
#print axioms full_target_rank
#print axioms physical_read_list_iff
#print axioms seven_has_six_reads

end

end RankCodeReview

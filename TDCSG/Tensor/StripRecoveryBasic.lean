/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.PolygonCut

/-!
# Recovering unlabelled projected sites from calibrated Taylor ranks

A scan takes a real interval and returns the rank of a flattening. Neither the sample
nor its indexing type appears in the data. Positive singleton readings locate all
visible marks, and successive detections recover the entire strict equivalence relation.
-/

@[expose] public section

open TDCSG.Continuation TDCSG.Supercritical.GoldenIsotropy

namespace TDCSG.Tensor.StripRecovery

noncomputable section

open Taylor PolygonCut Set

/-- A calibrated detector accepts any interval, with independently controlled endpoints. -/
abbrev Scan := {A : Set ℝ // A.OrdConnected} → ℕ

variable {F : Type*} [Fintype F] {z : F → ℂ} {r : ℝ} {x : F → ℝ}

open Classical in
/-- Ranks at depth `D` with the sites ordered by the projected coordinate `x`. -/
def scan (r : ℝ) (z : F → ℂ) (D : ℕ) (x : F → ℝ) : Scan :=
  fun A ↦ (flatten (tensor r z D) (x ⁻¹' A.val)).rank

/-- The mark has another mark in its strict component. -/
def Visible (r : ℝ) (z : F → ℂ) (i : F) : Prop :=
  ∃ j, i ≠ j ∧ Nonempty (Motion 10 r (z i) (z j))

/-- A detected mark at a given coordinate. -/
def sites (S : Scan) := {a : ℝ | 0 < Nat.log 11 (S ⟨{a}, ordConnected_singleton⟩)}

/-- Order decoder at depth ten. -/
def readOrder (S : Scan) (a : ℝ) := 10 / Nat.log 11 (S ⟨{a}, ordConnected_singleton⟩)

/-- Find successive marks in each class by the first failure of an insertion test. -/
def Next (S : Scan) (a b : ℝ) : Prop :=
  a < b ∧ Nat.log 11 (S ⟨Ioo a b, ordConnected_Ioo⟩) <
    Nat.log 11 (S ⟨Ico a b, ordConnected_Ico⟩) ∧
    Nat.log 11 (S ⟨Icc a b, ordConnected_Icc⟩) ≤ Nat.log 11 (S ⟨Ioc a b, ordConnected_Ioc⟩)

/-- Two coordinates are in the same component when every invariant agrees on them. -/
def Linked (S : Scan) (a b : ℝ) : Prop :=
  ∀ P : ℝ → Prop, (∀ u v, Next S u v → (P u ↔ P v)) → (P a ↔ P b)

variable (hz : ∀ i, z i ∈ earlierCore r) (hx : Function.Injective x)

omit [Fintype F] in
private theorem singleton_preimage (hx : Function.Injective x) (i : F) :
    x ⁻¹' {x i} = {i} := by
  ext k
  exact hx.eq_iff

include hz in
private theorem empty_exponent (D : ℕ) : exponent r z D ∅ = 0 := by
  classical
  rw [exponent_eq _ _ _ hz]
  simp [profile, total, cost]

include hz hx

/-- The support of the scan consists precisely of the projected nonsingletons. -/
theorem mem_sites (a : ℝ) :
    a ∈ sites (scan r z 10 x) ↔ ∃ i, x i = a ∧ Visible r z i := by
  classical
  change 0 < exponent r z 10 (x ⁻¹' {a}) ↔ _
  by_cases ha : a ∈ range x
  · obtain ⟨i, rfl⟩ := ha
    rw [singleton_preimage hx, ← insert_empty_eq i, ← empty_exponent hz 10,
      exponent_eq _ _ _ hz, increase_iff _ _ (notMem_empty i), period_class r z hz]
    simp only [hx.eq_iff, exists_eq_left, class_eq_iff, forall_mem_empty, and_true, Visible]
    have hp : 0 < 10 / order r (z i) := by
      rcases order_cases r (z i) with h | h | h | h <;> rw [h] <;> decide
    rw [and_iff_right hp]
    constructor
    · rintro ⟨j, h, ⟨m⟩⟩
      exact ⟨j, h.symm, ⟨m.symm (by decide)⟩⟩
    · rintro ⟨j, h, ⟨m⟩⟩
      exact ⟨j, h.symm, ⟨m.symm (by decide)⟩⟩
  rw [preimage_singleton_eq_empty.mpr ha, empty_exponent hz]
  exact iff_of_false (lt_irrefl _) (fun ⟨i, hi, _⟩ ↦ ha ⟨i, hi⟩)

/-- Read the return order at each detected position. -/
theorem readOrder_eq {i : F} (hi : Visible r z i) :
    readOrder (scan r z 10 x) (x i) = order r (z i) := by
  obtain ⟨j, hij, hm⟩ := hi
  change 10 / exponent r z 10 (x ⁻¹' {x i}) = _
  rw [singleton_preimage hx, arbitrary_order r z hz hij hm]

theorem next_iff {i j : F} :
    Next (scan r z 10 x) (x i) (x j) ↔
      x i < x j ∧ classOf r z j = classOf r z i ∧
        ∀ k, x i < x k → x k < x j → classOf r z k ≠ classOf r z i := by
  classical
  refine and_congr_right fun h ↦ ?_
  change (exponent r z 10 _ < exponent r z 10 _ ∧
    exponent r z 10 _ ≤ exponent r z 10 _) ↔ _
  rw [exponent_eq _ _ _ hz, strip_next_iff _ _ hx h, period_class r z hz, and_iff_right]
  rcases order_cases r (z i) with he | he | he | he <;> rw [he] <;> decide

omit hz hx in
private theorem next_range {a b : ℝ} (h : Next (scan r z 10 x) a b) :
    a ∈ range x ∧ b ∈ range x := by
  obtain ⟨-, hab, hba⟩ := h
  change exponent r z 10 (x ⁻¹' Ioo a b) < exponent r z 10 (x ⁻¹' Ico a b) at hab
  change exponent r z 10 (x ⁻¹' Icc a b) ≤ exponent r z 10 (x ⁻¹' Ioc a b) at hba
  constructor
  · by_contra ha
    have he : x ⁻¹' Ioo a b = x ⁻¹' Ico a b := by
      ext i
      exact and_congr_left fun _ ↦ lt_iff_le_and_ne.trans
        (and_iff_left (fun e ↦ ha ⟨i, e.symm⟩))
    rw [he] at hab
    exact (lt_irrefl _ hab)
  · by_contra hb
    have he (i : F) : x i ≤ b ↔ x i < b :=
      le_iff_lt_or_eq.trans (or_iff_left (fun e ↦ hb ⟨i, e⟩))
    have hc : x ⁻¹' Icc a b = x ⁻¹' Ico a b := by
      ext i
      exact and_congr_right fun _ ↦ he i
    have ho : x ⁻¹' Ioc a b = x ⁻¹' Ioo a b := by
      ext i
      exact and_congr_right fun _ ↦ he i
    rw [hc, ho] at hba
    exact hab.not_ge hba

private theorem propagate {i j : F} (hij : x i ≤ x j)
    (hc : classOf r z i = classOf r z j) (P : ℝ → Prop)
    (hp : ∀ u v, Next (scan r z 10 x) u v → (P u ↔ P v)) :
    P (x i) ↔ P (x j) := by
  classical
  let A := Finset.univ.filter fun k ↦
    classOf r z k = classOf r z i ∧ x k ≤ x j ∧ (P (x i) ↔ P (x k))
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image x ⟨i, by simp [A, hij]⟩
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax
  rcases ha.2.1.eq_or_lt with he | hl
  · rw [← he]
    exact ha.2.2
  let B := Finset.univ.filter fun k ↦ classOf r z k = classOf r z i ∧ x a < x k
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image x ⟨j, by simp [B, hc, hl]⟩
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb hmin
  have hn : Next (scan r z 10 x) (x a) (x b) := by
    refine (next_iff hz hx).mpr ⟨hb.2, hb.1.trans ha.1.symm, fun k hak hkb hk ↦ ?_⟩
    exact hkb.not_ge (hmin k ⟨hk.trans ha.1, hak⟩)
  exact (hb.2.not_ge (hmax b ⟨hb.1, hmin j ⟨hc.symm, hl⟩, ha.2.2.trans (hp _ _ hn)⟩)).elim

/-- Successive detections reconstruct full strict connectivity, including interior marks. -/
theorem linked_iff (i j : F) :
    Linked (scan r z 10 x) (x i) (x j) ↔ Nonempty (Motion 10 r (z i) (z j)) := by
  rw [← class_eq_iff]
  constructor
  · intro h
    let P := fun a ↦ ∃ k, x k = a ∧ classOf r z i = classOf r z k
    have he (k : F) : P (x k) ↔ classOf r z i = classOf r z k := by
      simp [P, hx.eq_iff]
    apply (he j).mp
    apply (h P _).mp ((he i).mpr rfl)
    intro u v hn
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := next_range hn
    rw [he, he, ((next_iff hz hx).mp hn).2.1]
  · intro hc P hp
    rcases le_total (x i) (x j) with hl | hl
    · exact propagate hz hx hl hc P hp
    · exact (propagate hz hx hl hc.symm P hp).symm

end

end TDCSG.Tensor.StripRecovery

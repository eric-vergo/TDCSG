/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TripleCodeBasic
public import TDCSG.Walls.OrbitRow
import TDCSG.Walls.OrbitMeterWindow
import TDCSG.Supercritical.FiveExact

/-!
# Repeated triples in one fivefold chart

The chart and the ordered list of internal sites are fixed. A common translation
of the list realizes any three prescribed bits, with arbitrarily many copies per
bit. The selected readings give the support of the repeated parity encoder.
The selection of translations, the ordering and the amplitudes are external.
-/

@[expose] public noncomputable section

open Metric Set TDCSG.Supercritical TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls TDCSG.Walls.StarModel TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow
open TDCSG.Tiling.TripleCode

namespace TDCSG.Tiling.OneChart

/-- A common translation by `-internal b` reads chart zero based at a point of
the same physical orbit. The equivalence is required on the entire plane. -/
def Registered (r : ℝ) (b : Label) : Prop :=
  weight b = 0 ∧ -(2 * proj b) ∈ orbit 5 5 r r 0 ∧
    ∀ u : ℂ, u - internal b ∈ sample 0 0 r ↔ u ∈ sample (-(2 * proj b)) 0 r

private def region (r : ℝ) : Bool → Set ℂ
  | true => openUnion r
  | false => (closedUnion r)ᶜ

private def centre (r : ℝ) (k : Fin 3) : ℂ :=
  if k = 0 then ⟨-(r + 1), 0⟩ else if k = 1 then ⟨0, r - 1⟩ else ⟨0, 1 - r⟩

private def offset (r : ℝ) (p : Fin 3 → Bool) : ℂ :=
  match p 0, p 1, p 2 with
  | false, false, false => ⟨r + 3 / 4, 0⟩
  | true, false, false => ⟨-r - 3 / 4, 0⟩
  | false, true, false => ⟨1, r - 1⟩
  | false, false, true => ⟨1, 1 - r⟩
  | true, true, false => ⟨-(1 + r / 2), r / 2⟩
  | true, false, true => ⟨-(1 + r / 2), -r / 2⟩
  | false, true, true => 1
  | true, true, true => -1

variable {r : ℝ}

set_option maxHeartbeats 1600000 in
-- Normalize the squared distances in all eight rows after writing r = 2 + t.
private theorem strict_table (hr : 2 < r) (p : Fin 3 → Bool) :
    -offset r p ∈ openUnion r ∧ ∀ k, centre r k - offset r p ∈ region r (p k) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t > 0, r = 2 + t := ⟨r - 2, sub_pos.mpr hr, by ring⟩
  have h : 0 ≤ 2 + t := by positivity
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
    and_true, centre, offset]
  cases h₀ : p 0 <;> cases h₁ : p 1 <;> cases h₂ : p 2 <;>
    norm_num [region, openUnion, closedUnion, diskUnion, leftDisk, rightDisk, mem_ball,
      mem_closedBall, dist_eq_norm, leftCenter, rightCenter, not_or, ← sq_lt_sq₀ (norm_nonneg _) h,
      ← sq_le_sq₀ (norm_nonneg _) h, Complex.sq_norm, Complex.normSq_apply] <;>
    repeat' apply And.intro
  all_goals
    first
    | left; apply sub_pos.mp; ring_nf; positivity
    | right; apply sub_pos.mp; ring_nf; positivity
    | apply sub_pos.mp; ring_nf; positivity

private theorem region_open (r : ℝ) (b : Bool) : IsOpen (region r b) := by
  cases b
  · exact (isClosed_closedUnion r).isOpen_compl
  · exact isOpen_ball.union isOpen_ball

private theorem test {z : ℂ} {b : Bool} (hz : z ∈ region r b) :
    z ∈ closedUnion r ↔ b = true := by
  cases b
  · exact iff_of_false hz (by decide)
  · exact iff_of_true (openUnion_subset_closedUnion r hz) rfl

/-- Each ideal site has an open set of substitutes preserving all eight rows.
Different bits have disjoint sets of substitutes. -/
private theorem sites (hr : 2 < r) (n : ℕ) :
    ∃ a : Addr n → Label, (∀ j, weight (a j) = 0) ∧ Function.Injective (internal ∘ a) ∧
      ∀ p : Fin 3 → Bool, ∀ j, 2 * proj (a j) - offset r p ∈ region r (p j.1) := by
  let U (k : Fin 3) := {z : ℂ | ∀ p : Fin 3 → Bool, z - offset r p ∈ region r (p k)}
  let V (k : Fin 3) := {u : ℂ | ∃ a : Label, weight a = 0 ∧ u = internal a ∧ 2 * proj a ∈ U k}
  have hV (k : Fin 3) : (V k).Infinite := by
    intro hf
    apply not_relativelyDense_of_bounded hf.isBounded
    apply relativelyDense_internal _ ⟨centre r k, fun p ↦ (strict_table hr p).2 k⟩
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun p ↦
      (region_open r (p k)).preimage (continuous_id.sub continuous_const)
  let e (k : Fin 3) := (hV k).natEmbedding (V k)
  have he (j : Addr n) : ∃ a : Label, weight a = 0 ∧
      (e j.1 j.2.val).val = internal a ∧ 2 * proj a ∈ U j.1 := (e j.1 j.2.val).property
  choose a ha hi hu using he
  refine ⟨a, ha, ?_, fun p j ↦ hu j p⟩
  rintro ⟨k, i⟩ ⟨l, j⟩ h
  change internal (a (k, i)) = internal (a (l, j)) at h
  have heq := eq_of_weight_internal ((ha _).trans (ha _).symm) h
  have hkl : k = l := by
    let p (m : Fin 3) := decide (k = m)
    have hx := (test (hu (k, i) p)).mpr (by simp [p])
    rw [heq] at hx
    exact of_decide_eq_true ((test (hu (l, j) p)).mp hx)
  subst l
  have hij : i.val = j.val := (e k).injective (Subtype.ext
    ((hi _).trans (h.trans (hi _).symm)))
  exact congrArg (Prod.mk k) (Fin.ext hij)

/-- Each strictly eligible weight-zero shift gives a new seed on the same orbit.
The physical sign is the negative of the offset in the row test. -/
theorem registered (hr : necklaceRadius 5 ≤ r) {b : Label} (hb : weight b = 0)
    (hx : -(2 * proj b) ∈ openUnion r) : Registered r b := by
  have h := criticalRadius_five_lt_necklaceRadius.trans_le hr
  have h₀ := zero_mem_closedSublevel h.le
  have ht : -(2 * proj b) ∈ closedSublevel r :=
    (closedSublevel_eq_closedUnion_iff h.le).mpr hr ▸ openUnion_subset_closedUnion r hx
  refine ⟨hb, (StarModel.mem_orbit_iff h h₀ _).mpr
    ⟨ht, 0, -b, by simp [hb], by simp⟩, fun u ↦ ?_⟩
  have he : sample (-(2 * proj b)) 0 r = (fun z ↦ z + internal b) '' sample 0 0 r := by
    rw [sample_eq_row h ht, sample_eq_row h h₀, translate_row _ _ hb]
    simp
  rw [he]
  exact ⟨fun hm ↦ ⟨_, hm, sub_add_cancel ..⟩, by rintro ⟨_, hm, rfl⟩; simpa using hm⟩

/-- One list of distinct addresses. For every triple the successful common
translations occur with bounded gaps in the internal plane. -/
theorem repeated (hr : necklaceRadius 5 ≤ r) (n : ℕ) :
    ∃ a : Addr n → Label, (∀ j, weight (a j) = 0) ∧ Function.Injective (internal ∘ a) ∧
      ∀ p : Fin 3 → Bool, RelativelyDense {v : ℂ | ∃ b, Registered r b ∧ v = internal b ∧
        ∀ j, internal (a j) - v ∈ sample 0 0 r ↔ p j.1 = true} := by
  have h := criticalRadius_five_lt_necklaceRadius.trans_le hr
  have h₂ := two_lt_necklaceRadius_five.trans_le hr
  obtain ⟨a, ha, hi, ht⟩ := sites h₂ n
  refine ⟨a, ha, hi, fun p ↦ ?_⟩
  let U := {x : ℂ | -x ∈ openUnion r ∧ ∀ j, 2 * proj (a j) - x ∈ region r (p j.1)}
  have ho : IsOpen U := by
    change IsOpen ({x : ℂ | -x ∈ openUnion r} ∩
      {x : ℂ | ∀ j, 2 * proj (a j) - x ∈ region r (p j.1)})
    rw [ofPred_forall]
    exact ((region_open r true).preimage continuous_neg).inter
      (isOpen_iInter_of_finite fun j ↦
        (region_open r (p j.1)).preimage (continuous_const.sub continuous_id))
  apply (relativelyDense_internal ho ⟨offset r p, (strict_table h₂ p).1, ht p⟩).mono
  rintro _ ⟨b, hb, rfl, hx, hw⟩
  refine ⟨b, registered hr hb hx, rfl, fun j ↦ ?_⟩
  rw [← internal_sub, internal_mem_sample_iff h (zero_mem_closedSublevel h.le) 0
    (show weight (a j - b) = 0 by simp [ha, hb]), endpoint_zero_index, zero_add, map_sub, mul_sub]
  change _ ∈ closedSublevel r ↔ _
  rw [(closedSublevel_eq_closedUnion_iff h.le).mpr hr]
  exact test (hw j)

/-- A finite list can miss any erasure set with arbitrarily large holes, even
when its allowed translations are restricted to a relatively dense set. -/
private theorem avoid {ι : Type*} [Finite ι] (u : ι → ℂ) {E S : Set ℂ}
    (hE : ¬ RelativelyDense E) (hS : RelativelyDense S) :
    ∃ v ∈ S, ∀ j, u j - v ∉ E := by
  by_contra! h
  obtain ⟨d, hd, hs⟩ := hS
  obtain ⟨B, hB⟩ := (finite_range u).isBounded.exists_norm_le
  apply hE
  refine ⟨d + |B|, by positivity, fun z ↦ ?_⟩
  obtain ⟨v, hv, hdist⟩ := hs (-z)
  obtain ⟨j, hj⟩ := h v hv
  refine ⟨_, hj, ?_⟩
  rw [show z - (u j - v) = -((-z - v) + u j) by abel, norm_neg]
  exact (norm_add_le ..).trans
    (add_le_add hdist ((hB _ (mem_range_self j)).trans (le_abs_self B)))

/-- For any positive copy number the selected readings are exactly the support
of the two encoded basis columns. An erasure with arbitrarily large holes may
be chosen after fixing the addresses, before selecting the translations. -/
theorem support_outside (hr : necklaceRadius 5 ≤ r) (n : ℕ) [NeZero n] :
    ∃ u : Addr n ↪ ℂ, ∀ E : Set ℂ, ¬ RelativelyDense E →
      ∃ b : (Fin 3 → Bool) → Label, (∀ p, Registered r (b p)) ∧
        (∀ p j, u j - internal (b p) ∉ E) ∧
        ∀ y, (∃ i, encode n i y ≠ 0) ↔
          ∃ p, ∀ j, u j - internal (b p) ∈ sample 0 0 r ↔ y j = true := by
  obtain ⟨a, -, hi, hd⟩ := repeated hr n
  refine ⟨⟨internal ∘ a, hi⟩, fun E hE ↦ ?_⟩
  have hs (p : Fin 3 → Bool) : ∃ b, Registered r b ∧
      (∀ j, internal (a j) - internal b ∉ E) ∧
      ∀ j, internal (a j) - internal b ∈ sample 0 0 r ↔ p j.1 = true := by
    obtain ⟨_, ⟨b, hb, rfl, hw⟩, hm⟩ := avoid (internal ∘ a) hE (hd p)
    exact ⟨b, hb, hm, hw⟩
  choose b hb hm hw using hs
  refine ⟨b, hb, hm, fun y ↦ ?_⟩
  rw [support_encode_iff]
  refine exists_congr fun p ↦ forall_congr' fun j ↦ ?_
  rw [Bool.eq_iff_iff]
  exact (iff_congr Iff.rfl (hw p j).symm).trans iff_comm

/-- In particular the omitted region can be any bounded set. -/
theorem support (hr : necklaceRadius 5 ≤ r) (n : ℕ) [NeZero n] :
    ∃ u : Addr n ↪ ℂ, ∀ E : Set ℂ, Bornology.IsBounded E →
      ∃ b : (Fin 3 → Bool) → Label, (∀ p, Registered r (b p)) ∧
        (∀ p j, u j - internal (b p) ∉ E) ∧
        ∀ y, (∃ i, encode n i y ≠ 0) ↔
          ∃ p, ∀ j, u j - internal (b p) ∈ sample 0 0 r ↔ y j = true := by
  obtain ⟨u, hu⟩ := support_outside hr n
  exact ⟨u, fun E hE ↦ hu E (not_relativelyDense_of_bounded hE)⟩

/-- Selection matters. With at least two copies, the family of *all* module
translations on any distinct list contains a reading outside the support.
The witnessing translation need not give an eligible physical seed. -/
theorem outside_support (hr : necklaceRadius 5 ≤ r) {n : ℕ} (hn : 2 ≤ n)
    (a : Addr n → Label) (ha : ∀ j, weight (a j) = 0) (hi : Function.Injective (internal ∘ a)) :
    ∃ b : Label, weight b = 0 ∧ ∃ y : Addr n → Bool, (∀ i, encode n i y = 0) ∧
      ∀ j, internal (a j) - internal b ∈ sample 0 0 r ↔ y j = true := by
  classical
  have : NeZero n := ⟨by omega⟩
  let j₀ : Addr n := (0, ⟨0, by omega⟩)
  let j₁ : Addr n := (0, ⟨1, by omega⟩)
  let x (j : Addr n) := -(2 * proj (a j))
  have hne : (r, x j₀) ≠ (r, x j₁) := by
    intro he
    have hp : proj (a j₀) = proj (a j₁) :=
      mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (neg_injective (congrArg Prod.snd he))
    have hj := hi (congrArg internal (eq_of_weight_proj ((ha _).trans (ha _).symm) hp))
    exact Nat.zero_ne_one (congrArg (fun j ↦ j.2.val) hj)
  have h := criticalRadius_five_lt_necklaceRadius.trans_le hr
  obtain ⟨_, -, hd⟩ := relativelyDense_sdiff h le_rfl hne
  obtain ⟨_, ⟨hm, hn'⟩, -⟩ := hd 0
  obtain ⟨c, hc, rfl, ht⟩ := hm
  let y (j : Addr n) := decide (internal c ∈ row r (x j))
  refine ⟨-c, by simp [hc], y, ?_, fun j ↦ ?_⟩
  · intro i
    by_contra hi
    obtain ⟨p, hp⟩ := (support_encode_iff y).mp ⟨i, hi⟩
    have he : y j₀ = y j₁ := (hp j₀).trans (hp j₁).symm
    have h₀ : y j₀ = true := decide_eq_true ((internal_mem_row_iff hc).mpr ht)
    exact hn' (of_decide_eq_true (he.symm.trans h₀))
  · simp only [y, decide_eq_true_eq, internal_neg, sub_neg_eq_add, ← internal_add,
      internal_mem_sample_iff h (zero_mem_closedSublevel h.le) 0
        (show weight (a j + c) = 0 by simp [ha, hc]),
      endpoint_zero_index, zero_add, map_add, mul_add, internal_mem_row_iff hc, x]
    rw [add_comm]
    rfl

end TDCSG.Tiling.OneChart

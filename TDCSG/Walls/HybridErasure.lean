/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ErasureCodeQutrit
public import TDCSG.Walls.HybridPairDecoder
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A joint residual and logical-state decoder

For any known erased position, a Borel readout assigns a residual and an
orientation to each surviving basis tuple of the complement code. A single
syndrome trace, restricted to a classical residual event, then recovers all
logical matrix coefficients at every plane point.
-/

@[expose] public section

open Set TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- The surviving physical basis tuple in one branch of the erasure. -/
def hybridSurvivor {n K : ℕ} (tail : Fin K → Fin n → Bool) (i : Fin (n + 2))
    (p : ℂ × ℂ) (g : Equiv.Perm ℂ) (b : Bool) (j : Fin K) : Fin (n + 1) → ℂ :=
  erasureRead (erasureSyndrome p.1 p.2 g b) (erasureNormalizedWord i (tail j))

open Classical in
/-- A Borel classical readout and one family of syndrome trace entries, indexed by the
classical residual event. The equations hold for all plane points with the same decoder. -/
structure HybridErasureDecoder {n K : ℕ} (k : ℕ) (r : ℝ) (F : ℂ → ℂ × ℂ)
    (tail : Fin K → Fin n → Bool) (i : Fin (n + 2)) where
  read : (Fin (n + 1) → ℂ) → ℂ × Bool
  measurable_read : Measurable read
  recover : Set ℂ → ErasureRecovery (n + 1) K
  read_branch : ∀ (x : ℂ) (g : GG 5 5 r r) (b : Bool) (j : Fin K),
    read (hybridSurvivor tail i (F x) g.val b j) = (planeResidual k x, b)
  recover_basis : ∀ (x y : ℂ) (g h : GG 5 5 r r) (b c : Bool) (U : Set ℂ)
      (j l j' l' : Fin K),
    recover U (hybridSurvivor tail i (F x) g.val b j)
      (hybridSurvivor tail i (F y) h.val c l) j' l' =
      if planeResidual k x ∈ U ∧
        erasureSyndrome (F x).1 (F x).2 g.val b = erasureSyndrome (F y).1 (F y).2 h.val c ∧
        j = j' ∧ l = l' then 1 else 0
  recover_outer : ∀ (x : ℂ) (g : Bool → GG 5 5 r r) (U : Set ℂ) (j l j' l' : Fin K),
    erasureRecoveredOuter (erasureComplementAmplitude tail) i (F x).1 (F x).2
      (fun b ↦ (g b).val) (recover U) j l j' l' =
      if planeResidual k x ∈ U ∧ j = j' ∧ l = l' then 1 else 0

namespace PairPlaneFoldData

variable {k B : ℕ} {r : ℝ} {F : ℂ → ℂ × ℂ}

/-- The nonconstant complement code on every alphabet of the pair fold has a common decoder
for the selected residual and the entire logical state. -/
theorem exists_hybridErasureDecoder (h : PairPlaneFoldData k r B F) {n K : ℕ}
    (hn : Even (n + 2)) {tail : Fin K → Fin n → Bool} (htail : Function.Injective tail)
    (hconst : ∀ j, tail j ≠ fun _ ↦ false) (i : Fin (n + 2)) :
    Nonempty (HybridErasureDecoder k r F tail i) := by
  classical
  obtain ⟨D, hD, hDex⟩ := h.exists_hybridPairDecoder
  let S : Set (ℂ × ℂ) := {p | p.1 ≠ p.2}
  have hS : MeasurableSet S := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have := hS.standardBorel
  let index (j : Fin K) : ErasureLogical n := ⟨tail j, hconst j⟩
  let encode (q : Fin K × S) := erasureRead q.2.val (erasureNormalizedWord i (tail q.1))
  have hinj : Function.Injective encode := by
    rintro ⟨j, s⟩ ⟨l, t⟩ he
    obtain ⟨hjl, hst⟩ := (erasureRead_normalized_eq_iff hn i s.2 t.2 (index j) (index l)).mp he
    exact Prod.ext (htail (congrArg Subtype.val hjl)) (Subtype.ext hst)
  have hm : Measurable encode := measurable_from_prod_countable_right fun j ↦ by
    apply measurable_pi_iff.mpr
    intro a
    change Measurable (fun s : S ↦ erasureRead s.val (erasureNormalizedWord i (tail j)) a)
    unfold erasureRead
    cases erasureNormalizedWord i (tail j) a
    · exact measurable_fst.comp measurable_subtype_coe
    · exact measurable_snd.comp measurable_subtype_coe
  let decode := erasureSurvivorDecoder encode
  obtain ⟨read, hread, hreadEncode⟩ := (hm.measurableEmbedding hinj).exists_measurable_extend
    (hD.comp (measurable_subtype_coe.comp measurable_snd)) (fun _ ↦ ⟨(0, false)⟩)
  let syndrome (x : ℂ) (g : GG 5 5 r r) (b : Bool) : S :=
    ⟨erasureSyndrome (F x).1 (F x).2 g.val b, erasureSyndrome_distinct (h.sites_ne x) g.val b⟩
  have hPair (x : ℂ) (g : GG 5 5 r r) (b : Bool) :
      D (syndrome x g b).val = (planeResidual k x, b) := by
    cases b
    · exact hDex x g g false
    · exact hDex x g g true
  have hbranch (x : ℂ) (g : GG 5 5 r r) (b : Bool) (j : Fin K) :
      read (hybridSurvivor tail i (F x) g.val b j) = (planeResidual k x, b) :=
    (congrFun hreadEncode (j, syndrome x g b)).trans (hPair x g b)
  have hdecode (x : ℂ) (g : GG 5 5 r r) (b : Bool) (j : Fin K) :
      decode (hybridSurvivor tail i (F x) g.val b j) = some (j, syndrome x g b) :=
    erasureSurvivorDecoder_encode hinj (j, syndrome x g b)
  let recover (U : Set ℂ) : ErasureRecovery (n + 1) K := fun z w j l ↦
    if (read z).1 ∈ U then erasureTraceOuter decode z w j l else 0
  have htrace (x y : ℂ) (g g' : GG 5 5 r r) (b c : Bool) (U : Set ℂ) (j l j' l' : Fin K) :
      recover U (hybridSurvivor tail i (F x) g.val b j)
        (hybridSurvivor tail i (F y) g'.val c l) j' l' =
        if planeResidual k x ∈ U ∧ erasureSyndrome (F x).1 (F x).2 g.val b =
          erasureSyndrome (F y).1 (F y).2 g'.val c ∧ j = j' ∧ l = l' then 1 else 0 := by
    have hs : syndrome x g b = syndrome y g' c ↔
        erasureSyndrome (F x).1 (F x).2 g.val b = erasureSyndrome (F y).1 (F y).2 g'.val c :=
      Subtype.ext_iff
    by_cases hx : planeResidual k x ∈ U <;>
      simp [recover, hbranch, erasureTraceOuter, hdecode, hx, hs]
  refine ⟨⟨read, hread, recover, hbranch, htrace, ?_⟩⟩
  intro x g U j l j' l'
  unfold erasureRecoveredOuter
  calc
    _ = ∑ _ : Bool, (2 : ℂ)⁻¹ *
        (if planeResidual k x ∈ U ∧ j = j' ∧ l = l' then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [sum_erasureSlice_complementAmplitude, erasureRead_normalized, erasureRead_normalized]
      change (2 : ℂ)⁻¹ * recover U (hybridSurvivor tail i (F x) (g b).val b j)
        (hybridSurvivor tail i (F x) (g b).val b l) j' l' = _
      simp only [htrace, eq_self, true_and]
    _ = _ := by
      by_cases hu : planeResidual k x ∈ U ∧ j = j' ∧ l = l' <;>
        norm_num [hu, Fintype.sum_bool]

/-- The full nonconstant code has one hybrid decoder in dimension `2 ^ n - 1`. -/
theorem exists_hybridComplementDecoder (h : PairPlaneFoldData k r B F) {n : ℕ}
    (hn : Even (n + 2)) (i : Fin (n + 2)) :
    Nonempty (HybridErasureDecoder k r F
      (fun j ↦ ((Fintype.equivFinOfCardEq (card_erasureLogical n)).symm j).1) i) := by
  let e := (Fintype.equivFinOfCardEq (card_erasureLogical n)).symm
  exact h.exists_hybridErasureDecoder hn (Subtype.val_injective.comp e.injective)
    (fun j ↦ (e j).2) i

/-- The explicit four-site qutrit retains the residual and all nine logical matrix units. -/
theorem exists_hybridQutritDecoder (h : PairPlaneFoldData k r B F) (i : Fin 4) :
    Nonempty (HybridErasureDecoder k r F erasureQutritTail i) := by
  refine h.exists_hybridErasureDecoder (n := 2) ⟨2, rfl⟩ ?_ ?_ i
  · intro j l he
    fin_cases j <;> fin_cases l <;> revert he <;> decide
  · intro j
    fin_cases j <;> decide

end PairPlaneFoldData

namespace HybridErasureDecoder

/-- The syndrome trace removes all outer products between distinct classical residuals. -/
theorem cross_residual {n K k : ℕ} {r : ℝ} {F : ℂ → ℂ × ℂ}
    {tail : Fin K → Fin n → Bool} {i : Fin (n + 2)}
    (decoder : HybridErasureDecoder k r F tail i)
    {x y : ℂ} (hxy : planeResidual k x ≠ planeResidual k y)
    (g h : GG 5 5 r r) (b c : Bool) (U : Set ℂ) (j l j' l' : Fin K) :
    decoder.recover U (hybridSurvivor tail i (F x) g.val b j)
      (hybridSurvivor tail i (F y) h.val c l) j' l' = 0 := by
  have hs : erasureSyndrome (F x).1 (F x).2 g.val b ≠
      erasureSyndrome (F y).1 (F y).2 h.val c := by
    intro he
    have hout : hybridSurvivor tail i (F x) g.val b j =
        hybridSurvivor tail i (F y) h.val c j := by unfold hybridSurvivor; rw [he]
    have hd := congrArg decoder.read hout
    rw [decoder.read_branch, decoder.read_branch] at hd
    exact hxy (congrArg Prod.fst hd)
  simp only [decoder.recover_basis, hs, false_and, and_false, ite_false]

open Classical in
/-- Applying the same decoder to a finite classical mixture selects precisely the blocks
whose residual lies in the requested event and preserves their logical entries. -/
theorem recover_finiteMixture {n K k : ℕ} {r : ℝ} {F : ℂ → ℂ × ℂ}
    {tail : Fin K → Fin n → Bool} {i : Fin (n + 2)}
    (decoder : HybridErasureDecoder k r F tail i) {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (g : ι → Bool → GG 5 5 r r) (M : ι → Fin K → Fin K → ℂ)
    (U : Set ℂ) (j' l' : Fin K) :
    (∑ a, ∑ j, ∑ l, M a j l * erasureRecoveredOuter (erasureComplementAmplitude tail) i
      (F (x a)).1 (F (x a)).2 (fun b ↦ (g a b).val) (decoder.recover U) j l j' l') =
      ∑ a, if planeResidual k (x a) ∈ U then M a j' l' else 0 := by
  classical
  simp only [decoder.recover_outer]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : planeResidual k (x a) ∈ U
  · rw [ite_eq_left ha]
    calc
      _ = ∑ j, if j = j' then ∑ l, if l = l' then M a j l else 0 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = j' <;> simp [ha, hj, mul_ite]
      _ = _ := by simp
  · simp [ha]

end HybridErasureDecoder

end TDCSG.Five.Label

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ErasureCodeSyndrome

/-!
# Recovery of logical outer products

A single basis decoder for the known erasure position identifies both the
logical label and the syndrome on the reachable survivor tuples. Tracing out
the syndrome recovers every logical outer product for every allowed error.
-/

@[expose] public section

open Set
open scoped ComplexConjugate

namespace TDCSG.Five

/-- Matrix coefficients of a recovery applied to each surviving outer product. -/
abbrev ErasureRecovery (m K : ℕ) :=
  (Fin m → ℂ) → (Fin m → ℂ) → Fin K → Fin K → ℂ

/-- Decode a surviving basis tuple on the image of the logical-state and syndrome encoding. -/
noncomputable def erasureSurvivorDecoder {m K : ℕ} {S : Type*}
    (encode : Fin K × S → (Fin m → ℂ)) (z : Fin m → ℂ) : Option (Fin K × S) := by
  classical
  exact if hz : z ∈ range encode then some (Classical.choose hz) else none

@[simp] theorem erasureSurvivorDecoder_encode {m K : ℕ} {S : Type*}
    {encode : Fin K × S → (Fin m → ℂ)} (h : Function.Injective encode) (q : Fin K × S) :
    erasureSurvivorDecoder encode (encode q) = some q := by
  classical
  have hq := mem_range_self q (f := encode)
  simp only [erasureSurvivorDecoder, dite_eq_left hq, Option.some.injEq]
  exact h (Classical.choose_spec hq)

/-- Decode both slots of a surviving outer product and take the partial trace of its syndrome. -/
noncomputable def erasureTraceOuter {m K : ℕ} {S : Type*}
    (decode : (Fin m → ℂ) → Option (Fin K × S)) : ErasureRecovery m K := by
  classical
  exact fun x y k l ↦ match decode x, decode y with
    | some (j, s), some (j', t) => if s = t ∧ j = k ∧ j' = l then 1 else 0
    | _, _ => 0

/-- A recovered logical entry. The sum over the erased bit traces out the erased register,
and the physical permutation may depend on that bit. The first slot of each outer product
is conjugate linear, so the input indices `k l` represent the operator `|l⟩⟨k|`. -/
noncomputable def erasureRecoveredOuter {m K : ℕ} (V : Fin K → (Fin (m + 1) → Bool) → ℂ)
    (i : Fin (m + 1)) (A B : ℂ) (g : Bool → Equiv.Perm ℂ) (recover : ErasureRecovery m K)
    (k l j j' : Fin K) : ℂ :=
  ∑ b : Bool, ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
    conj (erasureSlice V i b k x) * erasureSlice V i b l y *
      recover (fun a ↦ g b (if x a then B else A)) (fun a ↦ g b (if y a then B else A)) j j'

/-- An injective joint encoding of normalized survivor words and admitted syndromes yields
one recovery of all logical outer products for all branches in the admitted set. -/
theorem exists_erasureRecovery_of_injective {n K : ℕ} (tail : Fin K → Fin n → Bool)
    (i : Fin (n + 2)) (A B : ℂ) (S : Set (ℂ × ℂ))
    (hinj : Function.Injective (fun q : Fin K × S ↦
      erasureRead q.2.1 (erasureNormalizedWord i (tail q.1)))) :
    ∃ recover : ErasureRecovery (n + 1) K, ∀ g : Bool → Equiv.Perm ℂ,
      (∀ b, erasureSyndrome A B (g b) b ∈ S) → ∀ k l j j',
        erasureRecoveredOuter (erasureComplementAmplitude tail) i A B g recover k l j j' =
          if k = j ∧ l = j' then 1 else 0 := by
  classical
  let encode (q : Fin K × S) := erasureRead q.2.1 (erasureNormalizedWord i (tail q.1))
  let recover := erasureTraceOuter (erasureSurvivorDecoder encode)
  refine ⟨recover, fun g hg k l j j' ↦ ?_⟩
  unfold erasureRecoveredOuter
  calc
    _ = ∑ _ : Bool, (2 : ℂ)⁻¹ * (if k = j ∧ l = j' then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [sum_erasureSlice_complementAmplitude, erasureRead_normalized, erasureRead_normalized]
      let s : S := ⟨erasureSyndrome A B (g b) b, hg b⟩
      change (2 : ℂ)⁻¹ * recover (encode (k, s)) (encode (l, s)) j j' = _
      have hk := erasureSurvivorDecoder_encode (encode := encode) hinj (k, s)
      have hl := erasureSurvivorDecoder_encode (encode := encode) hinj (l, s)
      simp only [recover, erasureTraceOuter, hk, hl, eq_self, true_and]
    _ = _ := by
      by_cases h : k = j ∧ l = j' <;> norm_num [h, Fintype.sum_bool]

/-- The nonconstant complement code recovers all outer products after a known erasure and
arbitrary collective relabeling, with permutations allowed to depend on the erased bit. -/
theorem erasureComplementAmplitude_recovers {n K : ℕ} (hn : Even (n + 2)) {A B : ℂ} (hAB : A ≠ B)
    {index : Fin K → ErasureLogical n} (hi : Function.Injective index) (i : Fin (n + 2)) :
    ∃ recover : ErasureRecovery (n + 1) K, ∀ (g : Bool → Equiv.Perm ℂ) (k l j j' : Fin K),
      erasureRecoveredOuter (erasureComplementAmplitude fun k ↦ (index k).1) i A B g recover
        k l j j' = if k = j ∧ l = j' then 1 else 0 := by
  let S : Set (ℂ × ℂ) := {p | p.1 ≠ p.2}
  have hinj : Function.Injective (fun q : Fin K × S ↦
      erasureRead q.2.1 (erasureNormalizedWord i (index q.1).1)) := by
    rintro ⟨k, s⟩ ⟨l, t⟩ h
    obtain ⟨hkl, hst⟩ := (erasureRead_normalized_eq_iff hn i s.2 t.2 (index k) (index l)).mp h
    exact Prod.ext (hi hkl) (Subtype.ext hst)
  obtain ⟨recover, hrecover⟩ :=
    exists_erasureRecovery_of_injective (fun k ↦ (index k).1) i A B S hinj
  exact ⟨recover, fun g ↦ hrecover g fun b ↦ erasureSyndrome_distinct hAB (g b) b⟩

/-- If the site pair forms a block, the decoder works for every even complement pair and
arbitrary conditional disk words. -/
theorem erasureComplementAmplitude_recovers_of_not_erasureSingleton {n K : ℕ} (hn : Even (n + 2))
    {r : ℝ} {A B : ℂ} (hAB : A ≠ B) (hblock : ¬ ErasureSingleton r A B)
    {tail : Fin K → Fin n → Bool} (hi : Function.Injective tail) (i : Fin (n + 2)) :
    ∃ recover : ErasureRecovery (n + 1) K, ∀ (g : Bool → GG 5 5 r r) (k l j j' : Fin K),
      erasureRecoveredOuter (erasureComplementAmplitude tail) i A B (fun b ↦ (g b).val) recover
        k l j j' = if k = j ∧ l = j' then 1 else 0 := by
  let S : Set (ℂ × ℂ) := {p | ∃ (g : GG 5 5 r r) (b : Bool), p = erasureSyndrome A B g.val b}
  have hinj : Function.Injective (fun q : Fin K × S ↦
      erasureRead q.2.1 (erasureNormalizedWord i (tail q.1))) := by
    rintro ⟨k, s, g, b, rfl⟩ ⟨l, t, h, b', rfl⟩ he
    have hb := (not_erasureSingleton_iff hAB).mp hblock g h
    rw [← erasureSyndrome_pair A B g.val b, ← erasureSyndrome_pair A B h.val b'] at hb
    obtain ⟨hkl, hst⟩ := (erasureRead_normalized_eq_iff_of_block hn i
      (erasureSyndrome_distinct hAB g.val b) (erasureSyndrome_distinct hAB h.val b') hb
      (tail k) (tail l)).mp he
    exact Prod.ext (hi hkl) (Subtype.ext hst)
  obtain ⟨recover, hrecover⟩ := exists_erasureRecovery_of_injective tail i A B S hinj
  exact ⟨recover, fun g ↦ hrecover (fun b ↦ (g b).val) (fun b ↦ ⟨g b, b, rfl⟩)⟩

theorem erasureComplementCode_recovers {n : ℕ} (hn : Even (n + 2)) {A B : ℂ} (hAB : A ≠ B)
    (i : Fin (n + 2)) : ∃ recover : ErasureRecovery (n + 1) (2 ^ n - 1),
    ∀ (g : Bool → Equiv.Perm ℂ) (k l j j' : Fin (2 ^ n - 1)),
      erasureRecoveredOuter (erasureComplementCode n) i A B g recover k l j j' =
        if k = j ∧ l = j' then 1 else 0 :=
  erasureComplementAmplitude_recovers hn hAB
    (Fintype.equivFinOfCardEq (card_erasureLogical n)).symm.injective i

theorem erasureFullCode_recovers {n : ℕ} (hn : Even (n + 2)) {r : ℝ} {A B : ℂ} (hAB : A ≠ B)
    (hblock : ¬ ErasureSingleton r A B) (i : Fin (n + 2)) :
    ∃ recover : ErasureRecovery (n + 1) (2 ^ n),
    ∀ (g : Bool → GG 5 5 r r) (k l j j' : Fin (2 ^ n)),
      erasureRecoveredOuter (erasureFullCode n) i A B (fun b ↦ (g b).val) recover k l j j' =
        if k = j ∧ l = j' then 1 else 0 :=
  erasureComplementAmplitude_recovers_of_not_erasureSingleton hn hAB hblock
    (erasureFullIndex n).injective i

end TDCSG.Five

end

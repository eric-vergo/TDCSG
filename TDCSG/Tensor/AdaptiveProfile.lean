/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.AdaptiveProfileAdversary
public import TDCSG.Tensor.StripLabelsGeometry

/-! # Sharp adaptive profile recovery on the strip -/

@[expose] public noncomputable section

open TDCSG.Tiling PatternCapacity

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.AdaptiveProfile

open StripLabels SeparatedMasks

variable {m b k q : ℕ} {z : Fin m × Site → ℂ}

private theorem cut_false (j : Fin m) : cut m j.val false = prefixWord j.castSucc := by
  funext i
  simp [cut, prefixWord]

private theorem cut_true (j : Fin m) : cut m j.val true = fun i ↦ !prefixWord j.castSucc i := by
  funext i
  simp [cut, prefixWord]

private theorem rank_at_cut {p : Admissible z} {c d : Word m}
    (h : above z p.val.1 p.val.2 = oriented c d) (u : Word m) :
    profile z u p = 4 ^ mismatches u c := by
  rw [profile, physical, h, (ranks _ _).2]

private theorem eq_of_rank_eq {a b : ℕ} (h : 4 ^ a = (4 : ℕ) ^ b) : a = b :=
  pow_right_injective₀ (by decide) (by decide) h

/-- The exact cost of a cyclic menu of prefix boundaries. At each boundary at
least one orientation must be present. -/
theorem extracts_iff_of_cyclic_menu (hb : 2 ≤ b) (e : Fin b ↪o Fin m)
    (hbase : ∀ t, ∃ o, Realizable z (cut m (e t).val o))
    (hmenu : ∀ w, Realizable z w → ∃ (t : Fin b) (o : Bool), w = cut m (e t).val o) :
    Extracts z q ↔ b ≤ q := by
  classical
  have observe (p : Admissible z) :
      ∃ (t : Fin b) (o : Bool), ∀ u : Word m,
        profile z u p = 4 ^ mismatches u (cut m (e t).val o) := by
    obtain ⟨w, a, hw⟩ := p.property
    obtain ⟨t, o, rfl⟩ := hmenu _ ⟨_, _, _, hw⟩
    exact ⟨t, o, rank_at_cut hw⟩
  choose key dir hkey using observe
  choose orient hreal using hbase
  choose θ x d hcut using hreal
  let p (t : Fin b) : Admissible z := ⟨(θ t, x t), _, _, hcut t⟩
  have hp (t : Fin b) (w : Word m) :
      profile z w (p t) = 4 ^ mismatches w (cut m (e t).val (orient t)) :=
    rank_at_cut (hcut t) w
  let start : Fin b := ⟨0, by omega⟩
  constructor
  · rintro ⟨next, hnext⟩
    by_contra! hq
    obtain ⟨u, hu⟩ := cyclic_adversary hb e (key (next []))
    let ask (i : Fin (max q 1)) := key (next (transcript next u i.val))
    have hc : (Finset.univ.image ask).card < (Finset.univ : Finset (Fin b)).card :=
      (Finset.card_image_le).trans_lt (by simp; omega)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hmiss (i : Fin (max q 1)) : ask i ≠ j :=
      fun he ↦ hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
    obtain ⟨v, hv⟩ := hu j (hmiss ⟨0, by omega⟩).symm
    have hagree : transcript next u q = transcript next v q := by
      apply transcript_eq_of_agree
      intro i hi
      rw [hkey, hkey, (hv _ _).mpr (hmiss ⟨i, by omega⟩)]
    have he := congrFun (hnext u v hagree) (p j)
    rw [hp, hp] at he
    exact (hv _ _).mp (eq_of_rank_eq he) rfl
  · intro hq
    have : Nonempty (Admissible z) := ⟨p start⟩
    let ask (i : Fin q) := p (if hi : i.val < b then ⟨i.val, hi⟩ else start)
    apply of_fixed
    refine ⟨ask, fun u v h ↦ funext fun probe ↦ ?_⟩
    have hdist (t : Fin b) (o : Bool) :
        mismatches u (cut m (e t).val o) = mismatches v (cut m (e t).val o) := by
      have hr := h (t.castLE hq)
      have hr' : profile z u (p t) = profile z v (p t) := by
        simpa [ask, t.isLt] using hr
      rw [hp, hp] at hr'
      have hme := eq_of_rank_eq hr'
      by_cases ho : o = orient t
      · rwa [ho]
      · cases h₁ : orient t <;> cases o <;> simp only [h₁, cut_false, cut_true] at hme ⊢
        all_goals
          have hu := mismatches_flip u (prefixWord (e t).castSucc)
          have hv := mismatches_flip v (prefixWord (e t).castSucc)
          omega
    rw [hkey, hkey, hdist]

private theorem relabel_cut (hk : 2 ≤ k) (s : Word k)
    (w : Word (2 * k)) (hw : Realizable (relabel s) w) :
    ∃ j ∈ available s, ∃ o : Bool, w = cut (2 * k) j.val o := by
  obtain ⟨hw, he⟩ := (relabel_menu (by omega) s w).mp hw
  obtain ⟨r, _, rfl⟩ := (strip_menu (by omega) w).mp hw
  obtain ⟨j, o, hrow⟩ := row_cut r
  refine ⟨j, mem_available.mpr (prefix_realized hk s j.castSucc ?_), o, hrow⟩
  intro i hi
  have hh := he (left i)
  rw [hrow, partner_left hi] at hh
  intro h
  change j.val = 2 * i.val + 1 at h
  cases o <;> simp [cut, left, right, h] at hh

/-- Deterministic adaptation saves no queries in the worst case on any partially exchanged strip. -/
theorem relabel_extracts_iff (hk : 2 ≤ k) (s : Word k) (q : ℕ) :
    Extracts (relabel s) q ↔ 2 * k ≤ q + (Finset.univ.filter fun i ↦ s i = true).card := by
  let A := available s
  let e := A.orderEmbOfFin rfl
  have hcard := available_card hk s
  have hswap := Finset.card_filter_le Finset.univ (fun i : Fin k ↦ s i = true)
  rw [Finset.card_univ, Fintype.card_fin] at hswap
  have hb : 2 ≤ A.card := by dsimp [A]; omega
  have hbase (t : Fin A.card) : ∃ o, Realizable (relabel s) (cut (2 * k) (e t).val o) := by
    exact ⟨false, cut_false (e t) ▸ mem_available.mp ((A.orderIsoOfFin rfl t).property)⟩
  have hmenu (w) (hw : Realizable (relabel s) w) :
      ∃ (t : Fin A.card) (o : Bool), w = cut (2 * k) (e t).val o := by
    obtain ⟨j, hj, o, he⟩ := relabel_cut hk s w hw
    obtain ⟨t, ht⟩ := (A.orderIsoOfFin rfl).surjective ⟨j, hj⟩
    have h : e t = j := congrArg Subtype.val ht
    exact ⟨t, o, by simpa [h] using he⟩
  rw [extracts_iff_of_cyclic_menu hb e hbase hmenu]
  change A.card + _ = 2 * k at hcard
  omega

/-- The full twice-in-order menu needs one adaptive read per hidden bit. -/
theorem full_menu_extracts_iff (hm : 2 ≤ m)
    (hmenu : ∀ w, Realizable z w ↔ ∃ r, w = PatternSynthesis.row r) :
    Extracts z q ↔ m ≤ q := by
  apply extracts_iff_of_cyclic_menu hm (OrderIso.refl (Fin m)).toOrderEmbedding
  · exact fun t ↦ ⟨false, (hmenu _).mpr ⟨_, cut_row t false⟩⟩
  · intro w hw
    obtain ⟨r, rfl⟩ := (hmenu _).mp hw
    exact row_cut r

/-- Raising the final site to complete the menu does not change the adaptive threshold. -/
theorem raised_extracts_iff (hm : 2 ≤ m) (q : ℕ) :
    Extracts (full m) q ↔ m ≤ q :=
  full_menu_extracts_iff hm (full_movable (by omega)).at_center.2

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.AdaptiveProfile

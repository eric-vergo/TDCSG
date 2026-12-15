/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinSectionCorrection

/-! # Transposition lifts with inactive fixed sites -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)} {p q : Perm ι} {s : ι → ℂˣ}

/-- Conjugation relabels the phases at fixed sites, independently of the access phases. -/
theorem Reach.exists_conj (hs : Reach T p s) (hq : q ∈ position T) :
    ∃ v, Reach T (q * p * q⁻¹) v ∧ ∀ i, p i = i → v (q i) = s i := by
  obtain ⟨u, hu⟩ := hq
  refine ⟨_, (hu.mul hs).mul hu.inv, fun i hi ↦ ?_⟩
  simp [hi, mul_comm]

private theorem eq_top_of_even_cycle {G : Subgroup (Perm ι)}
    (hn : ∀ g ∈ G, ∀ q : Perm ι, q * g * q⁻¹ ∈ G)
    (hp : p ∈ G) (hc : p.IsCycle) (he : Even p.support.card) : G = ⊤ := by
  by_cases htwo : p.support.card = 2
  · obtain ⟨x, y, hxy, rfl⟩ := Perm.card_support_eq_two.mp htwo
    rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
    rintro _ ⟨a, b, hab, rfl⟩
    obtain ⟨q, hq⟩ := isConj_iff.mp (Perm.isConj_swap hxy hab)
    exact hq ▸ hn _ hp q
  have hcycle := hc
  obtain ⟨x, hx, _⟩ := hcycle
  have hnext : p (p x) ≠ x := by
    intro h
    have hp2 : p ^ 2 = 1 := (hc.pow_eq_one_iff' hx).mpr (by simpa [pow_two] using h)
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hp2
    rw [hc.orderOf] at hd
    have hb := Perm.two_le_card_support_of_ne_one (f := p) hc.ne_one
    have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let t := swap x (p x)
  let c := swap (p x) x * swap (p x) (p (p x))
  have hcomm : c = (t * p * t⁻¹) * p⁻¹ := by
    rw [show c = t * swap (p x) (p (p x)) from by simp only [c, t, swap_comm (p x) x]]
    rw [show swap (p x) (p (p x)) = p * t * p⁻¹ by
      rw [mul_swap_eq_swap_mul, mul_inv_cancel_right]]
    simp [t, mul_assoc]
  have hcg : c ∈ G := hcomm ▸ G.mul_mem (hn _ hp t) (G.inv_mem hp)
  have ht : c.IsThreeCycle := Perm.isThreeCycle_swap_mul_swap_same hx
    (p.injective.ne hx.symm) hnext.symm
  have halt : alternatingGroup ι ≤ G := by
    rw [← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro g hg
    change g.IsThreeCycle at hg
    obtain ⟨q, hq⟩ := isConj_iff.mp (ht.isCycle.isConj hg.isCycle
      (ht.card_support.trans hg.card_support.symm))
    exact hq ▸ hn _ hcg q
  rw [eq_top_iff]
  intro g _
  rcases Int.units_eq_one_or (Perm.sign g) with hs | hs
  · exact halt (Perm.mem_alternatingGroup.mpr hs)
  have hg : p⁻¹ * g ∈ alternatingGroup ι := by
    rw [Perm.mem_alternatingGroup, map_mul, map_inv, hc.sign, he.neg_one_pow, hs]
    simp
  simpa using G.mul_mem hp (halt hg)

/-- An even cycle gives a lift of any swap that stays inactive outside a relabelled
copy of the cycle support. -/
theorem reach_swap_on_support (hpos : position T = ⊤) {a : Turn ι} (ha : a ∈ T)
    (he : Even a.p.support.card) {x y : ι} (hxy : x ≠ y) :
    ∃ (v : ι → ℂˣ) (S : Finset ι), Reach T (swap x y) v ∧
      (swap x y).support ⊆ S ∧ S.card = a.p.support.card ∧ ∀ i ∉ S, v i = 1 := by
  let S := a.p.support
  let β := {i : ι // i ∈ S}
  let : Fintype β := Subtype.fintype (fun i : ι ↦ i ∈ S)
  let E : Perm β →* Perm ι := Perm.ofSubtype
  let G : Subgroup (Perm β) :=
    { carrier := {g | ∃ v, Reach T (E g) v ∧ ∀ i ∉ S, v i = 1}
      one_mem' := ⟨1, by simp [map_one, Reach.one]⟩
      mul_mem' := by
        rintro g h ⟨v, hv, hvS⟩ ⟨w, hw, hwS⟩
        rw [Set.mem_ofPred_eq, map_mul]
        exact ⟨_, hv.mul hw, fun i hi ↦ by
          rw [show E h i = i from Perm.ofSubtype_apply_of_not_mem h hi, hvS i hi, hwS i hi,
            one_mul]⟩
      inv_mem' := by
        rintro g ⟨v, hv, hvS⟩
        rw [Set.mem_ofPred_eq, map_inv]
        exact ⟨_, hv.inv, fun i hi ↦ by
          rw [← map_inv, show E g⁻¹ i = i from Perm.ofSubtype_apply_of_not_mem g⁻¹ hi,
            hvS i hi, inv_one]⟩ }
  have hn (g : Perm β) (hg : g ∈ G) (q : Perm β) : q * g * q⁻¹ ∈ G := by
    obtain ⟨v, hv, hS⟩ := hg
    obtain ⟨w, hw, hrel⟩ := hv.exists_conj (q := E q) (by simp [hpos])
    refine ⟨w, by simpa only [map_mul, map_inv] using hw, fun i hi ↦ ?_⟩
    have hfix (r : Perm β) : E r i = i := Perm.ofSubtype_apply_of_not_mem r hi
    simpa only [hfix q] using (hrel i (hfix g)).trans (hS i hi)
  let c : Perm β := a.p.subtypePerm fun _ ↦ Perm.apply_mem_support
  have hEc : E c = a.p := Perm.ofSubtype_subtypePerm _ fun _ h ↦ Perm.mem_support.mpr h
  obtain ⟨u, hu, _⟩ := a.cycle
  let l : β := ⟨u, Perm.mem_support.mpr hu⟩
  let r : β := ⟨a.p u, Perm.apply_mem_support.mpr l.property⟩
  have hc : c.IsCycle := by
    refine ⟨l, fun h ↦ hu (congrArg Subtype.val h), fun b _ ↦ ?_⟩
    exact (a.cycle.sameCycle hu (Perm.mem_support.mp b.property)).subtypePerm
  have hce : Even c.support.card := by
    rw [← hEc, show (E c).support = c.support.map _ from Perm.support_ofSubtype c,
      Finset.card_map] at he
    exact he
  have hcg : c ∈ G := ⟨a.phase, hEc ▸ Reach.step ha, fun i hi ↦ ite_eq_right hi⟩
  have hG := eq_top_of_even_cycle hn hcg hc hce
  obtain ⟨v, hv, hvs⟩ : swap l r ∈ G := by rw [hG]; trivial
  have hv' : Reach T (swap (l : ι) (r : ι)) v := by
    change Reach T (Perm.ofSubtype (p := fun i ↦ i ∈ S) (swap l r)) v at hv
    rwa [Perm.ofSubtype_swap_eq] at hv
  obtain ⟨q, hq⟩ := isConj_iff.mp (Perm.isConj_swap hu.symm hxy)
  obtain ⟨w, hw, hrel⟩ := hv'.exists_conj (q := q) (by simp [hpos])
  refine ⟨w, S.map q.toEmbedding, hq ▸ hw, ?_, Finset.card_map _, fun i hi ↦ ?_⟩
  · rw [← hq, Perm.support_conj]
    apply Finset.map_subset_map.mpr
    rw [Perm.support_swap hu.symm, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨l.property, r.property⟩
  · have hj : q⁻¹ i ∉ S := fun hj ↦ hi (Finset.mem_map.mpr ⟨_, hj, q.apply_symm_apply i⟩)
    have hfix : swap (l : ι) (r : ι) (q⁻¹ i) = q⁻¹ i := by
      exact swap_apply_of_ne_of_ne (fun h ↦ hj (h ▸ l.property))
        (fun h ↦ hj (h ▸ r.property))
    simpa only [Perm.inv_def, apply_symm_apply] using (hrel _ hfix).trans (hvs _ hj)

private theorem clean_swap (hn : 5 ≤ Fintype.card ι) (hpos : position T = ⊤)
    {x y k : ι} (hs : Reach T (swap x y) s) (hk : swap x y k = k) (hsk : s k = 1) :
    ∃ v, Reach T (swap x y) v ∧ ∀ i, swap x y i = i → v i = 1 := by
  let p := swap x y
  let f (l i : ι) :=
    if p l = l then (if i = x then s l else 1) / (if i = l then s l else 1) else 1
  have hx (hxy : x ≠ y) : p x ≠ x := by simpa [p] using hxy.symm
  by_cases hxy : x = y
  · subst y
    refine ⟨1, ?_, fun _ _ ↦ rfl⟩
    rw [swap_self]
    exact .one
  have hrow (l : ι) : Reach T 1 (f l) := by
    by_cases hl : p l = l
    · have hf (i : ι) : f l i =
          (if i = x then s l else 1) / (if i = l then s l else 1) := ite_eq_left hl
      by_cases hlk : l = k
      · subst l
        rw [show f k = 1 from funext fun i ↦ by simp [f, hsk]]
        exact .one
      have hlt : ({x, y, k, l} : Finset ι).card < (Finset.univ : Finset ι).card := by
        rw [Finset.card_univ]
        have hcard : ({x, y, k, l} : Finset ι).card ≤ 4 := by
          calc
            _ ≤ ({y, k, l} : Finset ι).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({k, l} : Finset ι).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) _
            _ ≤ 4 := by rw [Finset.card_pair (Ne.symm hlk)]
        omega
      obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      let q := swap k l
      have e : q * p * q⁻¹ = p := by
        rw [← show p * q = q * p from by rw [mul_swap_eq_swap_mul, hk, hl], mul_inv_cancel_right]
      obtain ⟨t, ht, ht'⟩ := hs.exists_conj (q := q) (by simp [hpos])
      let u (i : ι) := t i / s i
      have hu : Reach T 1 u := (e ▸ ht).ratio hs
      have htm : q m = m := swap_apply_of_ne_of_ne hm.2.2.1 hm.2.2.2
      have hum : u m = 1 := by
        have h := ht' m (swap_apply_of_ne_of_ne hm.1 hm.2.1)
        rw [htm] at h
        simp [u, h]
      have hul : u l = (s l)⁻¹ := by
        have h := ht' k hk
        rw [show q k = l from swap_apply_left k l, hsk] at h
        simp [u, h]
      let g := swap l m
      have hpair := hu.ratio (hu.pull (p := g) (by simp [hpos]))
      have hpull := hpair.pull (p := swap x m) (by simp [hpos])
      have hlx : l ≠ x := fun h ↦ hx hxy (h ▸ hl)
      have hlm : l ≠ m := Ne.symm hm.2.2.2
      have hxm : x ≠ m := Ne.symm hm.1
      convert hpull using 1
      funext i
      rw [hf]
      by_cases hil : i = l
      · subst i
        simp [g, swap_apply_of_ne_of_ne hlx hlm, hul, hum, hlx]
      by_cases hix : i = x
      · subst i
        simp [g, hul, hum, hlx.symm]
      by_cases him : i = m
      · subst i
        simp [g, swap_apply_of_ne_of_ne hlx.symm hxm, hm.1, hm.2.2.2]
      simp [g, swap_apply_of_ne_of_ne hix him, swap_apply_of_ne_of_ne hil him, hix, hil]
    · have hf : f l = 1 := funext fun _ ↦ ite_eq_right hl
      rw [hf]
      exact .one
  have hdiag := Reach.diagonal_prod _ hrow Finset.univ
  refine ⟨_, hs.mul hdiag, fun i hi ↦ ?_⟩
  have hix : i ≠ x := fun h ↦ hx hxy (h ▸ hi)
  simp only [Perm.one_apply, f, hix, ite_false]
  rw [show (∏ j, (if p j = j then (1 : ℂˣ) / (if i = j then s j else 1) else 1)) =
      1 / s i from ?_, one_div, mul_inv_cancel]
  rw [Finset.prod_eq_single i]
  · rw [ite_eq_left hi, ite_eq_left rfl]
  · intro j _ hji
    simp [hji.symm]
  · simp

/-- If the symmetric position group is attained and there is a proper even turn,
every transposition has an attained row with phase one at all its fixed sites. -/
theorem reach_swap_fixed_one (hpos : position T = ⊤) {a : Turn ι} (ha : a ∈ T)
    (he : Even a.p.support.card) (hproper : a.p.support ≠ Finset.univ)
    {x y : ι} (hxy : x ≠ y) :
    ∃ s, Reach T (swap x y) s ∧ ∀ i, swap x y i = i → s i = 1 := by
  obtain ⟨s, S, hs, hsub, hcard, hphase⟩ := reach_swap_on_support hpos ha he hxy
  by_cases htwo : a.p.support.card = 2
  · have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard, htwo, Perm.support_swap hxy, Finset.card_pair hxy])
    exact ⟨s, hs, fun i hi ↦ hphase i (heq ▸ Perm.notMem_support.mpr hi)⟩
  have hlt : a.p.support.card < Fintype.card ι :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hproper)
  have hmin := a.cycle.two_le_card_support
  have hfive : 5 ≤ Fintype.card ι := by
    rw [Nat.even_iff] at he
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S) (t := Finset.univ) (by rwa [hcard, Finset.card_univ])
  exact clean_swap hfive hpos hs (Perm.notMem_support.mp (fun h ↦ hk (hsub h))) (hphase k hk)

end TDCSG.Physics.SpinSection

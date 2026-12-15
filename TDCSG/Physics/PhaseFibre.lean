/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PhaseFibreNormalize

/-! # Phase fibres from a commutative table of turn data -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)} {d : ι → ℂˣ} {p : Perm ι} {s : ι → ℂˣ}

theorem Reach.mem_phaseTable (h : Reach T p s) (i : ι) :
    (signature p, ∏ j, s j, phaseTwist d p s i) ∈ phaseTable T d := by
  induction h generalizing i with
  | one =>
    simpa only [map_one, phaseTwist_one, Pi.one_apply, Finset.prod_const_one] using
      (show (1, 1, 1) ∈ phaseTable T d from (phaseTable T d).one_mem)
  | step ha =>
    rw [Turn.product]
    exact Subgroup.subset_closure ⟨_, ha, i, rfl⟩
  | @mul p q s t _ _ ih ih' =>
    rw [map_mul, Finset.prod_mul_distrib, Equiv.prod_comp q s, phaseTwist_mul]
    exact (phaseTable T d).mul_mem (ih (q i)) (ih' i)
  | @inv p s _ ih =>
    rw [map_inv, Finset.prod_inv_distrib, Equiv.prod_comp p⁻¹ s, phaseTwist_inv]
    exact (phaseTable T d).inv_mem (ih (p⁻¹ i))

/-- Generator ratios appear in the table as pure scalar adjustments. -/
theorem phaseTable_scalar_mem {z : ℂˣ} (hz : z ∈ phaseDefects T d) :
    (1, 1, z) ∈ phaseTable T d := by
  have hle : phaseDefects T d ≤
      (phaseTable T d).comap ((MonoidHom.inr ℂˣ (ℂˣ × ℂˣ)).comp (MonoidHom.inr ℂˣ ℂˣ)) := by
    rw [phaseDefects, Subgroup.closure_le]
    rintro _ ⟨a, ha, i, j, rfl⟩
    have hi : (signature a.p, (-1 : ℂˣ), phaseTwist d a.p a.phase i) ∈ phaseTable T d :=
      Subgroup.subset_closure ⟨a, ha, i, rfl⟩
    have hj : (signature a.p, (-1 : ℂˣ), phaseTwist d a.p a.phase j) ∈ phaseTable T d :=
      Subgroup.subset_closure ⟨a, ha, j, rfl⟩
    change (1, 1, phaseTwist d a.p a.phase i / phaseTwist d a.p a.phase j) ∈ phaseTable T d
    simpa only [Prod.div_def, div_self'] using (phaseTable T d).div_mem hi hj
  exact hle hz

private theorem Reach.phaseTwist_eq_mod (hd : phaseDefects T d = phaseRatios T)
    (hs : Reach T p s) (i j : ι) :
    (phaseTwist d p s i : ℂˣ ⧸ phaseRatios T) = phaseTwist d p s j :=
  QuotientGroup.eq_iff_div_mem.mpr (hd ▸ hs.phaseTwist_div_mem_phaseDefects i j)

private def reachedTriples (hd : phaseDefects T d = phaseRatios T) (o : ι) :
    Subgroup (Perm ι × ℂˣ × (ℂˣ ⧸ phaseRatios T)) where
  carrier := {x | ∃ s, Reach T x.1 s ∧ (∏ i, s i) = x.2.1 ∧
    (phaseTwist d x.1 s o : ℂˣ ⧸ phaseRatios T) = x.2.2}
  one_mem' := ⟨1, Reach.one, by simp, by simp⟩
  mul_mem' := by
    rintro ⟨p, x, z⟩ ⟨q, y, w⟩ ⟨s, hs, rfl, hz⟩ ⟨t, ht, rfl, hw⟩
    refine ⟨_, hs.mul ht, ?_, ?_⟩
    · simp only [Finset.prod_mul_distrib, Equiv.prod_comp q s, Prod.mul_def]
    · simp only [phaseTwist_mul, Prod.mul_def, QuotientGroup.mk_mul]
      rw [hs.phaseTwist_eq_mod hd (q o) o, hz, hw]
  inv_mem' := by
    rintro ⟨p, x, z⟩ ⟨s, hs, rfl, hz⟩
    refine ⟨_, hs.inv, ?_, ?_⟩
    · change (∏ i, (s (p⁻¹ i))⁻¹) = (∏ i, s i)⁻¹
      rw [Finset.prod_inv_distrib, Equiv.prod_comp p⁻¹ s]
    · change (phaseTwist d p⁻¹ (fun i ↦ (s (p⁻¹ i))⁻¹) o : ℂˣ ⧸ phaseRatios T) = z⁻¹
      change (phaseTwist d p s o : ℂˣ ⧸ phaseRatios T) = z at hz
      rw [phaseTwist_inv, QuotientGroup.mk_inv, hs.phaseTwist_eq_mod hd (p⁻¹ o) o, hz]

private theorem Reach.mem_reachedTriples (hd : phaseDefects T d = phaseRatios T)
    (o : ι) (hs : Reach T p s) :
    (p, ∏ i, s i, (phaseTwist d p s o : ℂˣ ⧸ phaseRatios T)) ∈ reachedTriples hd o :=
  ⟨s, hs, rfl, rfl⟩

private theorem alternating_mem_reachedTriples (hpos : position T = ⊤)
    (hd : phaseDefects T d = phaseRatios T) (o : ι) (hp : p ∈ alternatingGroup ι) :
    (p, 1, 1) ∈ reachedTriples hd o := by
  let G := reachedTriples hd o
  let H := G.comap (MonoidHom.inl (Perm ι) (ℂˣ × (ℂˣ ⧸ phaseRatios T)))
  have hcomm (p q : Perm ι) : p * q * p⁻¹ * q⁻¹ ∈ H := by
    obtain ⟨s, hs⟩ : p ∈ position T := by simp [hpos]
    obtain ⟨t, ht⟩ : q ∈ position T := by simp [hpos]
    have hx := hs.mem_reachedTriples hd o
    have hy := ht.mem_reachedTriples hd o
    have hx' := G.inv_mem hx
    have hy' := G.inv_mem hy
    change (p * q * p⁻¹ * q⁻¹, 1, 1) ∈ G
    simpa [Prod.mul_def, mul_assoc, mul_left_comm] using G.mul_mem
      (G.mul_mem (G.mul_mem hx hy) hx') hy'
  suffices alternatingGroup ι ≤ H from this hp
  rw [← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro p hp
  change p.IsThreeCycle at hp
  obtain ⟨i, hi, _⟩ := hp.isCycle
  let u := swap i (p i)
  let v := swap (p i) (p (p i))
  have he : p = u * v := hp.eq_swap_mul_swap_iff_mem_support.mpr (Perm.mem_support.mpr hi)
  have hsq : p ^ 2 = p⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    simpa only [hp.orderOf] using pow_orderOf_eq_one p
  have h : v * u * v⁻¹ * u⁻¹ = p := calc
    v * u * v⁻¹ * u⁻¹ = (u * v)⁻¹ ^ 2 := by simp [u, v, pow_two, mul_assoc]
    _ = p := by rw [← he, inv_pow, hsq, inv_inv]
  exact h ▸ hcomm v u

private theorem signature_eq_one_iff : signature p = 1 ↔ p ∈ alternatingGroup ι := by
  rw [Perm.mem_alternatingGroup]
  rcases Int.units_eq_one_or (Perm.sign p) with h | h
  · simp [signature, h]
  · rw [signature_neg h, h]
    have hn : (-1 : ℂˣ) ≠ 1 := fun h ↦
      (show (-1 : ℂ) ≠ 1 by norm_num) (congrArg Units.val h)
    simp [hn]

private theorem attained_of_phaseTable (hpos : position T = ⊤)
    (hd : phaseDefects T d = phaseRatios T) (o : ι)
    (ht : (signature p, ∏ i, s i, phaseTwist d p s o) ∈ phaseTable T d) :
    (p, ∏ i, s i, (phaseTwist d p s o : ℂˣ ⧸ phaseRatios T)) ∈ reachedTriples hd o := by
  let G := reachedTriples hd o
  let F : Perm ι × ℂˣ × (ℂˣ ⧸ phaseRatios T) →* ℂˣ × ℂˣ × (ℂˣ ⧸ phaseRatios T) :=
    signature.prodMap (MonoidHom.id _)
  let f : ℂˣ × ℂˣ × ℂˣ →* ℂˣ × ℂˣ × (ℂˣ ⧸ phaseRatios T) :=
    (MonoidHom.id _).prodMap ((MonoidHom.id _).prodMap (QuotientGroup.mk' (phaseRatios T)))
  have hle : phaseTable T d ≤ (G.map F).comap f := by
    rw [phaseTable, Subgroup.closure_le]
    rintro _ ⟨a, ha, i, rfl⟩
    have hs : Reach T a.p a.phase := .step ha
    refine ⟨_, hs.mem_reachedTriples hd o, ?_⟩
    change (signature a.p, ∏ j, a.phase j, (phaseTwist d a.p a.phase o : ℂˣ ⧸ phaseRatios T)) =
      (signature a.p, -1, (phaseTwist d a.p a.phase i : ℂˣ ⧸ phaseRatios T))
    rw [a.product, hs.phaseTwist_eq_mod hd o i]
  obtain ⟨⟨q, v, z⟩, hq, he⟩ := hle ht
  change (signature q, v, z) =
    (signature p, ∏ i, s i, (phaseTwist d p s o : ℂˣ ⧸ phaseRatios T)) at he
  have hz := congrArg Prod.snd he
  obtain rfl : v = ∏ i, s i := congrArg Prod.fst hz
  obtain rfl : z = (phaseTwist d p s o : ℂˣ ⧸ phaseRatios T) := congrArg Prod.snd hz
  have hsignEq : signature q = signature p := congrArg Prod.fst he
  have hsign : p * q⁻¹ ∈ alternatingGroup ι := signature_eq_one_iff.mp (by
    rw [map_mul, map_inv, hsignEq, mul_inv_cancel])
  have hp := alternating_mem_reachedTriples hpos hd o hsign
  simpa only [Prod.mul_def, inv_mul_cancel_right, mul_inv_cancel_right, one_mul] using
    G.mul_mem hp hq

/-- Full fibre test using generator data. Once the normalization has the correct
defects, the test applies in every degree including the empty register. -/
theorem reach_iff_phaseTable (hpos : position T = ⊤) (hd : phaseDefects T d = phaseRatios T) :
    Reach T p s ↔
      (∀ i j, phaseTwist d p s i / phaseTwist d p s j ∈ phaseDefects T d) ∧
      (∀ i, (signature p, ∏ j, s j, phaseTwist d p s i) ∈ phaseTable T d) := by
  refine ⟨fun h ↦ ⟨h.phaseTwist_div_mem_phaseDefects, h.mem_phaseTable⟩, ?_⟩
  rintro ⟨hs, htable⟩
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    rw [Subsingleton.elim p 1, Subsingleton.elim s 1]
    exact Reach.one
  | inr hnonempty =>
    obtain ⟨o⟩ := hnonempty
    obtain ⟨t, ht, hprod, ho⟩ := attained_of_phaseTable hpos hd o (htable o)
    have hratio (i : ι) : s i / t i ∈ phaseRatios T := by
      have h := (QuotientGroup.eq_iff_div_mem (N := phaseRatios T)).mp (calc
        (phaseTwist d p s i : ℂˣ ⧸ phaseRatios T) = phaseTwist d p s o :=
          QuotientGroup.eq_iff_div_mem.mpr (hd ▸ hs i o)
        _ = phaseTwist d p t o := ho.symm
        _ = phaseTwist d p t i := ht.phaseTwist_eq_mod hd o i)
      rwa [phaseTwist, phaseTwist, div_div_div_cancel_right, mul_div_mul_right_eq_div] at h
    have hu := reach_of_mem_phaseRatios_of_prod_eq_one hpos hratio (by
      rw [Finset.prod_div_distrib, hprod, div_self'])
    convert ht.mul hu using 1
    · simp
    · funext i
      simp [mul_comm (t i)]

private theorem Reach.phaseTwist_mem_of_proper_turns
    (hd : phaseDefects T d = phaseRatios T) (hproper : ∀ a ∈ T, a.p.support ≠ Finset.univ)
    (h : Reach T p s) (i : ι) : phaseTwist d p s i ∈ phaseRatios T := by
  induction h generalizing i with
  | one => simp
  | step ha =>
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (t := Finset.univ) (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (hproper _ ha)))
    have hfix := Perm.notMem_support.mp hk
    have h := hd ▸ (Reach.step ha).phaseTwist_div_mem_phaseDefects (d := d) i k
    rwa [phaseTwist_fixed hfix, Turn.phase, ite_eq_right hk, div_one] at h
  | @mul p q s t _ _ ih ih' =>
    rw [phaseTwist_mul]
    exact (phaseRatios T).mul_mem (ih (q i)) (ih' i)
  | @inv p s _ ih =>
    rw [phaseTwist_inv]
    exact (phaseRatios T).inv_mem (ih (p⁻¹ i))

/-- With proper turns, the diagonal rows are precisely the ratio-valued rows of
product one, together with the rows of product minus one if there is an odd turn. -/
theorem reach_one_iff_of_proper_turns (hn : 5 ≤ Fintype.card ι) (hpos : position T = ⊤)
    (hproper : ∀ a ∈ T, a.p.support ≠ Finset.univ) :
    Reach T 1 s ↔ (∀ i, s i ∈ phaseRatios T) ∧
      ((∏ i, s i) = 1 ∨ oddTurn T ∧ (∏ i, s i) = -1) := by
  obtain ⟨d, hd⟩ := exists_phaseDefects_eq_phaseRatios hn hpos
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · intro i
    simpa using h.phaseTwist_mem_of_proper_turns hd hproper i
  · by_cases ht : oddTurn T
    · have hh := congrArg Units.val h.product_sq
      rw [Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff] at hh
      rcases hh with hh | hh
      · exact .inl (Units.ext hh)
      · exact .inr ⟨ht, Units.ext hh⟩
    · exact .inl (by simpa using h.product ht)
  · rintro ⟨hs, hp | ⟨⟨a, ha, ho⟩, hp⟩⟩
    · exact reach_of_mem_phaseRatios_of_prod_eq_one hpos hs hp
    let t (i : ι) : ℂˣ := if i ∈ a.p.support then -1 else 1
    have ht : Reach T 1 t := Turn.full ha
    have hprod : ∏ i, t i = -1 := by
      simp only [t, ← Finset.prod_filter, Finset.prod_const, Finset.filter_mem_eq_inter,
        Finset.univ_inter, ho.neg_one_pow]
    have hmem (i : ι) : t i ∈ phaseRatios T := by
      simpa using ht.phaseTwist_mem_of_proper_turns hd hproper i
    have hu := reach_of_mem_phaseRatios_of_prod_eq_one hpos
      (fun i ↦ (phaseRatios T).div_mem (hs i) (hmem i)) (by
        rw [Finset.prod_div_distrib, hp, hprod, div_self'])
    simpa using hu.mul ht

end TDCSG.Physics.SpinSection

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenMissingDirection
public import TDCSG.CriticalRadius.SplitExamples
import TDCSG.CriticalRadius.SevenChordCopy
import TDCSG.CriticalRadius.SevenDirectionSearch
import TDCSG.CriticalRadius.SevenDirections
import TDCSG.CriticalRadius.SevenLocalCopy

/-!
# The order-seven obstruction to a three-coset cover

An infinite-range switch walk uses all seven directions at radii at most `1.6236`, or at
radii at most `1.7` under a finite dense coset cover with a proper integer height. Three
coset representatives would account for these directions with at most two extra generators,
contradicting rational independence.
-/

@[expose] public section

open Complex Metric Set
open scoped BigOperators Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

private theorem center_difference {x y : ℂ}
    (hx : x ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hy : y ∈ ({leftCenter, rightCenter} : Set ℂ)) (hne : y ≠ x) : y - x = 2 ∨ y - x = -2 := by
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | contradiction | norm_num [leftCenter, rightCenter]

private theorem sum_representative_difference {A : Finset ℂ} {b b₀ : ℂ} (hb : b ∈ A) :
    letI := Classical.decEq ℂ
    ∑ j : A.erase b₀, (if (j : ℂ) = b then (1 : ℤ) else 0) • ((j : ℂ) - b₀) = b - b₀ := by
  classical
  change ∑ j : A.erase b₀, (if (j : ℂ) = b then (1 : ℤ) else 0) • ((j : ℂ) - b₀) = _
  by_cases h : b = b₀
  · subst b
    rw [sub_self]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [(Finset.mem_erase.1 j.2).1]
  · let j₀ : A.erase b₀ := ⟨b, Finset.mem_erase.2 ⟨h, hb⟩⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj
      have hne : (j : ℂ) ≠ b := fun he ↦ hj (Subtype.ext he)
      simp [hne]
    · simp

/-- An alternating order-seven switch walk that uses all seven directions requires at least
four coset representatives for any covering subgroup with a proper integer height. -/
theorem four_le_card_dense_coset_cover_of_all_directions {a c : ℕ → ℂ} {k : ℕ → Fin 7}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hswitch : ∀ i, c (i + 1) ≠ c i)
    (hdir : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (hsurj : Function.Surjective k) : 4 ≤ A.card := by
  classical
  by_contra! hA
  choose i hi using fun j : Fin 6 ↦ hsurj j.castSucc
  choose b hb hoffset using hcoset
  let J := ↥(A.erase (b 0))
  let U (j : J) : ℂ := (j : ℂ) - b 0
  let m (i : ℕ) (j : J) : ℤ := if (j : ℂ) = b i then 1 else 0
  have hsum (i : ℕ) : ∑ j : J, m i j • U j = b i - b 0 :=
    sum_representative_difference (b₀ := b 0) (hb i)
  have hcoeff (j : Fin 6) : ∃ e : J → ℤ, 2 * ζ ^ (j : ℕ) - ∑ t : J, e t • U t ∈ H := by
    let e (t : J) := m (i j + 1) t - m (i j) t
    have hrep : ∑ t : J, e t • U t = b (i j + 1) - b (i j) := by
      calc
        _ = ∑ t : J, (m (i j + 1) t • U t - m (i j) t • U t) :=
          Finset.sum_congr rfl fun t _ ↦ sub_zsmul _ _ _
        _ = _ := by rw [Finset.sum_sub_distrib, hsum, hsum]; ring
    have hmem : a (i j + 1) - a (i j) - ∑ t : J, e t • U t ∈ H := by
      convert H.sub_mem (hoffset (i j + 1)) (hoffset (i j)) using 1
      rw [hrep]
      ring
    rw [hdir (i j), hi j, Fin.val_castSucc] at hmem
    rcases center_difference (hcenter (i j)) (hcenter (i j + 1)) (hswitch (i j)) with hs | hs
    · exact ⟨e, hs ▸ hmem⟩
    · refine ⟨fun t ↦ -e t, ?_⟩
      convert H.neg_mem (hs ▸ hmem) using 1
      simp only [neg_zsmul, Finset.sum_neg_distrib]
      ring
  choose e he using hcoeff
  let Z (j : Fin 6) : H := ⟨2 * ζ ^ (j : ℕ) - ∑ t : J, e j t • U t, he j⟩
  have hscaled : LinearIndependent ℚ (fun j : Fin 6 ↦ 2 * ζ ^ (j : ℕ)) :=
    linearIndependent_seven_zeta_pow.map_injOn (LinearMap.mulLeft ℚ 2)
      (mul_right_injective₀ (two_ne_zero' ℂ)).injOn
  have hind : LinearIndependent ℤ (fun j ↦ (Z j : ℂ) + ∑ t : J, e j t • U t) := by
    simpa [Z] using hscaled.restrict_scalars' ℤ
  have hbound := card_le_three_add_card_of_proper_height h hproper U Z e hind
  have hJ : Fintype.card J ≤ 2 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (hb 0)]
    omega
  simp only [Fintype.card_fin] at hbound
  omega

/-- An infinite-range order-seven switch walk admits an injective alternating walk with root
directions and with all spatial positions in the range of the original walk. -/
theorem exists_injective_alternating_switch_walk_in_range {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ (x y : ℕ → ℂ) (k : ℕ → Fin 7), Function.Injective (fun i ↦ (x i, y i)) ∧
      (range x).Infinite ∧ (range x ⊆ range a) ∧
      (∀ i, y i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, y (i + 1) ≠ y i) ∧
      (∀ i, dist p (x i) ≤ r) ∧
      (∀ i, x (i + 1) - x i = (y (i + 1) - y i) * ζ ^ (k i : ℕ)) := by
  classical
  obtain ⟨x, y, hxyinj, hsub, hxy⟩ :=
    exists_injective_switch_walk_in_range (n := 7) (by decide) hinf hcenter hactive hstep
  have hdata (i : ℕ) : ∃ j : ℕ, a j = x i ∧ c j = y i := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact ⟨j, Prod.mk.inj hj⟩
  choose j hj using hdata
  have hy (i : ℕ) : y i ∈ ({leftCenter, rightCenter} : Set ℂ) := (hj i).2 ▸ hcenter (j i)
  have hx (i : ℕ) : dist p (x i) ≤ r := (hj i).1 ▸ hactive (j i)
  have hxinf : (range x).Infinite := by
    intro hfin
    refine infinite_range_of_injective hxyinj
      ((hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, hy i⟩
  choose t ht using hxy
  let k (i : ℕ) : Fin 7 := ⟨t i % 7, Nat.mod_lt _ (by decide)⟩
  have hdir (i : ℕ) : x (i + 1) - x i = (y (i + 1) - y i) * ζ ^ (k i : ℕ) := by
    change x (i + 1) - x i = (y (i + 1) - y i) * ζ ^ (t i % 7)
    rw [← pow_eq_pow_mod _ (FoldedWalk.zeta_pow_order (n := 7) (by decide)), ← ht i]
    change x (i + 1) - x i = (Letter.factor 7 .a ^ t i * (x (i + 1) - x i)) * ζ ^ t i
    rw [mul_right_comm, FoldedWalk.factor_pow_mul_zeta_pow, one_mul]
  have hswitch (i : ℕ) : y (i + 1) ≠ y i := by
    intro he
    have hxe : x (i + 1) = x i := by simpa [he, sub_eq_zero] using hdir i
    exact Nat.succ_ne_self i (hxyinj (Prod.ext hxe he))
  refine ⟨x, y, k, hxyinj, hxinf, ?_, hy, hswitch, hx, hdir⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨j i, (hj i).1⟩

/-- At radii at most `1.7`, a finite cover of an infinite-range order-seven switch walk by
translates of a dense subgroup with a proper integer height needs at least four representatives. -/
theorem four_le_card_dense_coset_cover {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} {A : Finset ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.7) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ A.card := by
  obtain ⟨x, y, k, -, hxinf, hsub, hy, hswitch, hx, hdir⟩ :=
    exists_injective_alternating_switch_walk_in_range hinf hcenter hactive hstep
  have hxcoset (i : ℕ) : ∃ b ∈ A, x i - b ∈ H := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact hj ▸ hcoset j
  have hrange := range_eq_univ_of_dense_coset_switch_walk hr h hdense hproper hxinf hxcoset hy
    hswitch hx hdir
  exact four_le_card_dense_coset_cover_of_all_directions h hproper hxcoset hy hswitch hdir
    (range_eq_univ.1 hrange)

/-- A lower bound on the number of representatives in every finite coset cover is also a
lower bound on the cardinality of the walk's image in the quotient. -/
theorem le_encard_of_le_card_coset_covers {m : ℕ} {a : ℕ → ℂ} {H : AddSubgroup ℂ}
    (hcard : ∀ A : Finset ℂ, (∀ i, ∃ b ∈ A, a i - b ∈ H) → m ≤ A.card) :
    (m : ENat) ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  classical
  let Q := range fun i ↦ (a i : ℂ ⧸ H)
  change (m : ENat) ≤ Q.encard
  by_cases hQ : Q.Finite
  · choose b hb using fun q : ℂ ⧸ H ↦ QuotientAddGroup.mk_surjective q
    let A := hQ.toFinset.image b
    have hcoset (i : ℕ) : ∃ z ∈ A, a i - z ∈ H :=
      ⟨b (a i : ℂ ⧸ H), Finset.mem_image.2 ⟨_, hQ.mem_toFinset.2 (mem_range_self i), rfl⟩,
        QuotientAddGroup.eq_iff_sub_mem.1 (hb (a i : ℂ ⧸ H)).symm⟩
    rw [hQ.encard_eq_coe_toFinset_card]
    exact_mod_cast (hcard A hcoset).trans Finset.card_image_le
  · simp [Infinite.encard_eq hQ]

/-- At radii at most `1.7`, an infinite-range order-seven switch walk visits at least four
cosets of every dense subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.7) (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact le_encard_of_le_card_coset_covers (m := 4) fun _ hcoset ↦
    four_le_card_dense_coset_cover h hdense hproper hr hinf hcoset hcenter hactive hstep

/-- At radius at most `1.6236`, a finite cover of an infinite-range order-seven switch walk
by cosets of a subgroup with a proper integer height needs at least four representatives. -/
theorem four_le_card_switch_coset_cover {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ A.card := by
  obtain ⟨x, y, k, -, hxinf, hsub, hy, hswitch, hx, hdir⟩ :=
    exists_injective_alternating_switch_walk_in_range hinf hcenter hactive hstep
  have hxcoset (i : ℕ) : ∃ b ∈ A, x i - b ∈ H := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact hj ▸ hcoset j
  have hrange := range_eq_univ_of_infinite_alternating_switch_walk hr hxinf hy hswitch hx hdir
  exact four_le_card_dense_coset_cover_of_all_directions h hproper hxcoset hy hswitch hdir
    (range_eq_univ.1 hrange)

/-- At radius at most `1.6236`, an infinite-range order-seven switch walk visits at least
four cosets of every subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets_of_radius_le {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact le_encard_of_le_card_coset_covers (m := 4) fun _ hcoset ↦
    four_le_card_switch_coset_cover h hproper hr hinf hcoset hcenter hactive hstep

/-- At the order-seven critical radius, an infinite-range switch walk visits at least four
cosets of every dense subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets_criticalRadius {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius 7)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact four_le_encard_switch_cosets h hdense hproper
    (criticalRadius_le_chordCopy.trans (by norm_num)) hinf hcenter hactive hstep

/-- At the certified radius `1.623576492`, an infinite-range order-seven switch walk visits
at least four cosets of every dense subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets_closePair {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ 1.623576492)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact four_le_encard_switch_cosets h hdense hproper (by norm_num) hinf hcenter hactive hstep

/-- At the original candidate radius, an infinite-range order-seven switch walk visits at least
four cosets of every dense subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets_candidate {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ candidate)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact four_le_encard_switch_cosets h hdense hproper
    (candidate_bounds.2.le.trans (by norm_num)) hinf hcenter hactive hstep

end TDCSG.Seven

end

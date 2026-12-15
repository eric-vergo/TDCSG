/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ThreeEdgesBasic
public import TDCSG.Walls.DeletedPulseBounds

/-!
# Sharp clean duration after one unlocated lost tick

At radius two the nominal length is `3 * K - K / 3 - 1` for every cutoff `K ≥ 6`.
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse

open EdgeCrossover (AdmissibleWidth pulse)
open PulseDuration (edge common_record_iff errors)

namespace ThreeEdges

variable {n m u v a b d e S : ℕ}

private theorem first_edge (hn : 6 ≤ n) (hu : AdmissibleWidth n u) (a : ℕ) :
    ∃ (c : Bool) (j : ℕ), edge (pulse n u a) c j ∧ j + 1 ≤ n - n / 3 ∧
      (j + 1 = n - n / 3 → u = n / 3 ∧ a % n = u) := by
  unfold AdmissibleWidth at hu
  have ha := Nat.mod_lt a (by omega : 0 < n)
  by_cases h : a % n < u
  · refine ⟨false, u - (a % n) - 1, ?_, by omega, by omega⟩
    rw [edge_at_residue (by omega) (by omega), ← Nat.add_mod_mod,
      show u - a % n - 1 + a % n = u - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rfl
  · refine ⟨true, n - (a % n) - 1, ?_, by omega, by omega⟩
    rw [edge_at_residue (by omega) (by omega), ← Nat.add_mod_mod,
      show n - a % n - 1 + a % n = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rfl

private theorem triple_or_regular (hn : 6 ≤ n) (hu : AdmissibleWidth n u)
    (hS : 3 * n - n / 3 ≤ S) (hd : 0 < d) (hd' : d ≤ S) :
    HasTriple (dropTick d (pulse n u a)) n S ∨
      (u = n / 3 ∧ S = 3 * n - u ∧ ∀ i < S, dropTick d (pulse n u a) i = pulse n u u i) := by
  obtain ⟨c, j, hj, hj', hlast⟩ := first_edge hn hu a
  have hw := hu
  unfold AdmissibleWidth at hw
  have hx := is_pulse (by omega : 3 ≤ n) hu a
  let f (i : ℕ) := if d ≤ i then i - 1 else i
  by_cases h : f (j + n + n) + 1 < S
  · refine Or.inl ⟨c, f j, f (j + n), f (j + n + n), ?_, ?_, h, ?_, ?_, ?_, ?_⟩
    · unfold f
      split_ifs <;> omega
    · unfold f
      split_ifs <;> omega
    · unfold f
      split_ifs <;> omega
    · exact edge_drop (by omega) (by omega) hd hj
    · exact edge_drop (by omega) (by omega) hd (edge_add_period hx hj)
    · exact edge_drop (by omega) (by omega) hd (edge_add_period hx (edge_add_period hx hj))
  unfold f at h
  have hdS : d = S := by split_ifs at h <;> omega
  obtain ⟨hw', ha⟩ := hlast (by split_ifs at h <;> omega)
  refine Or.inr ⟨hw', by split_ifs at h <;> omega, fun i hi ↦ ?_⟩
  simp only [dropTick, Function.comp_apply, tick, hdS, hi, ↓reduceIte, pulse]
  rw [← Nat.add_mod_mod i a n, ha]

/-- Three equally directed switches survive, except for the boundary record with
exactly two full runs of ones and the minimum width. -/
theorem triple_or_two_runs (hn : 6 ≤ n) (hu : AdmissibleWidth n u)
    (hS : 3 * n - n / 3 ≤ S) (hd : d ≤ S) :
    HasTriple (dropTick d (pulse n u a)) n S ∨
      (u = n / 3 ∧ S = 3 * n - u ∧ ∀ i < S, dropTick d (pulse n u a) i = pulse n u u i) := by
  by_cases h : 0 < d
  · exact triple_or_regular hn hu hS h hd
  have hphase (i : ℕ) (hi : i < S) :
      dropTick S (pulse n u (a + 1)) i = dropTick d (pulse n u a) i := by
    have hd0 : d = 0 := by omega
    simp [dropTick, tick, hi, hd0, pulse, add_right_comm, add_assoc]
  rcases triple_or_regular (a := a + 1) hn hu hS (by omega : 0 < S) le_rfl with ht | ht
  · obtain ⟨c, i, j, k, hij, hjk, hk, hik, he, hf, hg⟩ := ht
    exact Or.inl ⟨c, i, j, k, hij, hjk, hk, hik, (edge_congr hphase (by omega)).mp he,
      (edge_congr hphase (by omega)).mp hf, (edge_congr hphase hk).mp hg⟩
  · obtain ⟨hw, hs, heq⟩ := ht
    exact Or.inr ⟨hw, hs, fun i hi ↦ (hphase i hi).symm.trans (heq i hi)⟩

private theorem fall_gap {p q : ℕ} (hv : 0 < v) (hm : v < m) (hpq : p < q)
    (hp : edge (pulse m v b) true p) (hq : edge (pulse m v b) false q) : p + v ≤ q := by
  simp only [edge_at_residue hv hm, ite_true, Bool.false_eq_true, ite_false] at hp hq
  by_contra! h
  rw [show q + b = (p + b) + (q - p) by omega, ← Nat.mod_add_mod, hp,
    Nat.mod_eq_sub_mod (by omega : m ≤ m - 1 + (q - p)), Nat.mod_eq_of_lt (by omega)] at hq
  omega

private theorem short_run_needs_loss {i j : ℕ} (hu : 2 ≤ u) (hv : u < v) (hm : v < m)
    (hij : j = i + u) (hi : edge (dropTick e (pulse m v b)) true i)
    (hj : edge (dropTick e (pulse m v b)) false j) : i < e ∧ e ≤ j + 1 := by
  obtain ⟨p, hp, hp', he⟩ := edge_lift hi
  obtain ⟨q, hq, hq', he'⟩ := edge_lift hj
  have := lift_bounds hp hp'
  have := lift_bounds hq hq'
  have hg := fall_gap (by omega) hm (by omega) he he'
  unfold tick at hp hq'
  split_ifs at hp hq' <;> omega

/-- A wider pulse cannot shorten both complete runs of ones with a single loss. -/
theorem two_runs_ne (hn : 6 ≤ n) (hu : u = n / 3) (hv : u < v)
    (hw : AdmissibleWidth m v) (hS : 3 * n - u ≤ S) :
    ¬(∀ i < S, pulse n u u i = dropTick e (pulse m v b) i) := by
  intro he
  let i := n - u - 1
  let j := n - 1
  have hr : edge (pulse n u u) true i := by
    rw [edge_at_residue (by omega) (by omega), show i + u = n - 1 by unfold i; omega,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  have hf : edge (pulse n u u) false j := by
    rw [edge_at_residue (by omega) (by omega), Nat.mod_eq_sub_mod (by unfold j; omega : n ≤ j + u),
      Nat.mod_eq_of_lt (by unfold j; omega)]
    simp only [Bool.false_eq_true, ite_false]
    unfold j
    omega
  have hx := is_pulse (by omega : 3 ≤ n) (u := u) (by unfold AdmissibleWidth; omega) u
  have hm' : v < m := by unfold AdmissibleWidth at hw; omega
  have h₁ := short_run_needs_loss (by omega) hv hm' (i := i) (j := j) (by unfold i j; omega)
    ((edge_congr he (by unfold i; omega)).mp hr) ((edge_congr he (by unfold j; omega)).mp hf)
  have h₂ := short_run_needs_loss (by omega) hv hm' (i := i + n) (j := j + n)
    (by unfold i j; omega) ((edge_congr he (by unfold i; omega)).mp (edge_add_period hx hr))
    ((edge_congr he (by unfold j; omega)).mp (edge_add_period hx hf))
  unfold i j at h₁ h₂
  omega

/-- When the smaller order is at most five, an intact block of eleven readings
contains two edges of the same direction. The larger order cannot fit both. -/
theorem small_order_ne (hn : 3 ≤ n) (hn' : n ≤ 5) (hm : 9 ≤ m) (hS : 22 ≤ S) (hd : d ≤ S)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v) :
    ¬(∀ i < S, dropTick d (pulse n u a) i = dropTick e (pulse m v b) i) := by
  intro he
  let s := if 11 ≤ d then 0 else d
  have hs : s + 11 ≤ S ∧ (s + 11 ≤ d ∨ d ≤ s) := by
    unfold s
    split_ifs <;> omega
  have hblock (i : ℕ) (hi : i < 11) :
      pulse n u (tick d s + a) i = dropTick d (pulse n u a) (s + i) := by
    simp only [pulse, dropTick, Function.comp_apply, tick]
    congr 3
    split_ifs <;> omega
  let x := pulse n u (tick d s + a)
  let y := dropTick e (pulse m v b)
  have hxy (i : ℕ) (hi : i < 11) : x i = (fun i ↦ y (s + i)) i :=
    (hblock i hi).trans (he (s + i) (by omega))
  have hx := is_pulse hn hu (tick d s + a)
  obtain ⟨j, hj, h⟩ := hx true
  have hj₁ : edge x true j := (h j).mpr (Nat.mod_eq_of_lt hj)
  have hj₂ := edge_add_period hx hj₁
  have shift_edge {i : ℕ} (hi : i + 1 < 11) (h : edge x true i) : edge y true (s + i) := by
    simpa only [edge, add_assoc] using (edge_congr hxy hi).mp h
  have hg := survivor_edge_gap (is_pulse (by omega : 3 ≤ m) hv b)
    (shift_edge (by omega) hj₁) (shift_edge (by omega) hj₂) (by omega)
  omega

end ThreeEdges

private theorem agrees_of_zero {S : ℕ} {x y : ℕ → Bool} (h : errors S x y ≤ 0) :
    ∀ i < S, x i = y i := by
  have hz : errors S x y = 0 := Nat.eq_zero_of_le_zero h
  simpa [errors, Finset.card_filter_eq_zero_iff, Finset.mem_range] using hz

/-- The exact nominal duration at radius two with one hidden deletion and no
substitutions, for every cutoff at least six. -/
theorem clean_all_iff {K L : ℕ} (hk : 6 ≤ K) :
    Identifies K 0 L ↔ 3 * K - K / 3 - 1 ≤ L := by
  refine ⟨adjacent_necessary hk, fun hl ↦ ?_⟩
  by_cases hK : K ≤ 8
  · apply (clean_iff (by omega) hK).mpr
    simp only [clean, ite_eq_right (show ¬ K ≤ 5 by omega)]
    omega
  apply Identifies.mono (L := 3 * K - K / 3 - 1) _ hl
  refine ⟨by omega, ?_⟩
  intro n m u v a b d e hn hnm hm hu hv hd he z hx hy
  let S := 3 * K - K / 3 - 1 - 1
  have hxy : ∀ i < S, dropTick d (pulse n u a) i = dropTick e (pulse m v b) i :=
    agrees_of_zero (common_record_iff.mp ⟨z, hx, hy⟩)
  have hs : 22 ≤ S := by unfold S; omega
  have hS : 3 * n - n / 3 ≤ S := by unfold S; omega
  have hd' : d ≤ S := by unfold S; omega
  by_cases hm' : m ≤ 8
  · have h₀ : Identifies 8 0 (3 * K - K / 3 - 1) :=
      (clean_iff (K := 8) (by decide) (by decide)).mpr (by change 21 ≤ _; omega)
    exact h₀.2 hn hnm hm' hu hv hd he z hx hy
  by_cases hn' : n ≤ 5
  · exact ThreeEdges.small_order_ne hn hn' (by omega) hs hd' hu hv hxy
  rcases ThreeEdges.triple_or_two_runs (by omega) hu hS hd' with ht | ht
  · obtain ⟨c, i, j, k, hij, hjk, hk', hik, hi, hj, hf⟩ := ht
    exact ThreeEdges.no_triple (ThreeEdges.is_pulse (by omega : 3 ≤ m) hv b) hnm
      ⟨c, i, j, k, hij, hjk, hk', hik, (ThreeEdges.edge_congr hxy (by omega)).mp hi,
        (ThreeEdges.edge_congr hxy (by omega)).mp hj, (ThreeEdges.edge_congr hxy hk').mp hf⟩
  · obtain ⟨hw, hs', hp⟩ := ht
    have huv : u < v := by unfold S at hs'; unfold AdmissibleWidth at hv; omega
    exact ThreeEdges.two_runs_ne (by omega) hw huv hv hs'.ge
      (fun i hi ↦ (hp i hi).symm.trans (hxy i hi))

end TDCSG.Walls.DeletedPulse

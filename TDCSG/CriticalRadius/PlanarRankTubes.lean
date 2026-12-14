/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SwitchPrefix
public import TDCSG.CriticalRadius.LineDegree
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Varying transverse projections on finite switch paths

The projections may differ from one piece of the path to another and
from one prefix length to the next. A minimal number of pieces forces
bounded gaps for one label. Compactness then selects just one projection
for an entire infinite walk, allowing a finite set of offsets.
-/

@[expose] public section

open Set Complex Metric
open scoped Real

namespace TDCSG.CriticalRadius.PlanarRank

variable {α : Type*} {H : AddSubgroup ℂ} {d n M : ℕ} {r B : ℝ}
  {w : α → H →+ (Fin d → ℝ)}

/-- Each of at most `M` colors has projected diameter at most `B` in its
own projection. Only differences of points of the same color enter the test. -/
def Tubes (n m M : ℕ) (r B : ℝ) (w : α → H →+ (Fin d → ℝ)) : Prop :=
  ∃ (p : ℂ) (a c : ℕ → ℂ) (l : ℕ → ℕ) (u : ℕ → α),
    InjOn (fun i ↦ (a i, c i)) (Iic m) ∧
    (∀ i ≤ m, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
    (∀ i ≤ m, dist p (a i) ≤ r) ∧
    (∀ i < m, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
    (∀ i ≤ m, l i < M) ∧
    ∀ i ≤ m, ∀ j ≤ m, l i = l j → ∃ z : H, (z : ℂ) = a i - a j ∧ ‖w (u (l i)) z‖ ≤ B

private theorem finite_differences {x : ℕ → ℂ}
    (hf : (range fun i ↦ x (i + 1) - x i).Finite) (k : ℕ) :
    (range fun i ↦ x (i + k) - x i).Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (hf.image2 (· + ·) ih).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, mem_range_self (i + k), _, mem_range_self i, by
      simp only [sub_add_sub_cancel, Nat.add_succ]⟩

variable [TopologicalSpace α]

private def fits (w : α → H →+ (Fin d → ℝ)) (B : ℝ) (x : ℂ) : Set α :=
  {t | ∃ z : H, (z : ℂ) = x ∧ ‖w t z‖ ≤ B}

private theorem closed_fits (hw : ∀ z, Continuous fun t ↦ w t z) (x : ℂ) :
    IsClosed (fits w B x) := by
  by_cases hx : x ∈ H
  · have he : fits w B x = {t | ‖w t ⟨x, hx⟩‖ ≤ B} := by
      ext t
      constructor
      · rintro ⟨z, hz, hb⟩
        rwa [show (⟨x, hx⟩ : H) = z from Subtype.ext hz.symm]
      · exact fun ht ↦ ⟨_, rfl, ht⟩
    rw [he]
    exact isClosed_le (hw _).norm continuous_const
  · have he : fits w B x = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨z, rfl, -⟩
      exact hx z.2
    rw [he]
    exact isClosed_empty

variable [CompactSpace α]

private theorem single_projection (hw : ∀ z, Continuous fun t ↦ w t z)
    {x : ℕ → ℂ} {l : ℕ → Bool}
    (hf : (range fun i ↦ x (i + 1) - x i).Finite)
    (hgap : ∃ L : ℕ, ∀ i, ∃ k ≤ L, l (i + k) = true)
    (hall : ∀ m : ℕ, ∃ t, ∀ i ≤ m, l i = true → ∀ j ≤ m, l j = true →
      t ∈ fits w B (x i - x j)) :
    ∃ t, ∃ A : Finset ℂ, ∀ i, ∃ b ∈ A, ∃ z : H, x i = b + (z : ℂ) ∧ ‖w t z‖ ≤ B := by
  classical
  let S (m : ℕ) := ⋂ i ≤ m, ⋂ (_ : l i = true), ⋂ j ≤ m, ⋂ (_ : l j = true), fits w B (x i - x j)
  have hs (m) : IsClosed (S m) := isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ closed_fits hw _
  have hne (m) : (S m).Nonempty := by
    simpa only [S, Set.Nonempty, mem_iInter] using hall m
  have hsub (m) : S (m + 1) ⊆ S m := by
    simp only [S, subset_def, mem_iInter]
    exact fun _ ht i hi he j hj hf ↦ ht i (by omega) he j (by omega) hf
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hsub hne (hs 0).isCompact hs
  simp only [S, mem_iInter] at ht
  obtain ⟨L, hl⟩ := hgap
  obtain ⟨j, -, hj⟩ := hl 0
  rw [zero_add] at hj
  let T := ⋃ k ∈ Iic L, range fun i ↦ x (i + k) - x i
  have hT : T.Finite := (finite_Iic L).biUnion fun k _ ↦ finite_differences hf k
  refine ⟨t, hT.toFinset.image (fun u ↦ x j - u), fun i ↦ ?_⟩
  obtain ⟨k, hk, he⟩ := hl i
  obtain ⟨z, hz, hb⟩ := ht (max (i + k) j) (i + k) (le_max_left ..) he j (le_max_right ..) hj
  have hm : x (i + k) - x i ∈ T := mem_iUnion₂.mpr ⟨k, hk, mem_range_self i⟩
  exact ⟨_, Finset.mem_image_of_mem _ (hT.mem_toFinset.mpr hm), z, by rw [hz]; abel, hb⟩

/-- Finite paths at decreasing radii yield one infinite path at the limit,
with a single projection and finitely many exceptions to the choice of origin. -/
theorem limit_of_tubes (hn : n ≠ 0) (hw : ∀ z, Continuous fun t ↦ w t z)
    (h : ∀ m, Tubes n m M (r + 1 / ((m : ℝ) + 1)) B w) :
    ∃ t, ∃ (A : Finset ℂ) (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
      (∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w t z‖ ≤ B) ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i := by
  classical
  induction M with
  | zero =>
    obtain ⟨_, _, _, l, _, -, -, -, -, hl, -⟩ := h 0
    exact (Nat.not_lt_zero _ (hl 0 le_rfl)).elim
  | succ M ih =>
    by_cases hsmall : ∀ m, Tubes n m M (r + 1 / ((m : ℝ) + 1)) B w
    · exact ih hsmall
    push Not at hsmall
    obtain ⟨L, hL⟩ := hsmall
    unfold Tubes at h
    choose p a c l u hinj hc ha hs hl hu using h
    have hgap (m i : ℕ) (hi : i + L ≤ m) : ∃ k ≤ L, l m (i + k) = 0 := by
      by_contra! hmiss
      apply hL
      refine ⟨p m, fun j ↦ a m (i + j), fun j ↦ c m (i + j),
        fun j ↦ l m (i + j) - 1, fun j ↦ u m (j + 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj k hk he
        change j ≤ L at hj
        change k ≤ L at hk
        exact Nat.add_left_cancel (hinj m (show i + j ≤ m by omega) (show i + k ≤ m by omega) he)
      · exact fun j hj ↦ hc _ _ (by omega)
      · intro j hj
        refine (ha m (i + j) (by omega)).trans (add_le_add_right ?_ _)
        exact one_div_le_one_div_of_le (by positivity) (by gcongr; omega)
      · intro j hj
        simpa only [Nat.add_succ] using hs m (i + j) (by omega)
      · intro j hj
        dsimp only
        have := hl m (i + j) (by omega)
        have := hmiss j hj
        omega
      · intro j hj k hk he
        have := hmiss j hj
        have := hmiss k hk
        dsimp only at he ⊢
        rw [Nat.sub_add_cancel (show 1 ≤ l m (i + j) by omega)]
        exact hu m _ (by omega) _ (by omega) (by omega)
    let flag (m i : ℕ) := decide (l m i = 0)
    obtain ⟨q, x, y, f, hinf, hy, hq, hstep, hmatch⟩ :=
      exists_infinite_switch_walk_of_labeled_prefixes (l := flag) hn
        (fun _ ↦ le_rfl) hinj hc ha hs
    have hf : ∀ i, ∃ k ≤ L, f (i + k) = true := by
      intro i
      obtain ⟨m, hm, ht⟩ := hmatch (i + L)
      obtain ⟨k, hk, he⟩ := hgap m i hm
      exact ⟨k, hk, by rw [(ht _ (by omega : i + k ≤ i + L)).2.2]; simp [flag, he]⟩
    obtain ⟨t, A, ht⟩ := single_projection (B := B) hw
      (finite_range_switch_displacement hn hy hstep) ⟨L, hf⟩ (by
        intro k
        obtain ⟨m, hm, ht⟩ := hmatch k
        refine ⟨u m 0, fun i hi hei j hj hej ↦ ?_⟩
        have h₁ : l m i = 0 := of_decide_eq_true ((ht i hi).2.2.symm.trans hei)
        have h₂ : l m j = 0 := of_decide_eq_true ((ht j hj).2.2.symm.trans hej)
        rw [(ht i hi).1, (ht j hj).1, sub_sub_sub_cancel_right, ← h₁]
        exact hu m i (hi.trans hm) j (hj.trans hm) (h₁.trans h₂.symm))
    exact ⟨t, A, q, x, y, hinf, ht, hy, hq, hstep⟩

/-- A uniform number of varying bounded-width tubes at the first threshold
forces algebraicity, with rational degree at most twice the cyclotomic degree. -/
theorem degree_of_tubes (hn : 2 < n) (hw : ∀ z, Continuous fun t ↦ w t z)
    (hp : ∀ t, ∃ h : H →+ ℤ, ∀ (L : ℤ) (R : ℝ),
      {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w t z‖ ≤ R}.Finite)
    (h : ∀ m, Tubes n m M (criticalRadius n + 1 / ((m : ℝ) + 1)) B w) :
    IsAlgebraic ℚ (criticalRadius n) ∧
      (minpoly ℚ (criticalRadius n)).natDegree ≤ 2 * n.totient := by
  have hn' : n ≠ 0 := by omega
  obtain ⟨t, A, p, a, c, hinf, hcover, hc, ha, hs⟩ := limit_of_tubes hn' hw h
  obtain ⟨h', hp'⟩ := hp t
  rw [← finrank_cyclotomicField_of_ne_zero hn']
  exact ⟨isAlgebraic_criticalRadius_of_bounded_transverse_walk hn' A H h' _ B hp'
    hinf hcover hc ha hs,
    natDegree_minpoly_criticalRadius_le_two_mul_finrank_of_bounded_transverse_walk
      hn A H h' _ B hp' hinf hcover hc ha hs⟩

end TDCSG.CriticalRadius.PlanarRank

end

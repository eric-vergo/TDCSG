/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SwitchWalk
import TDCSG.ForMathlib.FiniteWord

/-!
# Compactness of labelled switch prefixes

Arbitrarily long injective switch prefixes with labels in a finite alphabet yield an
infinite switch walk at the limiting radius. Each finite segment from the start of
the limit is matched exactly by a translate of an input prefix.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

private theorem antitone_enlarged_radius (r : ℝ) :
    Antitone (fun m : ℕ ↦ r + 1 / ((m : ℝ) + 1)) := by
  intro m k hmk
  have hcast : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  exact add_le_add_right (one_div_le_one_div_of_le hpos (add_le_add_left hcast 1)) r

private theorem exists_phase_of_prefix_bounds {a : ℕ → ℂ} {r : ℝ}
    (hprefix : ∀ m, ∃ p : ℂ, ∀ j ≤ m, dist p (a j) ≤ r + 1 / ((m : ℝ) + 1)) :
    ∃ p : ℂ, ∀ j, dist p (a j) ≤ r := by
  let R (m : ℕ) := r + 1 / ((m : ℝ) + 1)
  let S (m : ℕ) : Set ℂ := ⋂ j ≤ m, closedBall (a j) (R m)
  have hclosed (m : ℕ) : IsClosed (S m) := isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_closedBall
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun m _ h ↦ mem_iInter₂.2 fun j hj ↦ closedBall_subset_closedBall
      (antitone_enlarged_radius r (Nat.le_succ m)) (mem_iInter₂.1 h j (hj.trans (Nat.le_succ m))))
    (fun m ↦ (hprefix m).imp fun _ hp ↦ mem_iInter₂.2 fun j hj ↦ mem_closedBall.2 (hp j hj))
    ((isCompact_closedBall (a 0) (R 0)).of_isClosed_subset (hclosed 0) fun _ h ↦
      mem_iInter₂.1 h 0 le_rfl) hclosed
  have hlim : Filter.Tendsto R Filter.atTop (nhds r) := by
    simpa only [R, add_zero] using
      (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨p, fun j ↦ ge_of_tendsto hlim ?_⟩
  filter_upwards [Filter.eventually_ge_atTop j] with m hj
  exact mem_closedBall.1 (mem_iInter₂.1 (mem_iInter.1 hp m) j hj)

/-- Injective switch prefixes of lengths at least `m` at radii `r + 1 / (m + 1)`
have an infinite-range limit at radius `r`. Each prefix of the limit agrees with a
translated input walk through that length, including the disk centres and labels.
Taking a longer prefix allows the input index to be arbitrarily large. -/
theorem exists_infinite_switch_walk_of_labeled_prefixes {n : ℕ} (hn : n ≠ 0)
    {α : Type*} [Finite α] {r : ℝ} {k : ℕ → ℕ}
    {p : ℕ → ℂ} {a c : ℕ → ℕ → ℂ} {l : ℕ → ℕ → α}
    (hlength : ∀ m, m ≤ k m) (hinj : ∀ m, InjOn (fun i ↦ (a m i, c m i)) (Iic (k m)))
    (hcenter : ∀ m i, i ≤ k m → c m i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ m i, i ≤ k m → dist (p m) (a m i) ≤ r + 1 / ((m : ℝ) + 1))
    (hstep : ∀ m i, i < k m →
      ∃ j : ℕ, exp (-(2 * π * I / n)) ^ j * (a m (i + 1) - a m i) = c m (i + 1) - c m i) :
    ∃ (q : ℂ) (x y : ℕ → ℂ) (f : ℕ → α),
      (range x).Infinite ∧
      (∀ i, y i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist q (x i) ≤ r) ∧
      (∀ i, ∃ j : ℕ, exp (-(2 * π * I / n)) ^ j * (x (i + 1) - x i) = y (i + 1) - y i) ∧
      ∀ m, ∃ j ≥ m, ∀ i ≤ m, x i = a j i - a j 0 ∧ y i = c j i ∧ f i = l j i := by
  classical
  let q := exp (-(2 * π * I / n))
  have hq : q ^ n = 1 := exp_rotationAngle_pow_self hn
  have hqne : q ≠ 0 := exp_ne_zero _
  have hexp (m i : ℕ) : ∃ t : ℕ, i < k m →
      q ^ t * (a m (i + 1) - a m i) = c m (i + 1) - c m i := by
    by_cases hi : i < k m
    · obtain ⟨k, hk⟩ := hstep m i hi
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun hj ↦ (hi hj).elim⟩
  choose t ht using hexp
  let Symbol := Fin n × CosetWalk.DiskCenter × α
  let w (m i : ℕ) : Symbol :=
    (⟨t m i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩,
      if hi : i ≤ k m then ⟨c m i, hcenter m i hi⟩ else ⟨leftCenter, by simp⟩, l m i)
  have hwcenter {m i : ℕ} (hi : i ≤ k m) : ((w m i).2.1 : ℂ) = c m i := by
    simp only [w, dite_eq_left hi]
  let W (m : ℕ) : Set (ℕ → Symbol) := {v | ∃ j ≥ m, v = w j}
  obtain ⟨f, hf⟩ := exists_word_with_prefixes W
    (fun _ _ hmn _ ⟨j, hj, he⟩ ↦ ⟨j, hmn.trans hj, he⟩)
    (fun m ↦ ⟨w m, m, le_rfl, rfl⟩)
  have hprefix (m : ℕ) : ∃ j ≥ m, ∀ i ≤ m, f i = w j i := by
    obtain ⟨_, ⟨j, hj, rfl⟩, he⟩ := hf m
    exact ⟨j, hj, he⟩
  let d (e : Symbol × Symbol) : ℂ := ((e.2.2.1 : ℂ) - (e.1.2.1 : ℂ)) / q ^ (e.1.1 : ℕ)
  let e (i : ℕ) : Symbol × Symbol := (f i, f (i + 1))
  let a' : ℕ → ℂ := Nat.rec 0 (fun i z ↦ z + d (e i))
  let c' (i : ℕ) : ℂ := (f i).2.1
  let l' (i : ℕ) : α := (f i).2.2
  have hwstep {m i : ℕ} (hi : i < k m) :
      d (w m i, w m (i + 1)) = a m (i + 1) - a m i := by
    change (((w m (i + 1)).2.1 : ℂ) - (w m i).2.1) / q ^ (t m i % n) = _
    rw [hwcenter hi, hwcenter hi.le, ← pow_eq_pow_mod (t m i) hq, ← ht m i hi,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hqne)]
  have htranslate {m j i : ℕ} (hjm : m ≤ j) (he : ∀ t ≤ m, f t = w j t) (hi : i ≤ m) :
      a' i = a j i - a j 0 := by
    induction i with
    | zero => simp [a']
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      change a' i + d (f i, f (i + 1)) = _
      rw [ih hi', he i hi', he (i + 1) hi,
        hwstep (Nat.lt_of_succ_le ((hi.trans hjm).trans (hlength j)))]
      abel
  have hcenter' (i : ℕ) : c' i ∈ ({leftCenter, rightCenter} : Set ℂ) := (f i).2.1.2
  have hinj' : Function.Injective (fun i ↦ (a' i, c' i)) := by
    intro i t he
    obtain ⟨j, hj, hf⟩ := hprefix (max i t)
    have hi := le_max_left i t
    have ht := le_max_right i t
    obtain ⟨ha, hc⟩ := Prod.mk.inj he
    rw [htranslate hj hf hi, htranslate hj hf ht, sub_left_inj] at ha
    change ((f i).2.1 : ℂ) = (f t).2.1 at hc
    rw [hf i hi, hf t ht, hwcenter ((hi.trans hj).trans (hlength j)),
      hwcenter ((ht.trans hj).trans (hlength j))] at hc
    exact hinj j ((hi.trans hj).trans (hlength j)) ((ht.trans hj).trans (hlength j))
      (Prod.ext ha hc)
  have hinf' : (range a').Infinite := by
    intro hfin
    apply infinite_range_of_injective hinj'
    refine (hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, hcenter' i⟩
  have hstep' (i : ℕ) : ∃ k : ℕ,
      q ^ k * (a' (i + 1) - a' i) = c' (i + 1) - c' i := by
    refine ⟨(f i).1, ?_⟩
    change q ^ ((f i).1 : ℕ) *
      (a' i + (c' (i + 1) - c' i) / q ^ ((f i).1 : ℕ) - a' i) = _
    rw [add_sub_cancel_left, mul_div_cancel₀ _ (pow_ne_zero _ hqne)]
  obtain ⟨p', hp'⟩ := exists_phase_of_prefix_bounds (a := a') (r := r) (fun m ↦ by
    obtain ⟨j, hj, hf⟩ := hprefix m
    refine ⟨p j - a j 0, fun i hi ↦ ?_⟩
    rw [htranslate hj hf hi, dist_sub_right]
    exact (hactive j i ((hi.trans hj).trans (hlength j))).trans
      (antitone_enlarged_radius r hj))
  refine ⟨p', a', c', l', hinf', hcenter', hp', hstep', fun m ↦ ?_⟩
  obtain ⟨j, hj, hf⟩ := hprefix m
  refine ⟨j, hj, fun i hi ↦ ⟨htranslate hj hf hi, ?_, ?_⟩⟩
  · exact (congrArg (fun t : Symbol ↦ (t.2.1 : ℂ)) (hf i hi)).trans
      (hwcenter ((hi.trans hj).trans (hlength j)))
  · exact congrArg (fun t : Symbol ↦ t.2.2) (hf i hi)

end TDCSG.CriticalRadius

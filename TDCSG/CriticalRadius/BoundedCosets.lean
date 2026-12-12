/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FamilyCosetCover
public import TDCSG.CriticalRadius.SplitExamples
import TDCSG.CriticalRadius.SevenContacts
import TDCSG.ForMathlib.FiniteWord

/-!
# Bounded coset covers of finite switch walks

Arbitrarily long injective switch prefixes at radii decreasing to `r` yield an infinite
switch walk at `r`. A uniform bound on the number of covering cosets passes to the infinite
walk even if the subgroup and the coset representatives vary with the prefix.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- An injective switch prefix through vertex `m` at radius `r` whose pulled-back centres
are covered by at most `M` cosets of a subgroup with a proper integer height. -/
def HasBoundedCosetSwitchPrefix (n M m : ℕ) (r : ℝ) : Prop :=
  ∃ (p : ℂ) (a c : ℕ → ℂ) (l : ℕ → Fin M) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (b : Fin M → ℂ),
    (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
    InjOn (fun i ↦ (a i, c i)) (Iic m) ∧
    (∀ i ≤ m, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
    (∀ i ≤ m, dist p (a i) ≤ r) ∧
    (∀ i < m, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
    ∀ i ≤ m, a i - b (l i) ∈ H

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

/-- If every length admits an injective switch prefix with a uniformly bounded number of
covering cosets at the slightly enlarged radius, there is an infinite-range switch walk
with the same coset bound at the limiting radius. -/
theorem exists_infinite_switch_walk_of_bounded_coset_prefixes {n M : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hprefix : ∀ m, HasBoundedCosetSwitchPrefix n M m (r + 1 / ((m : ℝ) + 1))) :
    ∃ (p : ℂ) (a c : ℕ → ℂ) (l : ℕ → Fin M) (H : AddSubgroup ℂ) (h : H →+ ℤ)
      (b : Fin M → ℂ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ i, a i - b (l i) ∈ H := by
  classical
  unfold HasBoundedCosetSwitchPrefix at hprefix
  choose p a c l H h b hproper hinj hcenter hactive hswitch hcover using hprefix
  let q := exp (-(2 * π * I / n))
  have hq : q ^ n = 1 := exp_rotationAngle_pow_self hn
  have hqne : q ≠ 0 := exp_ne_zero _
  have hexp (m i : ℕ) : ∃ k : ℕ, i < m →
      q ^ k * (a m (i + 1) - a m i) = c m (i + 1) - c m i := by
    by_cases hi : i < m
    · obtain ⟨k, hk⟩ := hswitch m i hi
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun hj ↦ (hi hj).elim⟩
  choose k hk using hexp
  let Symbol := Fin n × CosetWalk.DiskCenter × Fin M
  let w (m i : ℕ) : Symbol :=
    (⟨k m i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩,
      if hi : i ≤ m then ⟨c m i, hcenter m i hi⟩ else ⟨leftCenter, by simp⟩, l m i)
  have hwcenter {m i : ℕ} (hi : i ≤ m) : ((w m i).2.1 : ℂ) = c m i := by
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
  let l' (i : ℕ) : Fin M := (f i).2.2
  have hwstep {m i : ℕ} (hi : i < m) :
      d (w m i, w m (i + 1)) = a m (i + 1) - a m i := by
    change (((w m (i + 1)).2.1 : ℂ) - (w m i).2.1) / q ^ (k m i % n) = _
    rw [hwcenter hi, hwcenter hi.le, ← pow_eq_pow_mod (k m i) hq, ← hk m i hi,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hqne)]
  have htranslate {m j i : ℕ} (hjm : m ≤ j) (he : ∀ t ≤ m, f t = w j t) (hi : i ≤ m) :
      a' i = a j i - a j 0 := by
    induction i with
    | zero => simp [a']
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      change a' i + d (f i, f (i + 1)) = _
      rw [ih hi', he i hi', he (i + 1) hi, hwstep (Nat.lt_of_succ_le (hi.trans hjm))]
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
    rw [hf i hi, hf t ht, hwcenter (hi.trans hj), hwcenter (ht.trans hj)] at hc
    exact hinj j (hi.trans hj) (ht.trans hj) (Prod.ext ha hc)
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
    exact (hactive j i (hi.trans hj)).trans (antitone_enlarged_radius r hj))
  -- One witness prefix contains an occurrence of every pair of consecutive letters.
  choose first hfirst using fun t : range e ↦ t.2
  let : Finite (range e) := (Set.toFinite (range e)).to_subtype
  obtain ⟨N, hN⟩ := (finite_range first).bddAbove
  obtain ⟨m, hm, hmatch⟩ := hprefix (N + 1)
  let b' (u : Fin M) : ℂ := b m u - a m 0
  have htransition (i : ℕ) : d (e i) - (b m (l' (i + 1)) - b m (l' i)) ∈ H m := by
    obtain ⟨j, hj, he⟩ : ∃ j ≤ N, e j = e i :=
      ⟨first ⟨e i, mem_range_self i⟩, hN (mem_range_self _), hfirst _⟩
    have he' : (w m j, w m (j + 1)) = e i :=
      (Prod.ext (hmatch j (hj.trans (Nat.le_succ N)))
        (hmatch (j + 1) (Nat.succ_le_succ hj))).symm.trans he
    change d (e i) - (b m (e i).2.2.2 - b m (e i).1.2.2) ∈ H m
    rw [← he', hwstep (Nat.lt_of_succ_le ((Nat.succ_le_succ hj).trans hm))]
    change a m (j + 1) - a m j - (b m (l m (j + 1)) - b m (l m j)) ∈ H m
    rw [show a m (j + 1) - a m j - (b m (l m (j + 1)) - b m (l m j)) =
      (a m (j + 1) - b m (l m (j + 1))) - (a m j - b m (l m j)) by abel]
    exact (H m).sub_mem (hcover m (j + 1) ((Nat.succ_le_succ hj).trans hm))
      (hcover m j ((hj.trans (Nat.le_succ N)).trans hm))
  refine ⟨p', a', c', l', H m, h m, b', hproper m, hinf', hcenter', hp', hstep', fun i ↦ ?_⟩
  induction i with
  | zero =>
    have hl : l' 0 = l m 0 := congrArg (fun t : Symbol ↦ t.2.2) (hmatch 0 (Nat.zero_le _))
    change 0 - (b m (l' 0) - a m 0) ∈ H m
    rw [hl, zero_sub, neg_sub]
    exact hcover m 0 (Nat.zero_le _)
  | succ i ih =>
    change a' i + d (e i) - b' (l' (i + 1)) ∈ H m
    rw [show a' i + d (e i) - b' (l' (i + 1)) =
      (a' i - b' (l' i)) + (d (e i) - (b m (l' (i + 1)) - b m (l' i))) by dsimp [b']; abel]
    exact (H m).add_mem ih (htransition i)

/-- Arbitrarily long injective switch prefixes with a fixed coset bound near the
critical radius force that radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_bounded_coset_prefixes {n M : ℕ} (hn : n ≠ 0)
    (hprefix : ∀ m, HasBoundedCosetSwitchPrefix n M m (criticalRadius n + 1 / ((m : ℝ) + 1))) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨p, a, c, l, H, h, b, hproper, hinf, hcenter, hactive, hstep, hcover⟩ :=
    exists_infinite_switch_walk_of_bounded_coset_prefixes hn hprefix
  exact isAlgebraic_criticalRadius_of_finite_family_coset_cover hn (fun _ ↦ H) b (fun _ ↦ h)
    (fun _ ↦ hproper) hinf (fun i ↦ ⟨l i, hcover i⟩) hcenter hactive hstep

end TDCSG.CriticalRadius

namespace TDCSG.Seven

open CriticalRadius

/-- If the candidate is the order-seven critical radius, each coset bound is ruled out
already at some finite switch prefix length, even at the corresponding enlarged radius. -/
theorem exists_not_bounded_coset_switch_prefix_of_criticalRadius_eq_candidate
    (hr : criticalRadius 7 = candidate) (M : ℕ) :
    ∃ m, ¬ HasBoundedCosetSwitchPrefix 7 M m (candidate + 1 / ((m : ℝ) + 1)) := by
  by_contra! hprefix
  rw [← hr] at hprefix
  obtain ⟨p, a, c, l, H, h, b, hproper, hinf, hcenter, hactive, hstep, hcover⟩ :=
    exists_infinite_switch_walk_of_bounded_coset_prefixes (by decide) hprefix
  exact not_finite_family_coset_cover_of_criticalRadius_eq_candidate hr
    (fun _ ↦ H) b (fun _ ↦ h) (fun _ ↦ hproper) hinf hcenter hactive hstep
    (fun i ↦ ⟨l i, hcover i⟩)

end TDCSG.Seven

end

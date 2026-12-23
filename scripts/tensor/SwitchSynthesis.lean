/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tensor.SwitchSynthesis

open Metric Set TDCSG TDCSG.Five TDCSG.Supercritical
open TDCSG.Walls.StarModel (sample)
open TDCSG.Walls.AdaptiveRow TDCSG.Walls.SwitchTable
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.Laminar.CrossingExample (reading)

namespace SwitchSynthesisChecks

variable {m : ℕ} {r : ℝ} {E : Set ℂ} {T : Fin (2 * m) → Word m}

open scoped Classical in
/-- Decode one packet at the fixed sites, undoing the supplied column mask. -/
noncomputable def observed (r : ℝ) (u : Fin m → ℂ) (v : Word m) (x : ℂ) : Word m :=
  fun j ↦ v j ^^ decide (u j ∈ sample x 0 r)

theorem observed_eq {u : Fin m → ℂ} {v : Word m} (hu : Installed r E u v T)
    {x : Fin (2 * m) → ℂ} (hx : ∀ i, x i ∈ closedBall (seed i) (width r (2 * m)))
    (i : Fin (2 * m)) : observed r u v (x i) = T i := by
  funext j
  simp only [observed, hu.2 i _ (hx i) j]
  cases v j <;> cases T i j <;> decide

/-- Any choice of one sample in each packet suffices to test one term against
all admissible lines, including a walk that revisits rows. -/
theorem rank_test {z : Fin m × Site → ℂ} (ht : StableTable z T)
    {u : Fin m → ℂ} {v : Word m} (hu : Installed r E u v T)
    {x : Fin (2 * m) → ℂ} (hx : ∀ i, x i ∈ closedBall (seed i) (width r (2 * m)))
    (w : Word m) (P : ℕ → Prop) :
    (∀ p : Admissible z, P (reading (term w) (physical z p))) ↔
    ∀ i, P (4 ^ mismatches w (observed r u v (x i))) := by
  simp_rw [observed_eq hu hx]
  constructor
  · intro hp i
    obtain ⟨θ, t, b, hb⟩ := (ht.at_center.2 _).mpr ⟨i, rfl⟩
    have he := hp ⟨(θ, t), T i, b, hb⟩
    simpa only [physical, hb, (ranks _ _).2] using he
  · intro hp p
    obtain ⟨a, b, hb⟩ := p.property
    obtain ⟨i, rfl⟩ := (ht.at_center.2 a).mp ⟨_, _, _, hb⟩
    rw [physical, hb, (ranks _ _).2]
    exact hp i

def repeatRow (i : Fin (2 * 2)) := walk (consecutive 2) (fun _ ↦ true) i.val

/-- The sequence 11, 01, 11, 10 has only three partition words. -/
theorem repeats (s : ℂ) (hs : s ∈ closedUnion (necklaceRadius 5))
    (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E) :
    ∃ (z : Fin 2 × Site → ℂ) (u : Fin 2 → ℂ), Function.Injective z ∧
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) s) ∧
      StableTable z repeatRow ∧ Function.Injective u ∧
      Installed r E u (fun _ ↦ true) repeatRow ∧
      repeatRow 0 = repeatRow 2 ∧ ¬ Realizable z (fun _ ↦ false) := by
  obtain ⟨z, a, ho, ht, -, hi, hu⟩ := common_walk hr (by decide) hE s hs
    (consecutive 2) (fun _ ↦ true)
  refine ⟨z, _, ht.at_center.1, ho, ht, hi, hu, by decide, fun h ↦ ?_⟩
  exact (show ¬ ∃ i, (fun _ ↦ false) = repeatRow i by decide) ((ht.at_center.2 _).mp h)

def order : Fin 2 × Bool ≃ Fin (2 * 2) := (consecutive 2).trans (Equiv.swap 1 2)

def scrambled : Fin (2 * 2) → Word 2 :=
  (fun i ↦ walk order (fun _ ↦ false) i.val) ∘ Equiv.swap 1 2

/-- The same stable menu enumerated as 00, 11, 10, 01 fails in this order.
A choice of permutation on the sensor side restores the equivalence. -/
theorem order_matters (s : ℂ) (hs : s ∈ closedUnion (necklaceRadius 5))
    (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E) :
    (∃ z, StableTable z scrambled) ∧
    (∃ σ : Equiv.Perm (Fin (2 * 2)), ∃ u v, Installed r E u v (scrambled ∘ σ)) ∧
    ¬ ∃ u v, Installed r E u v scrambled := by
  have hi : Function.Injective scrambled := by
    change ∀ i j, scrambled i = scrambled j → i = j
    decide
  obtain ⟨z, ho, ht⟩ := exists_orbit_walk (by decide) s hs order (fun _ ↦ false)
  have hz : StableTable z scrambled := ht.perm (Equiv.swap 1 2)
  refine ⟨⟨z, hz⟩, (installed_perm_iff hr (by decide) hE hi s hs).mpr ⟨z, ho, hz⟩, ?_⟩
  rintro ⟨u, v, hu⟩
  obtain ⟨e, he, -⟩ := center_switches hr u v
    (fun i ↦ hu.2 i _ (mem_closedBall_self (width_pos hr _).le)) hi
  obtain ⟨j, -, hj⟩ := he.unique_change 0
  exact (show (0 : Fin 2) ≠ 1 by decide) ((hj 0 (by decide)).trans (hj 1 (by decide)).symm)

private theorem step {a b : Word m} (w : Word m) (j : Fin m)
    (ht : a j ≠ b j) (hs : ∀ k, k ≠ j → a k = b k) :
    mismatches w a ≠ mismatches w b := by
  have h {s t : Word m} (hj : w j = s j) (hne : s j ≠ t j)
      (he : ∀ k, k ≠ j → s k = t k) : mismatches w s < mismatches w t := by
    apply Finset.card_lt_card
    refine ⟨?_, fun hh ↦ ?_⟩
    · intro k hk
      by_cases hk' : k = j
      · simp [hk', hj] at hk
      · simpa [he _ hk'] using hk
    · have : j ∈ Finset.univ.filter (fun i ↦ w i ≠ s i) := hh (by simp [hj, hne])
      simp [hj] at this
  by_cases hj : w j = a j
  · exact (h hj ht hs).ne
  · have hw : w j = b j :=
      (show ∀ x y z : Bool, x ≠ y → y ≠ z → x = z by decide) _ _ _ hj ht
    exact (h hw ht.symm fun k hk ↦ (hs k hk).symm).ne'

/-- The term is known but the packet is hidden. Recovering its rank from the
surviving columns for every possible packet requires all sensors. -/
theorem decode_rank_iff {u : Fin m → ℂ} {v : Word m}
    {e : Fin m × Bool ≃ Fin (2 * m)} (h : Installed r E u v (fun i ↦ walk e v i.val))
    {x : Fin (2 * m) → ℂ} (hx : ∀ i, x i ∈ closedBall (seed i) (width r (2 * m)))
    (S : Set (Fin m)) (w : Word m) :
    (∃ f : (S → Bool) → ℕ, ∀ i,
      f (fun j ↦ observed r u v (x i) j) = 4 ^ mismatches w (walk e v i.val)) ↔
      S = Set.univ := by
  simp_rw [observed_eq h hx]
  constructor
  · rintro ⟨f, hf⟩
    refine Set.eq_univ_iff_forall.mpr fun j ↦ ?_
    by_contra hj
    let i := e (j, false)
    let k := Walls.SwitchTable.next i
    have ht : walk e v i.val j ≠ walk e v k.val j :=
      (walk_change_iff e v i j).mpr ⟨false, rfl⟩
    have hs (l) (hl : l ≠ j) : walk e v i.val l = walk e v k.val l := by
      by_contra hn
      obtain ⟨b, hb⟩ := (walk_change_iff e v i l).mp hn
      exact hl (congrArg Prod.fst (e.injective hb))
    have he : (fun l : S ↦ walk e v i.val l) = (fun l : S ↦ walk e v k.val l) :=
      funext fun l ↦ hs l (fun hlj ↦ hj (hlj ▸ l.property))
    apply step w j ht hs
    apply pow_right_injective₀ (by decide : 0 < (4 : ℕ)) (by decide)
    exact (hf i).symm.trans ((congrArg f he).trans (hf k))
  · rintro rfl
    exact ⟨fun a ↦ 4 ^ mismatches w (fun j ↦ a ⟨j, Set.mem_univ _⟩), fun _ ↦ rfl⟩

/-- Choose one line per packet before the term and the loss set. Even the rank
on these particular admissible lines requires every column. -/
theorem physical_rank {u : Fin m → ℂ} {v : Word m}
    {e : Fin m × Bool ≃ Fin (2 * m)} (h : Installed r E u v (fun i ↦ walk e v i.val))
    {z : Fin m × Site → ℂ} (ht : StableTable z (fun i ↦ walk e v i.val)) :
    ∃ p : Fin (2 * m) → Admissible z,
      (∀ i, ∃ b, physical z (p i) = oriented (walk e v i.val) b) ∧
      ∀ x : Fin (2 * m) → ℂ, (∀ i, x i ∈ closedBall (seed i) (width r (2 * m))) →
      ∀ (S : Set (Fin m)) (w : Word m),
        (∃ f : (S → Bool) → ℕ, ∀ i, f (fun j ↦ observed r u v (x i) j) =
          reading (term w) (physical z (p i))) ↔ S = Set.univ := by
  obtain ⟨U, -, hz, -, hs⟩ := ht
  choose θ b hb using hs
  let p (i) : Admissible z := ⟨(θ i, 0), _, _, (hb i z hz).above_eq⟩
  have hp (i) : physical z (p i) = oriented (walk e v i.val) (b i) :=
    (hb i z hz).above_eq
  refine ⟨p, fun i ↦ ⟨_, hp i⟩, fun x hx S w ↦ ?_⟩
  simp_rw [hp, (ranks _ _).2]
  exact decode_rank_iff h hx S w

end SwitchSynthesisChecks

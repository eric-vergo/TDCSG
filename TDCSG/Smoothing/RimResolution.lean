/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimResolutionGeometry

/-!
# Exact observation counts on the two-sided logistic rim
-/

@[expose] public section

open Set Dynamics

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h ε d : ℝ} {n m : ℕ} {z w : ℤ → ℂ} {p q : Itinerary}

/-- Separation at some observed word iterate in the Euclidean metric. -/
def WordSeparated (h ε : ℝ) (n m : ℕ) (A : Finset ℂ) : Prop :=
  ↑A ⊆ layer h ∧ (A : Set ℂ).Pairwise fun x y ↦
    ∃ i < m, ε < dist ((word 1 n h)^[i] x) ((word 1 n h)^[i] y)

/-- The maximum separated count, maximum disjoint-ball count and minimum
open-ball covering count at this scale are all equal to `c`. -/
def Resolution (h ε : ℝ) (n m c : ℕ) : Prop :=
  IsGreatest {k | ∃ A : Finset ℂ, A.card = k ∧ WordSeparated h ε n m A} c ∧
  netMaxcard (word 1 n h) (layer h) {p | dist p.1 p.2 < ε} m = c ∧
  coverMincard (word 1 n h) (layer h) {p | dist p.1 p.2 < ε} m = c

private theorem resolution_of_code {B : Type} [Fintype B]
    (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) (hε : 0 < ε)
    (u : Itinerary → B) (hsur : Function.Surjective u)
    (small : ∀ {p q : Itinerary} {z w : ℤ → ℂ}, Orbit h z → Orbit h w →
      Reads h p z → Reads h q w → u p = u q →
      ∀ i < m, dist (z ↑(2 * i)) (w ↑(2 * i)) < ε)
    (decode : ∀ {p q : Itinerary} {z w : ℤ → ℂ}, Orbit h z → Orbit h w →
      Reads h p z → Reads h q w →
      (∀ i < m, dist (z ↑(2 * i)) (w ↑(2 * i)) < 2 * ε) → u p = u q) :
    Resolution h ε n m (Fintype.card B) := by
  classical
  obtain ⟨e, he⟩ := conjugacy hh hs
  choose z hz hr hez using fun p ↦ (he p).1
  let D (p q : Itinerary) (i : ℕ) := dist ((word 1 n h)^[i] (e p)) ((word 1 n h)^[i] (e q))
  have hD (p q : Itinerary) (i : ℕ) : D p q i = dist (z p ↑(2 * i)) (z q ↑(2 * i)) := by
    unfold D
    rw [word_eq_cycle hn, cycle_iterate, ← hez, ← hez, (hz p).iterate, (hz q).iterate]
  have hsm (p q : Itinerary) (hu : u p = u q) (i : ℕ) (hi : i < m) : D p q i < ε := by
    rw [hD]
    exact small (hz p) (hz q) (hr p) (hr q) hu i hi
  have hde (p q : Itinerary) (hd : ∀ i < m, D p q i < 2 * ε) : u p = u q :=
    decode (hz p) (hz q) (hr p) (hr q) (by simpa only [hD] using hd)
  choose r hrit using hsur
  let f (b : B) := (e (r b)).val
  let A := Finset.univ.image f
  have hcard : A.card = Fintype.card B := by
    have hinj : Function.Injective f := fun a b hab ↦ by
      have heq : r a = r b := e.injective (Subtype.ext hab)
      rw [← hrit a, ← hrit b, heq]
    simp [A, Finset.card_image_of_injective _ hinj]
  have hsub : ↑A ⊆ layer h := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e (r a)).property
  have hfar (a b : B) (hne : f a ≠ f b) : ∃ i < m, 2 * ε ≤ D (r a) (r b) i := by
    by_contra! hd
    have heq := hde _ _ hd
    rw [hrit, hrit] at heq
    exact hne (congrArg f heq)
  have hnet : IsDynNetIn (word 1 n h) (layer h) {p | dist p.1 p.2 < ε} m A := by
    refine ⟨hsub, ?_⟩
    intro x hx y hy hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hi, hd⟩ := hfar a b hne
    apply disjoint_left.mpr
    intro t ht ht'
    rw [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage] at ht ht'
    have h₁ : dist ((word 1 n h)^[i] (f a)) ((word 1 n h)^[i] t) < ε := ht i hi
    have h₂ : dist ((word 1 n h)^[i] (f b)) ((word 1 n h)^[i] t) < ε := ht' i hi
    exact hd.not_gt ((dist_triangle_right _ _ _).trans_lt (by linarith))
  have hcov : IsDynCoverOf (word 1 n h) (layer h) {p | dist p.1 p.2 < ε} m A := by
    intro x hx
    obtain ⟨p, hp⟩ := e.surjective ⟨x, hx⟩
    refine ⟨f (u p), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [mem_dynEntourage]
    have heq : x = (e p).val := (congrArg Subtype.val hp).symm
    rw [heq]
    exact hsm _ _ (hrit _).symm
  have hl := hnet.card_le_netMaxcard
  have hu := hcov.coverMincard_le_card
  rw [hcard] at hl hu
  have hmid := netMaxcard_le_coverMincard (U := {p | dist p.1 p.2 < ε})
    (word 1 n h) (layer h) m
  refine ⟨⟨⟨A, hcard, hsub, ?_⟩, ?_⟩, le_antisymm (hmid.trans hu) hl,
    le_antisymm hu (hl.trans hmid)⟩
  · intro x hx y hy hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hi, hd⟩ := hfar a b hne
    exact ⟨i, hi, lt_of_lt_of_le (by linarith : ε < 2 * ε) hd⟩
  · rintro _ ⟨S, rfl, hS, hsep⟩
    let g (x : S) := e.symm ⟨x.val, hS x.property⟩
    have hg (x : S) : (e (g x)).val = x.val := by simp [g]
    have hinj : Function.Injective (u ∘ g) := by
      intro x y hxy
      by_contra hne
      obtain ⟨i, hi, hd⟩ := hsep x.property y.property (fun h ↦ hne (Subtype.ext h))
      have hlt := hsm (g x) (g y) hxy i hi
      unfold D at hlt
      rw [hg, hg] at hlt
      exact hd.not_ge hlt.le
    simpa using Fintype.card_le_of_injective _ hinj

/-- Coarse observations retain precisely one independent side per word. -/
theorem resolution_coarse (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0)
    (hl : 24 * h < ε) (hu : ε ≤ 7 / 10) (m : ℕ) :
    Resolution h ε n m (2 ^ m) := by
  let u (p : Itinerary) (i : Fin m) := upper p ↑(2 * i.val)
  rw [show 2 ^ m = Fintype.card (Fin m → Bool) by simp]
  apply resolution_of_code hh hs hn (by linarith) u
  · intro c
    let s (j : ℤ) := if hj : j.toNat / 2 < m then c ⟨_, hj⟩ else false
    let p : Path := fun j ↦ (if s j then 1 else -1, 1)
    have hp : Legal p := by
      intro j
      cases e : s j <;> cases f : s (j + 1) <;> norm_num [p, Edge, e, f]
    refine ⟨⟨p, hp⟩, ?_⟩
    funext i
    have he : s ↑(2 * i.val) = c i := by
      unfold s
      rw [show (↑(2 * i.val) : ℤ).toNat / 2 = i.val by omega, dite_eq_left i.isLt]
    simp only [u, upper, p, he]
    cases c i <;> norm_num
  · intro p q z w hz hw hr ht he i hi
    exact (dist_same_side hh hs hz hw hr ht _ (congrFun he ⟨i, hi⟩)).trans_lt hl
  · intro p q z w hz hw hr ht hd
    funext i
    exact upper_of_dist_lt hh hs hz hw hr ht _ ((hd i i.isLt).trans_le (by linarith))

/-- The first side and the consecutive marks from half step `-1` through `2m-2`. -/
def fineCode (m : ℕ) (p : Itinerary) : Bool × Block (2 * m) :=
  (upper p 0, block p (-1) (2 * m))

theorem fineCode_surjective (m : ℕ) : Function.Surjective (fineCode m) := by
  rintro ⟨b, w⟩
  let c (j : ℤ) : Option Bool := if hj : (j + 1).toNat < 2 * m then w ⟨_, hj⟩ else none
  obtain ⟨p, hp, hc⟩ := exists_mark
    (s := if b then 1 else -1) (by cases b <;> norm_num) c
  refine ⟨p, Prod.ext ?_ ?_⟩
  · change upper p 0 = b
    cases b <;> norm_num [upper, hp]
  · funext i
    change mark p (-1 + i.val) = w i
    rw [hc]
    unfold c
    rw [show (-1 + (i.val : ℤ) + 1).toNat = i.val by omega, dite_eq_left i.isLt]

theorem fineCode_eq_iff (hm : 0 < m) (p q : Itinerary) :
    fineCode m p = fineCode m q ↔ ∀ i < m, upper p ↑(2 * i) = upper q ↑(2 * i) ∧
      mark p (↑(2 * i) - 1) = mark q (↑(2 * i) - 1) ∧
      mark p ↑(2 * i) = mark q ↑(2 * i) := by
  simp only [fineCode, Prod.mk.injEq]
  constructor
  · rintro ⟨hu, hw⟩ i hi
    have he (j : ℤ) (hl : -1 ≤ j) (hr : j < ↑(2 * m) - 1) :
        mark p j = mark q j := by
      have hidx : j = -1 + ↑(j + 1).toNat := by omega
      rw [hidx]
      exact congrFun hw ⟨(j + 1).toNat, by omega⟩
    refine ⟨?_, he _ (by omega) (by omega), he _ (by omega) (by omega)⟩
    have h₀ : (p.val 0).1 = (q.val 0).1 := by rw [sign_of_upper, sign_of_upper q, hu]
    have hb : block p 0 (2 * i) = block q 0 (2 * i) := by
      funext j
      exact he (0 + j.val) (by omega) (by omega)
    unfold upper
    rw [← zero_add (↑(2 * i) : ℤ), side_after, side_after q, hb, h₀]
  · intro he
    refine ⟨by simpa using (he 0 hm).1, ?_⟩
    funext j
    let i := j.val / 2
    have hi : i < m := by unfold i; omega
    unfold block
    rcases show (-1 + j.val : ℤ) = ↑(2 * i) - 1 ∨ (-1 + j.val : ℤ) = ↑(2 * i) by
      unfold i
      omega with a | b
    · rw [a]; exact (he i hi).2.1
    · rw [b]; exact (he i hi).2.2

/-- At widths and tolerances resolving the two incident marks, there are exactly
two distinguishable classes for every ternary record of length `2m`. -/
theorem resolution_fine (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0)
    (hl : 134 * h ^ 2 < ε) (hu : ε ≤ h / 8) (hm : 0 < m) :
    Resolution h ε n m (2 * 9 ^ m) := by
  rw [show 2 * 9 ^ m = Fintype.card (Bool × Block (2 * m)) by simp [Block, pow_mul]]
  apply resolution_of_code hh hs hn (by nlinarith) _ (fineCode_surjective m)
  · intro p q z w hz hw hr ht he i hi
    obtain ⟨ha, hb, hc⟩ := (fineCode_eq_iff hm p q).mp he i hi
    exact (dist_same_read hh hs hz hw hr ht _ ha hb hc).trans_lt hl
  · intro p q z w hz hw hr ht hd
    apply (fineCode_eq_iff hm p q).mpr
    intro i hi
    exact read_of_dist_lt hh hs hz hw hr ht _ ((hd i hi).trans_le (by linarith))

open Filter Topology

theorem entropy_coarse (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0)
    (hl : 24 * h < ε) (hu : ε ≤ 7 / 10) :
    netEntropyEntourage (word 1 n h) (layer h) {p | dist p.1 p.2 < ε} = ENNReal.log 2 := by
  rw [netEntropyEntourage, ← ExpGrowth.expGrowthSup_pow]
  apply ExpGrowth.expGrowthSup_congr
  exact Eventually.of_forall fun m ↦ by simp [(resolution_coarse hh hs hn hl hu m).2.1]

theorem entropy_fine (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0)
    (hl : 134 * h ^ 2 < ε) (hu : ε ≤ h / 8) :
    netEntropyEntourage (word 1 n h) (layer h) {p | dist p.1 p.2 < ε} = ENNReal.log 9 := by
  rw [netEntropyEntourage, ← ExpGrowth.expGrowthSup_pow]
  apply le_antisymm
  · apply ExpGrowth.expGrowthSup_le_of_eventually_le (b := 2) (by finiteness)
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp [(resolution_fine hh hs hn hl hu hm).2.1]
  · apply ExpGrowth.expGrowthSup_of_eventually_ge (b := 2) (by norm_num)
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp [(resolution_fine hh hs hn hl hu hm).2.1]

/-- At a fixed small radius the observed entropy eventually equals `log 2`.
Observations at any sufficiently small fixed fraction of the width retain it all. -/
theorem entropy_crossover {c : ℝ} (hε : 0 < ε) (hu : ε ≤ 7 / 10)
    (hc : 0 < c) (hc' : c ≤ 1 / 8) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n : ℕ, n ≠ 0 →
      netEntropyEntourage (word 1 n h) (layer h) {p | dist p.1 p.2 < ε} = ENNReal.log 2 ∧
      netEntropyEntourage (word 1 n h) (layer h) {p | dist p.1 p.2 < c * h} = ENNReal.log 9 ∧
      coverEntropy (word 1 n h) (layer h) = ENNReal.log 9 := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / 24 by positivity),
    Ioo_mem_nhdsGT (show 0 < c / 134 by positivity)] with h he hf
  obtain ⟨hh, hl⟩ := he
  have hd := hf.2
  have hs : h ≤ 1 / 100 := by linarith
  intro n hn
  exact ⟨entropy_coarse hh hs hn (by linarith) hu,
    entropy_fine hh hs hn (by nlinarith) (by nlinarith), entropy_layer hh hs hn⟩

end

end TDCSG.Smoothing.Horseshoe.Rim

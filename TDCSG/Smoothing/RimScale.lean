/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimScaleCodes

/-!
# Strict separation at intermediate resolution and after missed observations
-/

@[expose] public section

open Set Dynamics

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h ε : ℝ} {n m : ℕ} {I : Finset ℕ}

/-- Strict separation at some retained full-word time. -/
def SampleSeparated (h ε : ℝ) (n : ℕ) (I : Finset ℕ) (A : Finset ℂ) : Prop :=
  ↑A ⊆ layer h ∧ (A : Set ℂ).Pairwise fun x y ↦
    ∃ i ∈ I, ε < dist ((word 1 n h)^[i] x) ((word 1 n h)^[i] y)

/-- Attained maximum of the sizes of strictly separated families. -/
def SampleMaximum (h ε : ℝ) (n : ℕ) (I : Finset ℕ) (c : ℕ) : Prop :=
  IsGreatest {k | ∃ A : Finset ℂ, A.card = k ∧ SampleSeparated h ε n I A} c

private theorem maximum_of_reading {α : Type} [Fintype α] [DecidableEq α]
    (f : Option Bool → α) (hf : Function.Surjective f)
    (hc : 2 * Fintype.card α * Fintype.card α = (links f true).card)
    (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) (hI : I.Nonempty)
    (hread : ∀ {p q : Itinerary} {z w : ℤ → ℂ}, Orbit h z → Orbit h w →
      Reads h p z → Reads h q w → ∀ j, dist (z j) (w j) ≤ ε ↔ upper p j = upper q j ∧
        f (mark p (j - 1)) = f (mark q (j - 1)) ∧ f (mark p j) = f (mark q j)) :
    SampleMaximum h ε n I
      ((links f true).card ^ runs I * (links f false).card ^ (I.card - runs I)) := by
  classical
  obtain ⟨e, he⟩ := conjugacy hh hs
  obtain ⟨B, inst, u, hu, heq, hcard⟩ := sampled_codes f hf hc I hI
  have same (p q : Itinerary) : u p = u q ↔
      ∀ i ∈ I, dist ((word 1 n h)^[i] (e p)) ((word 1 n h)^[i] (e q)) ≤ ε := by
    obtain ⟨z, hz, hr, hp⟩ := (he p).1
    obtain ⟨w, hw, ht, hq⟩ := (he q).1
    rw [heq]
    refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
    rw [word_eq_cycle hn, cycle_iterate, ← hp, ← hq, hz.iterate, hw.iterate,
      hread hz hw hr ht]
  choose r hr using hu
  let v (b : B) := (e (r b)).val
  have hv : Function.Injective v := by
    intro a b hab
    have h : r a = r b := e.injective (Subtype.ext hab)
    rw [← hr a, ← hr b, h]
  rw [← hcard]
  constructor
  · refine ⟨Finset.univ.image v, by rw [Finset.card_image_of_injective _ hv]; rfl, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e (r a)).property
    · intro x hx y hy hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      by_contra! hno
      have he' := (same (r a) (r b)).mpr hno
      rw [hr, hr] at he'
      exact hne (congrArg v he')
  · rintro _ ⟨S, rfl, hS, hsep⟩
    let g (x : S) := e.symm ⟨x.val, hS x.property⟩
    have hg (x : S) : (e (g x)).val = x.val := by simp [g]
    have hinj : Function.Injective (u ∘ g) := by
      intro x y hxy
      by_contra hne
      obtain ⟨i, hi, hd⟩ := hsep x.property y.property (fun h ↦ hne (Subtype.ext h))
      have hle := (same (g x) (g y)).mp hxy i hi
      rw [hg, hg] at hle
      exact hd.not_ge hle
    simpa using Fintype.card_le_of_injective _ hinj

/-- Every new run contributes eight choices, each further reading in it seven. -/
theorem sampled_intermediate (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) (hI : I.Nonempty) :
    SampleMaximum h ε n I (8 ^ runs I * 7 ^ (I.card - runs I)) := by
  have hf : Function.Surjective largeStay := by
    rintro (_ | _)
    · exact ⟨none, rfl⟩
    · exact ⟨some false, rfl⟩
  rw [show 8 = (links largeStay true).card by decide,
    show 7 = (links largeStay false).card by decide]
  exact maximum_of_reading largeStay hf (by decide) hh (by linarith) hn hI
    (fun hz hw hr ht ↦ dist_le_iff_largeStay hh hs hl hu hz hw hr ht)

/-- At fine precision the initial side of every run is independently readable. -/
theorem sampled_fine (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hl : 134 * h ^ 2 < ε) (hu : ε < h / 4) (hn : n ≠ 0) (hI : I.Nonempty) :
    SampleMaximum h ε n I (2 ^ runs I * 9 ^ I.card) := by
  have he : (links id true).card ^ runs I * (links id false).card ^ (I.card - runs I) =
      2 ^ runs I * 9 ^ I.card := by
    rw [show (links id true).card = 2 * 9 by decide, show (links id false).card = 9 by decide,
      mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le (show runs I ≤ I.card from
        Finset.card_filter_le _ _)]
  rw [← he]
  apply maximum_of_reading id Function.surjective_id (by decide) hh hs hn hI
  intro p q z w hz hw hr ht j
  constructor
  · exact fun hd ↦ read_of_dist_lt hh hs hz hw hr ht j (hd.trans_lt hu)
  · rintro ⟨ha, hb, hc⟩
    exact (dist_same_read hh hs hz hw hr ht j ha hb hc).trans hl.le

theorem runs_range_succ (m : ℕ) : runs (Finset.range (m + 1)) = 1 := by
  have h : ((Finset.range (m + 1)).filter fun i ↦ i + 1 ∉ Finset.range (m + 1)) = {m} := by
    ext i
    simp
    omega
  rw [runs, h, Finset.card_singleton]

/-- Strictly separated trajectories at intermediate precision for a consecutive window. -/
theorem separated_intermediate (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) (m : ℕ) :
    IsGreatest {k | ∃ A : Finset ℂ, A.card = k ∧ WordSeparated h ε n (m + 1) A}
      (8 * 7 ^ m) := by
  simpa only [SampleMaximum, SampleSeparated, WordSeparated, runs_range_succ, pow_one,
    Finset.card_range, Nat.succ_sub_one, Finset.mem_range] using
      sampled_intermediate hh hs hl hu hn (Finset.nonempty_range_iff.mpr m.succ_ne_zero)

open Filter

/-- Exponential growth per word using strict separation, with no disjoint-ball condition. -/
def strictRate (h ε : ℝ) (n : ℕ) : EReal :=
  ExpGrowth.expGrowthSup fun m ↦
    ↑(sSup {k | ∃ A : Finset ℂ, A.card = k ∧ WordSeparated h ε n m A} : ℕ)

theorem strictRate_intermediate (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) :
    strictRate h ε n = ENNReal.log 7 := by
  rw [strictRate, ← ExpGrowth.expGrowthSup_pow]
  apply le_antisymm
  · apply ExpGrowth.expGrowthSup_le_of_eventually_le (b := 2) (by finiteness)
    filter_upwards [eventually_gt_atTop 0] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [(separated_intermediate hh hs hl hu hn k).csSup_eq, pow_succ', ← mul_assoc]
    push_cast
    exact mul_le_mul_left (by norm_num) _
  · apply ExpGrowth.expGrowthSup_of_eventually_ge (b := 1) (by norm_num)
    filter_upwards [eventually_gt_atTop 0] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [(separated_intermediate hh hs hl hu hn k).csSup_eq, pow_succ', one_mul]
    push_cast
    exact mul_le_mul_left (by norm_num) _

end

end TDCSG.Smoothing.Horseshoe.Rim

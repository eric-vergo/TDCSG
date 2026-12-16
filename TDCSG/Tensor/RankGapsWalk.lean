/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RankGaps

/-! # Directed gap edges and a universal read budget -/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps

open Laminar.CrossingExample (reading)

variable {m q : ℕ} {z : Fin m × Site → ℂ}

/-- A double occurrence order, with positions numbered from zero. -/
abbrev Order (m : ℕ) := Fin m × Bool ≃ Fin (2 * m)

variable (e : Order m) (v : Word m)

/-- First and second event times, independently of the supplied Bool labels. -/
def first (j : Fin m) := min (e (j, false)).val (e (j, true)).val

/-- Time at which the column returns to its initial value. -/
def second (j : Fin m) := max (e (j, false)).val (e (j, true)).val

/-- Each bit contributes an edge from its first switch's gap to its second switch's gap.
Both endpoints in the same gap give zero. -/
def flow (a b : ℕ) (y : Fin m → ℤ) : ℤ :=
  (∑ j, if first e j ∈ Set.Ico a b then y j else 0) -
    ∑ j, if second e j ∈ Set.Ico a b then y j else 0

theorem changed (k : ℕ) (j : Fin m) :
    walk e v k j ≠ v j ↔ first e j < k ∧ k ≤ second e j := by
  unfold walk first second
  cases v j <;> simp [Bool.xor] <;> omega

theorem flow_eq {a b : ℕ} (hab : a ≤ b) (y : Fin m → ℤ) :
    flow e a b y = mass v (walk e v b) y - mass v (walk e v a) y := by
  simp only [flow, mass, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [changed, Set.mem_Ico]
  have h : first e j ≤ second e j := min_le_max
  split_ifs <;> omega

/-- Ordered reads starting at row zero. The wrap gap follows from conservation.
For any anchor or ordering use `circulation_iff` directly. -/
theorem flow_iff (f : Fin (q + 1) → ℕ) (hf : Monotone f) (hz : f 0 = 0) :
    Separates (walk e v ∘ f) ↔ ∀ y, Signed y → ∑ j, y j = 0 →
      (∀ i : Fin q, flow e (f i.castSucc) (f i.succ) y = 0) → y = 0 := by
  have hv : walk e v 0 = v := by ext; simp [walk]
  rw [circulation_iff]
  simp only [Circulation, Function.comp_apply, hz, hv, and_imp,
    flow_eq e v (hf (Fin.castSucc_le_succ _))]

private theorem occurs (i : Fin m) : ∃ b, (e (i, b)).val = first e i := by
  unfold first
  rcases le_total (e (i, false)).val (e (i, true)).val with h | h
  · exact ⟨false, (min_eq_left h).symm⟩
  · exact ⟨true, (min_eq_right h).symm⟩

private theorem different (i j : Fin m) (b : Bool) (hij : i ≠ j) :
    (e (i, b)).val ≠ first e j := by
  obtain ⟨c, hc⟩ := occurs e j
  rw [← hc]
  exact fun h ↦ hij (congrArg Prod.fst (e.injective (Fin.ext h)))

/-- Read at zero, then immediately after each first switch except the last one.
The least switched nonzero entry of a putative collision is exposed by its own read. -/
theorem after_first_short (hm : 0 < m) :
    ∃ f : Fin m → Fin (2 * m), Separates (fun i ↦ walk e v (f i).val) ∧
      ∀ i, (f i).val + 2 ≤ 2 * m := by
  obtain ⟨o, -, hmax⟩ := Finset.univ.exists_max_image (first e)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hl (i : Fin m) : first e i + 1 ≤ second e i ∧ second e i < 2 * m := by
    have hne : (e (i, false)).val ≠ (e (i, true)).val :=
      fun he ↦ Bool.false_ne_true (congrArg Prod.snd (e.injective (Fin.ext he)))
    unfold first second
    omega
  let f (i : Fin m) : Fin (2 * m) :=
    if i = o then ⟨0, by omega⟩ else ⟨first e i + 1, (hl i).1.trans_lt (hl i).2⟩
  have hshort (i) : (f i).val + 2 ≤ 2 * m := by
    unfold f
    split
    · simp only; omega
    rename_i hi
    obtain ⟨b, hb⟩ := occurs e i
    have hne := different e i o b hi
    have := hmax i (Finset.mem_univ _)
    have := hl o
    simp only
    omega
  refine ⟨f, (separates_iff _ o).mpr ?_, hshort⟩
  intro y _ ht hg
  have hv : walk e v (f o).val = v := by ext; simp [f, walk]
  simp only [hv] at hg
  by_contra hn
  let s := Finset.univ.filter fun i ↦ y i ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    apply hn
    funext j
    by_contra hj
    exact h ⟨j, by simpa [s] using hj⟩
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image (first e) hs
  have hy : y i ≠ 0 := (Finset.mem_filter.mp hi).2
  have later (j : Fin m) (hj : j ≠ i) (hj' : y j ≠ 0) : first e i < first e j := by
    obtain ⟨d, hd⟩ := occurs e i
    exact lt_of_le_of_ne (hmin j (by simp [s, hj'])) (hd ▸ different e i j d hj.symm)
  have hio : i ≠ o := by
    intro h
    subst i
    apply hy
    rw [← ht]
    symm
    exact Fintype.sum_eq_single o fun j hj ↦ by
      by_contra h'
      exact (later j hj h').not_ge (hmax j (Finset.mem_univ _))
  specialize hg i
  unfold mass at hg
  rw [Fintype.sum_eq_single i] at hg
  · simp [changed, f, hio, (hl i).1, hy] at hg
  · intro j hj
    split
    · rename_i he
      by_contra h
      have := ((changed e v _ _).mp he).1
      apply (later j hj h).not_ge
      simpa [f, hio] using this
    · rfl

/-- Every positive width admits a separating list as long as the width. -/
theorem after_first (hm : 0 < m) :
    ∃ f : Fin m → Fin (2 * m), Separates (fun i ↦ walk e v (f i).val) := by
  obtain ⟨f, hf, -⟩ := after_first_short e v hm
  exact ⟨f, hf⟩

/-- Every stable walk, even with repeated partition words, admits m labelled reads. -/
theorem universal (hm : 0 < m) (hz : StableTable z (fun i ↦ walk e v i.val)) :
    Resolves z m := by
  obtain ⟨f, hf⟩ := after_first e v hm
  exact resolves_iff.mpr ⟨_, fun i ↦ (hz.at_center.2 _).mpr ⟨f i, rfl⟩, hf⟩

/-- Exact criterion for the minimum number of physical line reads.
There is no requirement to read row zero or to query in switch order. -/
theorem physical_iff (hz : StableTable z (fun i ↦ walk e v i.val)) :
    Resolves z (q + 1) ↔ ∃ f : Fin (q + 1) → Fin (2 * m),
      ∀ y, Signed y → Circulation (fun i ↦ walk e v (f i).val) y → y = 0 := by
  simp_rw [← circulation_iff]
  rw [resolves_iff]
  constructor
  · rintro ⟨T, ht, hs⟩
    choose f hf using fun i ↦ (hz.at_center.2 _).mp (ht i)
    exact ⟨f, (funext hf) ▸ hs⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, fun i ↦ (hz.at_center.2 _).mpr ⟨f i, rfl⟩, hf⟩

/-- A disjoint family of signed zero-divergence flows gives independent choices with
one common list of relative readings. Their totals must all differ. -/
theorem disjoint_bound {k : ℕ} {T : Fin (q + 1) → Word m} (h : Separates T)
    (s : Fin k → Fin m → ℤ) (hs : ∀ i, Signed (s i))
    (hn : ∀ i, ∃ j, s i j ≠ 0)
    (hd : ∀ i l j, s i j ≠ 0 → s l j ≠ 0 → i = l)
    (hg : ∀ i r, mass (T 0) (T r) (s i) = 0) : 2 ^ k ≤ m + 1 := by
  let X (b : Word k) (j : Fin m) := ∑ i, if b i then s i j else 0
  let F (b : Word k) := ∑ j, X b j
  have one (b : Word k) (i : Fin k) (j : Fin m) (hi : s i j ≠ 0) :
      X b j = if b i then s i j else 0 := by
    apply Fintype.sum_eq_single i
    intro l hl
    rw [show s l j = 0 by by_contra he; exact hl (hd l i j he hi)]
    simp
  have signed (a b : Word k) : Signed (X a - X b) := by
    intro j
    simp only [Pi.sub_apply, Set.mem_Icc]
    by_cases hj : ∃ i, s i j ≠ 0
    · obtain ⟨i, hi⟩ := hj
      rw [one a i j hi, one b i j hi]
      have := Set.mem_Icc.mp (hs i j)
      split_ifs <;> omega
    · push Not at hj
      simp [X, hj]
  have hm (b : Word k) (r) : mass (T 0) (T r) (X b) = 0 := by
    have he : mass (T 0) (T r) (X b) =
        ∑ j, ∑ i, if T r j ≠ T 0 j then (if b i then s i j else 0) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split <;> simp [X]
    rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    cases hi : b i
    · simp
    · simpa [mass] using hg i r
  have hi : Function.Injective F := by
    intro a b he
    have hz : X a - X b = 0 := by
      apply (separates_iff T 0).mp h _ (signed a b)
      · simpa [F, Finset.sum_sub_distrib, sub_eq_zero] using he
      · intro r
        have hx : mass (T 0) (T r) (X a - X b) =
            mass (T 0) (T r) (X a) - mass (T 0) (T r) (X b) := by
          simp only [mass, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split <;> simp
        rw [hx, hm, hm, sub_zero]
    funext i
    obtain ⟨j, hj⟩ := hn i
    have hh := congrFun (sub_eq_zero.mp hz) j
    rw [one a i j hj, one b i j hj] at hh
    cases ha : a i <;> cases hb : b i <;> simp [ha, hb, hj, Ne.symm hj] at hh ⊢
  obtain ⟨a, -, ha⟩ := Finset.univ.exists_min_image F Finset.univ_nonempty
  have bound (b : Word k) : 0 ≤ F b - F a ∧ F b - F a ≤ m := by
    refine ⟨sub_nonneg.mpr (ha b (Finset.mem_univ _)), ?_⟩
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ (signed b a j).2)
    simpa [F, Finset.sum_sub_distrib] using hh
  let f (b : Word k) : Fin (m + 1) :=
    ⟨(F b - F a).toNat, by have := bound b; omega⟩
  have hf : Function.Injective f := by
    intro u v he
    have h' : (F u - F a).toNat = (F v - F a).toNat := congrArg Fin.val he
    apply hi
    have := bound u
    have := bound v
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hf

end TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps

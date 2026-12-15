/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.Distance
public import Mathlib.Combinatorics.SetFamily.Shatter

/-! # Shattering bounds on finite quantum codes -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code

namespace TDCSG.Tiling.Distance

variable {S A L : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  [DecidableEq L] {V : L → (S → A) → ℂ} {s : Finset S}

omit [DecidableEq L] in
private theorem cylinder_univ (V : L → (S → A) → ℂ) (x : S → A) (i j : L) :
    cylinder V Finset.univ x i j = conj (V i x) * V j x := by
  have he (y : S → A) : (∀ k ∈ Finset.univ, y k = x k) ↔ y = x := by
    simp [funext_iff]
  simp only [cylinder, he]
  simp

variable [Nontrivial L]

/-- Some rank-one basis projector has nonzero, hence nonscalar, compression. -/
theorem IsCode.exists_atom (h : IsCode V) :
    ∃ x, ¬ Scalar (cylinder V Finset.univ x) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne L
  have hi : ∃ x, V i x ≠ 0 := by
    by_contra! hn
    simpa [overlap, hn] using h i i
  obtain ⟨x, hx⟩ := hi
  refine ⟨x, ?_⟩
  rintro ⟨c, hc⟩
  simp only [cylinder_univ] at hc
  have hzero : V j x = 0 :=
    (mul_eq_zero.mp (by simpa [hij] using hc i j)).resolve_left (by simpa using hx)
  have hc0 : c = 0 := by simpa [hzero] using (hc j j).symm
  simpa [hc0, hx] using hc i i

omit [DecidableEq L] [Nontrivial L] in
private theorem sum_cylinder (V : L → (S → A) → ℂ) (x : S → A) {k : S} (hk : k ∈ s)
    (i j : L) :
    ∑ a, cylinder V s (Function.update x k a) i j = cylinder V (s.erase k) x i j := by
  unfold cylinder
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (y k)]
  · have hm : (∀ l ∈ s, y l = Function.update x k (y k) l) ↔
        ∀ l ∈ s.erase k, y l = x l := by
      constructor
      · intro h l hl
        obtain ⟨hn, hs⟩ := Finset.mem_erase.mp hl
        simpa [hn] using h l hs
      · intro h l hl
        by_cases hn : l = k
        · simp [hn]
        simpa [hn] using h l (Finset.mem_erase.mpr ⟨hn, hl⟩)
    simp only [hm]
  · exact fun a _ ha ↦ ite_eq_right fun h ↦ ha (by simpa using (h k hk).symm)
  · simp

omit [Nontrivial L] in
private theorem alternatives (x : S → A) {k : S} (hk : k ∈ s)
    (h : ¬ Scalar (cylinder V s x)) (hp : Scalar (cylinder V (s.erase k) x)) :
    ∃ a, a ≠ x k ∧ ¬ Scalar (cylinder V s (Function.update x k a)) := by
  by_contra! ha
  obtain ⟨c, hc⟩ := hp
  let T := Finset.univ.erase (x k)
  have hd (a : A) (ha' : a ∈ T) : ∃ d : ℂ, ∀ i j,
      cylinder V s (Function.update x k a) i j = if i = j then d else 0 :=
    ha a (Finset.mem_erase.mp ha').1
  choose! d hd using hd
  apply h
  refine ⟨c - ∑ a ∈ T, d a, fun i j ↦ ?_⟩
  have hsum := Finset.sum_erase_add Finset.univ
    (fun a ↦ cylinder V s (Function.update x k a) i j) (Finset.mem_univ (x k))
  rw [sum_cylinder V x hk, hc, Function.update_eq_self] at hsum
  rw [Finset.sum_congr rfl (fun a ha' ↦ hd a ha' i j)] at hsum
  rw [eq_sub_of_add_eq' hsum]
  by_cases he : i = j <;> simp [he, T]

/-- Sites supporting a smallest nonscalar cylinder. For each such outcome and each
site, another nonscalar outcome differs at that site alone. -/
theorem IsCode.exists_pseudocube (h : IsCode V) :
    ∃ s : Finset S, distance V ≤ s.card ∧ (∃ x, ¬ Scalar (cylinder V s x)) ∧
      ∀ x, ¬ Scalar (cylinder V s x) → ∀ k ∈ s,
        ∃ a, a ≠ x k ∧ ¬ Scalar (cylinder V s (Function.update x k a)) := by
  classical
  let T := Finset.univ.filter fun t ↦ ∃ x, ¬ Scalar (cylinder V t x)
  have ht : T.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.exists_atom⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image T Finset.card ht
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s, distance_le (fun hd ↦ hx (hd.cylinder x)), ⟨x, hx⟩, ?_⟩
  intro y hy k hk
  apply alternatives y hk hy
  by_contra hn
  exact (Finset.card_erase_lt_of_mem hk).not_ge
    (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hn⟩))


/-- A nonempty family of projected words where each coordinate of each word
can be changed independently of the others, possibly in a word-dependent way. -/
def DSShatters (F : Set (S → A)) (s : Finset S) : Prop :=
  ∃ P : Set (s → A), P.Nonempty ∧
    (∀ p ∈ P, ∃ x ∈ F, ∀ k : s, x k = p k) ∧
    ∀ p ∈ P, ∀ k : s, ∃ q ∈ P, q k ≠ p k ∧ ∀ l, l ≠ k → q l = p l

/-- The Daniely–Shalev-Shwartz dimension on finite sites and a finite alphabet. -/
def dsDim (F : Set (S → A)) : ℕ := by
  classical
  exact (Finset.univ.filter (DSShatters F)).sup Finset.card

omit [Nontrivial L] in
private theorem exists_word {x : S → A} (hx : ¬ Scalar (cylinder V s x)) :
    ∃ y, (∃ i, V i y ≠ 0) ∧ ∀ k ∈ s, y k = x k := by
  by_contra! h
  apply hx
  refine ⟨0, fun i j ↦ ?_⟩
  simp only [ite_self, cylinder]
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with he
  · have hi : V i y = 0 := by
      by_contra hn
      obtain ⟨k, hk, hne⟩ := h y ⟨i, hn⟩
      exact hne (he k hk)
    simp [hi]
  · rfl

omit [DecidableEq A] in
/-- A support family on any finite alphabet contains a projected pseudocube
of dimension at least the exact distance. -/
theorem IsCode.dsShatters (h : IsCode V) {F : Set (S → A)}
    (hF : ∀ i y, V i y ≠ 0 → y ∈ F) :
    ∃ s : Finset S, distance V ≤ s.card ∧ DSShatters F s := by
  classical
  obtain ⟨s, hd, ⟨x, hx⟩, hchange⟩ := h.exists_pseudocube
  let P : Set (s → A) := {p | ∃ y, ¬ Scalar (cylinder V s y) ∧ ∀ k : s, y k = p k}
  refine ⟨s, hd, P, ⟨fun k ↦ x k, x, hx, fun _ ↦ rfl⟩, ?_, ?_⟩
  · rintro p ⟨y, hy, hp⟩
    obtain ⟨z, ⟨i, hi⟩, hz⟩ := exists_word hy
    exact ⟨z, hF i z hi, fun k ↦ (hz k k.property).trans (hp k)⟩
  · rintro p ⟨y, hy, hp⟩ k
    obtain ⟨a, ha, hn⟩ := hchange y hy k k.property
    refine ⟨fun l ↦ Function.update y k.val a l, ⟨_, hn, fun _ ↦ rfl⟩, ?_, ?_⟩
    · simpa [← hp k] using ha
    · intro l hl
      simp only [Function.update_of_ne (mt Subtype.ext hl), hp]

omit [DecidableEq A] in
/-- Arbitrary finite alphabets obey the Daniely–Shalev-Shwartz bound. -/
theorem IsCode.distance_le_dsDim (h : IsCode V) {F : Set (S → A)}
    (hF : ∀ i y, V i y ≠ 0 → y ∈ F) : distance V ≤ dsDim F := by
  classical
  obtain ⟨s, hd, hs⟩ := h.dsShatters hF
  exact hd.trans (Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))


/-- Occupied subset of a binary word. -/
def occupied (x : S → Bool) : Finset S := Finset.univ.filter fun k ↦ x k

omit [DecidableEq S] in
theorem mem_occupied {x : S → Bool} {k : S} : k ∈ occupied x ↔ x k = true := by
  simp [occupied]

/-- A projected binary pseudocube realizes every binary pattern. -/
theorem DSShatters.shatters {F : Finset (Finset S)}
    (h : DSShatters {x : S → Bool | occupied x ∈ F} s) : F.Shatters s := by
  obtain ⟨P, ⟨p₀, hp₀⟩, hP, hchange⟩ := h
  intro t ht
  let goal := fun k : s ↦ decide (k.val ∈ t)
  have fill (u : Finset s) : ∃ p ∈ P, ∀ l ∈ u, p l = goal l := by
    induction u using Finset.induction_on with
    | empty => exact ⟨p₀, hp₀, by simp⟩
    | @insert k u hk ih =>
      obtain ⟨p, hp, hm⟩ := ih
      by_cases he : p k = goal k
      · exact ⟨p, hp, by
          intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact he
          · exact hm l hl⟩
      obtain ⟨q, hq, hne, hrest⟩ := hchange p hp k
      refine ⟨q, hq, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · revert he hne
        cases p l <;> cases goal l <;> cases q l <;> simp
      · exact (hrest l (fun h ↦ hk (h ▸ hl))).trans (hm l hl)
  obtain ⟨p, hp, hm⟩ := fill Finset.univ
  obtain ⟨x, hx, he⟩ := hP p hp
  refine ⟨occupied x, hx, ?_⟩
  ext k
  by_cases hk : k ∈ s
  · have hbit : x k = decide (k ∈ t) := (he ⟨k, hk⟩).trans (hm _ (Finset.mem_univ _))
    simp [mem_occupied, hbit, hk]
  · simp [hk, mt (@ht k) hk]

/-- Binary exact distance is at most the Vapnik–Chervonenkis dimension
of any family supporting all the logical columns. -/
theorem IsCode.distance_le_vcDim {W : L → (S → Bool) → ℂ} (h : IsCode W)
    {F : Finset (Finset S)} (hF : ∀ i y, W i y ≠ 0 → occupied y ∈ F) :
    distance W ≤ F.vcDim := by
  obtain ⟨s, hd, hs⟩ := h.dsShatters (F := {x | occupied x ∈ F}) hF
  exact hd.trans hs.shatters.card_le_vcDim

omit [DecidableEq A] in
/-- For a nontrivial isometric code the infimum defining distance is attained. -/
theorem IsCode.exists_bad (h : IsCode V) :
    ∃ s : Finset S, s.card = distance V ∧ ¬ Detects V s := by
  classical
  obtain ⟨x, hx⟩ := h.exists_atom
  exact Nat.sInf_mem (s := {n | ∃ s : Finset S, s.card = n ∧ ¬ Detects V s})
    ⟨_, Finset.univ, rfl, fun hd ↦ hx (hd.cylinder x)⟩

omit [DecidableEq A] in
theorem IsCode.distance_pos (h : IsCode V) : 0 < distance V := by
  obtain ⟨s, hs, hd⟩ := h.exists_bad
  rw [← hs, Finset.card_pos]
  exact Finset.nonempty_iff_ne_empty.mpr (fun he ↦ hd (he.symm ▸ h.detects_empty))

end TDCSG.Tiling.Distance

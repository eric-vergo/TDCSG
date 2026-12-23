/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Tiling

/-! # Independent checks on physical shifts, erasures and depth -/

open Metric Set TDCSG TDCSG.Tiling.TripleCode TDCSG.Tiling.Distance TDCSG.Tiling.PhysicalSupport

namespace PhysicalSupportReview

variable {m n c : ℕ} {r : ℝ} {u : Addr c → ℂ} {x : (Fin 3 → Bool) → ℂ}

/-- If we erase exactly the sites that read true on a selected shift, the only
recoverable such loss is the empty one. -/
theorem selected_loss [NeZero c] (h : Realizes m n c r u x) (p : Fin 3 → Bool)
    (s : Finset (Addr c)) (hs : ∀ j, j ∈ s ↔ u j - x p ∈ orbit m n r r 0) :
    Recoverable (encode c) s ↔ ∀ k, p k = false := by
  rw [recoverable_encode_iff]
  simp [hs, h.test]
  exact fun hp ↦ ⟨0, hp 0⟩

/-- All orbit readings are selected readings precisely at one copy. -/
theorem exhaustive_iff [NeZero c] (h : Realizes m n c r u x) :
    (∀ z ∈ orbit m n r r 0, ∃ p, ∀ j, u j - z ∈ orbit m n r r 0 ↔
      u j - x p ∈ orbit m n r r 0) ↔ c = 1 := by
  classical
  constructor
  · intro hall
    by_contra hne
    obtain ⟨z, hz, i, j, he, hi, hj⟩ := h.extra (by have := NeZero.ne c; omega)
    obtain ⟨p, hp⟩ := hall z hz
    exact hj ((hp j).mpr ((h.test p j).mpr (he ▸ (h.test p i).mp ((hp i).mp hi))))
  rintro rfl z _
  refine ⟨fun k ↦ decide (u (k, 0) - z ∈ orbit m n r r 0), ?_⟩
  rintro ⟨k, l⟩
  rw [h.test, Subsingleton.elim l 0]
  simp

/-- Even a larger finite menu can miss arbitrarily close copies within any
one class. An additional shift in the same orbit always distinguishes them. -/
theorem finite_menu {v : Fin 3 × ℕ → ℂ} (hr : 1 ≤ r) (hi : Function.Injective v)
    (h : ∀ c : ℕ, 0 < c → Realizes m n c r (fun j ↦ v (j.1, j.2.val)) x)
    (k : Fin 3) {δ : ℝ} (hδ : 0 < δ) {I : Type} [Finite I] (y : I → ℂ) :
    ∃ i j : ℕ, 0 < dist (v (k, i)) (v (k, j)) ∧ dist (v (k, i)) (v (k, j)) < δ ∧
      (∀ t, v (k, i) - y t ∈ orbit m n r r 0 ↔ v (k, j) - y t ∈ orbit m n r r 0) ∧
      ∃ z ∈ orbit m n r r 0, z ∉ range x ∧ z ∉ range y ∧
        ¬ (v (k, i) - z ∈ orbit m n r r 0 ↔ v (k, j) - z ∈ orbit m n r r 0) := by
  classical
  have hv (i : ℕ) : v (k, i) ∈ orbit m n r r 0 :=
    (h (i + 1) (by omega)).address_mem (k, ⟨i, by omega⟩)
  have ht (p : Fin 3 → Bool) (i : ℕ) : v (k, i) - x p ∈ orbit m n r r 0 ↔ p k = true :=
    (h (i + 1) (by omega)).test p (k, ⟨i, by omega⟩)
  obtain ⟨T, -, hT, hcover⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 + r)).finite_cover_balls (half_pos hδ)
  have := hT.to_subtype
  have near (i : ℕ) : ∃ z : T, dist (v (k, i)) z.val < δ / 2 := by
    have hball : v (k, i) ∈ closedBall (0 : ℂ) (1 + r) := by
      rw [mem_closedBall, dist_zero_right]
      exact norm_le hr (hv i)
    obtain ⟨z, hz, hd⟩ := mem_iUnion₂.mp (hcover hball)
    exact ⟨⟨z, hz⟩, mem_ball.mp hd⟩
  choose f hf using near
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i ↦ (f i, fun t ↦ decide (v (k, i) - y t ∈ orbit m n r r 0)))
  obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
  have hne : v (k, i) ≠ v (k, j) := hi.ne (by simp [hij])
  have hy (t) : v (k, i) - y t ∈ orbit m n r r 0 ↔ v (k, j) - y t ∈ orbit m n r r 0 := by
    simpa using congrFun he₂ t
  obtain ⟨z, hz, hsep⟩ := separates (fun _ ha ↦ norm_le hr ha) (mem_orbit_self ..) (hv i) hne
  refine ⟨i, j, dist_pos.mpr hne, ?_, hy, z, hz, ?_, ?_, hsep⟩
  · have hd := hf i
    rw [he₁] at hd
    linarith [hf j, dist_triangle_right (v (k, i)) (v (k, j)) (f j).val]
  · rintro ⟨p, rfl⟩
    exact hsep ((ht p i).trans (ht p j).symm)
  · rintro ⟨t, rfl⟩
    exact hsep (hy t)

/-- For one fixed fivefold realization, the least signed word length needed
to produce a distinguishing shift is unbounded in each class. -/
theorem depth :
    ∃ (v : Fin 3 × ℕ → ℂ) (x : (Fin 3 → Bool) → ℂ), Function.Injective v ∧
      (∀ c : ℕ, 0 < c → Realizes 5 5 c 680 (fun j ↦ v (j.1, j.2.val)) x) ∧
      ∀ (k : Fin 3) (δ : ℝ), 0 < δ → ∀ d : ℕ, ∃ i j : ℕ,
        0 < dist (v (k, i)) (v (k, j)) ∧ dist (v (k, i)) (v (k, j)) < δ ∧
        let agree := fun w ↦ v (k, i) - applyWord 5 680 w 0 ∈ orbit 5 5 680 680 0 ↔
          v (k, j) - applyWord 5 680 w 0 ∈ orbit 5 5 680 680 0
        (∀ w, w.length ≤ d → agree w) ∧ ∃ w, ¬ agree w := by
  obtain ⟨v, x, hi, h⟩ := (prefixes_iff (m := 5) (n := 5) (r := 680)
    (by decide) (by decide) le_rfl).mpr (by decide)
  refine ⟨v, x, hi, h, fun k δ hδ d ↦ ?_⟩
  have : Finite Letter := Finite.of_surjective (![.a, .aInv, .b, .bInv] : Fin 4 → Letter)
    (by intro l; cases l <;> decide)
  have := (List.finite_length_le Letter d).to_subtype
  obtain ⟨i, j, hp, hd, hy, z, ⟨g, hg, he⟩, -, -, hz⟩ :=
    finite_menu (by norm_num) hi h k hδ
      (fun w : {w : List Letter // w.length ≤ d} ↦ applyWord 5 680 w.val 0)
  obtain ⟨w, hw⟩ := CriticalRadius.exists_applyWord_eq hg
  refine ⟨i, j, hp, hd, fun a ha ↦ hy ⟨a, ha⟩, w, ?_⟩
  simpa only [hw, he] using hz

/-- Both pairs supply four copies at the same radius. Only the second
can also supply the larger count in this comparison. -/
theorem matched :
    (∃ u x, Realizes 3 6 4 680 u x) ∧ (∃ u x, Realizes 3 4 4 680 u x) ∧
      ∃ c : ℕ, 4 < c ∧ (¬∃ u x, Realizes 3 6 c 680 u x) ∧
        ∃ u x, Realizes 3 4 c 680 u x := by
  have hall := (all_copies_iff (m := 3) (n := 4) (r := 680) (by decide)
    (by decide) le_rfl).mpr (by decide)
  have := finite_GG (n₁ := 3) (n₂ := 6) (by decide) 680 680
  refine ⟨exists_realization (a := 1) (by decide) (by decide) (by decide) (by decide)
    (by norm_num), hall 4 (by decide), Nat.card (GG 3 6 680 680) + 5,
    by omega, ?_, hall _ (by omega)⟩
  rintro ⟨u, x, h⟩
  have := h.card_le
  omega

/-- A prescribed labelling can fail for every positive size. Assign zero
to the all-false row, preserving injectivity and shift membership. -/
theorem bad_labelling (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : 680 ≤ r) :
    ∃ x : (Fin 3 → Bool) → ℂ, Function.Injective x ∧ (∀ p, x p ∈ orbit m n r r 0) ∧
      ∀ c : ℕ, 0 < c → ¬ ∃ u, Realizes m n c r u x := by
  classical
  obtain ⟨_, y, hy⟩ := nine hm hn hr
  let p : Fin 3 → Bool := fun _ ↦ false
  refine ⟨Equiv.swap (y p) 0 ∘ y, (Equiv.swap _ _).injective.comp hy.shifts, ?_, ?_⟩
  · intro q
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs
    · exact mem_orbit_self ..
    · exact hy.shift_mem p
    · exact hy.shift_mem q
  rintro c hc ⟨u, h⟩
  let j : Addr c := (0, ⟨0, hc⟩)
  have ht := h.test p j
  rw [Function.comp_apply, Equiv.swap_apply_left, sub_zero] at ht
  exact Bool.false_ne_true (ht.mp (h.address_mem j))

#print axioms bad_labelling
#print axioms selected_loss
#print axioms exhaustive_iff
#print axioms finite_menu
#print axioms depth
#print axioms matched

end PhysicalSupportReview

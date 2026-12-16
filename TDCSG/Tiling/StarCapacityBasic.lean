/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.DistanceRecovery
public import TDCSG.Tiling.StarTableBasic

/-! # Singleton compressions on the star table -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance

namespace TDCSG.Tiling.StarCapacity

open StarTable

variable {d k : ℕ}

/-- All computational words with nonzero amplitude come from the star table. -/
def Supported (V : Fin k → (Fin (d + 1) → Bool) → ℂ) : Prop :=
  ∀ i w, V i w ≠ 0 → ∃ (t : Fin (d + 1)) (b : Bool), state t b = w

/-- Logical dimension realized by an orthonormal code correcting each known singleton loss. -/
def Achievable (d k : ℕ) : Prop :=
  ∃ V : Fin k → (Fin (d + 1) → Bool) → ℂ, IsCode V ∧ Supported V ∧ ∀ j, Recoverable V {j}

/-- Amplitudes on one two-word fiber, with the free bit indexing the rows. -/
def fiber (V : Fin k → (Fin (d + 1) → Bool) → ℂ) (t : Fin (d + 1)) : Matrix Bool (Fin k) ℂ :=
  fun b i ↦ V i (state t b)

variable {V : Fin k → (Fin (d + 1) → Bool) → ℂ}

private theorem Supported.sum_words (h : Supported V) (i : Fin k) (f : (Fin (d + 1) → Bool) → ℂ)
    (hf : ∀ w, V i w = 0 → f w = 0) :
    ∑ w, f w = ∑ t : Fin (d + 1), ∑ b : Bool, f (state t b) := by
  let g : Fin (d + 1) × Bool → (Fin (d + 1) → Bool) := fun p ↦ state p.1 p.2
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)),
    Finset.sum_image (fun _ _ _ _ he ↦ state_injective d he), Fintype.sum_prod_type]
  intro w _ hw
  apply hf
  by_contra hvi
  obtain ⟨t, b, rfl⟩ := h i w hvi
  exact hw (Finset.mem_image.mpr ⟨(t, b), Finset.mem_univ _, rfl⟩)

theorem Supported.overlap_eq (h : Supported V) (i j : Fin k) :
    overlap (V i) (V j) = ∑ t : Fin (d + 1), ∑ b : Bool,
      conj (fiber V t b i) * fiber V t b j := by
  unfold overlap
  exact h.sum_words i _ (by simp +contextual)

private theorem singleton_gram (V : Fin k → (Fin (d + 1) → Bool) → ℂ) (x : Fin (d + 1)) (a b : Bool)
    (i j : Fin k) :
    unitGram V {x} (fun _ ↦ a) (fun _ ↦ b) i j =
      ∑ w : Fin (d + 1) → Bool,
        if w x = a then conj (V i w) * V j (Function.update w x b) else 0 := by
  rw [← (Distance.split {x}).symm.sum_comp, Fintype.sum_prod_type]
  let e : ({x} : Finset (Fin (d + 1))) → Bool := fun _ ↦ a
  have hx : ∀ (f : ({x} : Finset (Fin (d + 1))) → Bool) r,
      (Distance.split {x}).symm (f, r) x = f ⟨x, by simp⟩ := by
    intro f r
    exact congrFun (congrArg Prod.fst ((Distance.split {x}).apply_symm_apply (f, r)))
      ⟨x, by simp⟩
  have he (f : ({x} : Finset (Fin (d + 1))) → Bool) :
      f ⟨x, by simp⟩ = a ↔ f = e := by
    refine ⟨fun hf ↦ funext fun l ↦ ?_, fun hf ↦ by rw [hf]⟩
    obtain rfl : l = ⟨x, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp l.property)
    exact hf
  have hu (r : {l : Fin (d + 1) // l ∉ ({x} : Finset (Fin (d + 1)))} → Bool) :
      Function.update ((Distance.split {x}).symm (e, r)) x b =
        (Distance.split {x}).symm ((fun _ ↦ b), r) := by
    apply (Distance.split {x}).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext l
      change Function.update ((Distance.split {x}).symm (e, r)) x b l.val = b
      rw [Finset.mem_singleton.mp l.property, Function.update_self]
    · funext l
      rw [show ((Distance.split {x}) (Function.update ((Distance.split {x}).symm (e, r)) x b)).2 l =
        Function.update ((Distance.split {x}).symm (e, r)) x b l.val from rfl,
        Function.update_of_ne (by simpa using l.property)]
      exact congrFun (congrArg Prod.snd ((Distance.split {x}).apply_symm_apply (e, r))) l
  simp only [hx, he, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Fintype.sum_ite_eq', hu, unitGram, overlap, branch, e]

private theorem Supported.gram_sum (h : Supported V) (x : Fin (d + 1)) (a b : Bool)
    (i j : Fin k) :
    unitGram V {x} (fun _ ↦ a) (fun _ ↦ b) i j =
      ∑ t : Fin (d + 1), ∑ c : Bool, if state t c x = a then
        conj (V i (state t c)) * V j (Function.update (state t c) x b) else 0 := by
  rw [singleton_gram, h.sum_words i _ (by simp +contextual)]

/-- The last site alone changes the free bit. -/
theorem Supported.gram_last (h : Supported V) (a b : Bool) (i j : Fin k) :
    unitGram V {Fin.last d} (fun _ ↦ a) (fun _ ↦ b) i j =
      ∑ t : Fin (d + 1), conj (fiber V t a i) * fiber V t b j := by
  have hu (t : Fin (d + 1)) (c : Bool) :
      Function.update (state t c) (Fin.last d) b = state t b := by
    funext x
    refine Fin.lastCases ?_ (fun l ↦ ?_) x
    · rw [Function.update_self, state_last]
    · rw [Function.update_of_ne (Fin.ne_of_lt l.castSucc_lt_last),
        state_castSucc, state_castSucc]
  rw [h.gram_sum]
  simp only [hu, state_last, Fintype.sum_ite_eq', fiber]

private theorem update_prefix (t : Fin (d + 1)) (x : Fin d) (c : Bool)
    (h : t = x.castSucc) :
    Function.update (state t c) x.castSucc true = state x.succ c := by
  subst t
  funext y
  refine Fin.lastCases ?_ (fun l ↦ ?_) y
  · rw [Function.update_of_ne (Fin.ne_of_gt x.castSucc_lt_last), state_last, state_last]
  by_cases he : l = x
  · subst l
    rw [Function.update_self, state_castSucc]
    simp
  rw [Function.update_of_ne (Fin.castSucc_injective _ |>.ne he), state_castSucc, state_castSucc]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  have := Fin.val_ne_of_ne he
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

private theorem updated_prefix_supported (t : Fin (d + 1)) (x : Fin d) (c : Bool)
    (ht : ¬ x.val < t.val) (u : Fin (d + 1)) (b : Bool)
    (he : state u b = Function.update (state t c) x.castSucc true) : t = x.castSucc := by
  have hu₀ := congrFun he x.castSucc
  rw [state_castSucc, Function.update_self, decide_eq_true_eq] at hu₀
  apply Fin.ext
  change t.val = x.val
  by_contra hn
  have ht' : t.val < x.val := by omega
  let y : Fin d := ⟨t.val, ht'.trans x.isLt⟩
  have hy : y.castSucc ≠ x.castSucc := fun e ↦
    (Nat.ne_of_lt ht') (congrArg Fin.val e)
  have htu : y.val < u.val := by dsimp [y]; omega
  have hy₀ := congrFun he y.castSucc
  rw [Function.update_of_ne hy, state_castSucc, state_castSucc, decide_eq_true htu,
    decide_eq_false (Nat.lt_irrefl t.val)] at hy₀
  contradiction

/-- Raising one prefix bit connects just the two neighboring fibers. -/
theorem Supported.gram_raise (h : Supported V) (x : Fin d) (i j : Fin k) :
    unitGram V {x.castSucc} (fun _ ↦ false) (fun _ ↦ true) i j =
      ∑ b : Bool, conj (fiber V x.castSucc b i) * fiber V x.succ b j := by
  rw [h.gram_sum]
  have he (t : Fin (d + 1)) (b : Bool) :
      (if state t b x.castSucc = false then
        conj (V i (state t b)) * V j (Function.update (state t b) x.castSucc true) else 0) =
      if t = x.castSucc then conj (fiber V x.castSucc b i) * fiber V x.succ b j else 0 := by
    by_cases ht : t = x.castSucc
    · subst t
      rw [update_prefix _ _ _ rfl]
      simp only [state_castSucc, Fin.val_castSucc, lt_self_iff_false, decide_false,
        ite_true, fiber]
    rw [ite_eq_right ht]
    simp only [state_castSucc, decide_eq_false_iff_not]
    by_cases hx : x.val < t.val
    · simp [hx]
    · simp only [hx, not_false_eq_true, ite_true]
      by_cases hv : V j (Function.update (state t b) x.castSucc true) = 0
      · simp [hv]
      obtain ⟨u, c, hu⟩ := h j _ hv
      exact (ht (updated_prefix_supported t x b hx u c hu)).elim
  simp_rw [he, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']

theorem Supported.gram_diagonal (h : Supported V) (x : Fin d) (a : Bool) (i j : Fin k) :
    unitGram V {x.castSucc} (fun _ ↦ a) (fun _ ↦ a) i j =
      ∑ t : Fin (d + 1), if decide (x.val < t.val) = a then
        ∑ b : Bool, conj (fiber V t b i) * fiber V t b j else 0 := by
  rw [h.gram_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [state_castSucc]
  by_cases ht : decide (x.val < t.val) = a
  · simp only [ht, ite_true, fiber]
    congr 1
    funext b
    rw [← ht, ← state_castSucc, Function.update_eq_self]
  · simp [ht]

/-- Differences of nested cylinder projections isolate each fiber. -/
theorem Supported.scalar_fiber (h : Supported V) (hc : IsCode V)
    (hd : ∀ x, Detects V {x}) (t : Fin (d + 1)) :
    Scalar fun i j ↦ ∑ b : Bool, conj (fiber V t b i) * fiber V t b j := by
  let tail (n : ℕ) (i j : Fin k) :=
    ∑ s : Fin (d + 1), if n ≤ s.val then ∑ b : Bool,
      conj (fiber V s b i) * fiber V s b j else 0
  have hs (n : ℕ) : Scalar (tail n) := by
    by_cases hn : n = 0
    · subst n
      exact ⟨1, fun i j ↦ by
        simp only [tail, Nat.zero_le, ite_true]
        rw [← h.overlap_eq]
        exact hc i j⟩
    by_cases hb : n ≤ d
    · let x : Fin d := ⟨n - 1, by omega⟩
      obtain ⟨z, hz⟩ := detects_iff.mp (hd x.castSucc) (fun _ ↦ true) (fun _ ↦ true)
      refine ⟨z, fun i j ↦ ?_⟩
      rw [← hz, h.gram_diagonal]
      simp only [tail, decide_eq_true_eq]
      congr 1
      funext s
      have : x.val < s.val ↔ n ≤ s.val := by dsimp [x]; omega
      simp only [this]
    · exact ⟨0, fun i j ↦ by simp [tail, show ∀ s : Fin (d + 1), ¬ n ≤ s.val by
          intro s
          have := s.isLt
          omega]⟩
  obtain ⟨a, ha⟩ := hs t.val
  obtain ⟨b, hb⟩ := hs (t.val + 1)
  refine ⟨a - b, fun i j ↦ ?_⟩
  have he : tail t.val i j - tail (t.val + 1) i j =
      ∑ b : Bool, conj (fiber V t b i) * fiber V t b j := by
    unfold tail
    rw [← Finset.sum_sub_distrib, ← Fintype.sum_ite_eq' t
      (fun s ↦ ∑ b : Bool, conj (fiber V s b i) * fiber V s b j)]
    congr 1
    funext s
    simp only [Fin.ext_iff]
    split_ifs <;> simp_all <;> omega
  exact he.symm.trans (by rw [ha, hb]; split <;> simp)

end TDCSG.Tiling.StarCapacity

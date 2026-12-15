/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MixedSpelling
public import TDCSG.CriticalRadius.ProjectionHeightBasic

/-!
# Short mixed spellings with prescribed signed totals

A prefix in execution order is a suffix of the list. Two equal prefix
frames can differ by only a common root of unity on the left disk.
A nonzero translation always retains a place on each disk to restore
the literal totals after deleting a loop.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.SpellingReduction

open Set Physics.SpinMask Walls.MixedSpelling

variable {m n : ℕ} {w u v : Word} {d : ℂ}

/-- Affine frames seen in execution order, including the two endpoints. -/
def frames (m n : ℕ) (w : Word) : Set (ℂ → ℂ) := point m n '' {u | u <:+ w}

theorem finite_frames (m n : ℕ) (w : Word) : (frames m n w).Finite :=
  (w.tails.finite_toSet.image (point m n)).subset (image_mono fun u h ↦ (List.mem_tails u w).mpr h)

theorem frames_cons (p : Block) :
    frames m n (p :: w) = insert (point m n (p :: w)) (frames m n w) := by
  simp [frames, List.suffix_cons_iff, Set.ofPred_or]

theorem frames_mono (h : u <:+ w) : frames m n u ⊆ frames m n w :=
  image_mono fun _ hu ↦ List.IsSuffix.trans hu h

/-- One spelling uses only frames of the original, with the same endpoint,
literal sums and at least the original active domain at every radius. -/
structure Reduces (m n : ℕ) (w v : Word) : Prop where
  map_eq : point m n v = point m n w
  sums : turns v = turns w
  active : ∀ r z, Active m n r w z → Active m n r v z
  subset : frames m n v ⊆ frames m n w

theorem Reduces.refl (m n : ℕ) (w : Word) : Reduces m n w w :=
  ⟨rfl, rfl, fun _ _ ↦ id, Subset.rfl⟩

theorem Reduces.trans (h : Reduces m n w u) (k : Reduces m n u v) : Reduces m n w v :=
  ⟨k.map_eq.trans h.map_eq, k.sums.trans h.sums,
    fun r z hw ↦ k.active r z (h.active r z hw), k.subset.trans h.subset⟩

open Family Matrix in
/-- On every active input, the actual lifted permutation agrees on the entire spin fibre. -/
theorem Reduces.spin (h : Reduces m n w v) {r : ℝ} (hr : 0 < r)
    {p : ℂ} (hw : Active m n r w p) (ψ : SpinFiber) :
    (eval m n r v).2 (p, ψ) = (eval m n r w).2 (p, ψ) := by
  have he : frame p (affineFrame (-p) *ᵥ ψ) = (p, ψ) := by
    have hid : affineFrame p * affineFrame (-p) = 1 := by simp [affineFrame, one_fin_two]
    rw [frame, mulVec_mulVec, hid, one_mulVec]
  rw [← he, (h.active r p hw).eval_frame hr le_rfl, hw.eval_frame hr le_rfl,
    h.map_eq, h.sums]

/-- A nonzero translation has to move both centres. -/
theorem uses_both (hd : d ≠ 0) (hw : ∀ z, point m n w z = z + d) (b : Bool) :
    ∃ k, (b, k) ∈ w := by
  by_contra! he
  have fixed : point m n w (center (!b)) = center (!b) := by
    clear hw
    induction w with
    | nil => rfl
    | cons p u ih =>
      obtain ⟨a, k⟩ := p
      have e : a = !b := by
        have h : b ≠ a := fun h ↦ he k (by simp [h])
        cases a <;> cases b <;> simp_all
      rw [point, ih (fun j hj ↦ he j (List.mem_cons_of_mem _ hj)), e]
      simp [rot]
  rw [hw] at fixed
  exact hd (add_eq_left.mp fixed)

theorem root_eq_iff (hm : m ≠ 0) (i j : ℤ) :
    root m ^ i = root m ^ j ↔ (m : ℤ) ∣ i - j := by
  have hr : IsPrimitiveRoot (root m) m := isPrimitiveRoot_factor hm
  rw [← hr.zpow_eq_one_iff_dvd, zpow_sub₀ (root_ne _),
    div_eq_one_iff_eq (zpow_ne_zero _ (root_ne _))]

private theorem adjust (hm : m ≠ 0) (hn : n ≠ 0) (b : Bool)
    (hb : ∃ k, (b, k) ∈ w) {e : ℤ} (he : (order m n b : ℤ) ∣ e) :
    ∃ v : Word, v.length = w.length ∧
      (∀ a, turns v a = (if b = a then e else 0) + turns w a) ∧
      point m n v = point m n w ∧ frames m n v = frames m n w ∧
      ∀ r z, Active m n r v z ↔ Active m n r w z := by
  induction w with
  | nil => simp at hb
  | cons p w ih =>
    obtain ⟨a, k⟩ := p
    by_cases h : b = a
    · subst a
      have ho : order m n b ≠ 0 := by cases b <;> assumption
      have hr := (root_eq_iff ho (e + k) k).mpr (by simpa using he)
      have hp : point m n ((b, e + k) :: w) = point m n ((b, k) :: w) := by
        funext z
        simp only [point, rot, hr]
      refine ⟨(b, e + k) :: w, rfl, fun c ↦ ?_, hp, ?_, fun r z ↦ Iff.rfl⟩
      · by_cases hc : b = c <;> simp [turns, hc, add_assoc]
      · rw [frames_cons, frames_cons (w := w) (b, k), hp]
    · obtain ⟨j, hj⟩ := hb
      obtain ⟨v, hl, ht, hp, hf, ha⟩ := ih ⟨j, by simpa [h] using hj⟩
      have hp' : point m n ((a, k) :: v) = point m n ((a, k) :: w) := by
        funext z
        rw [point, point, hp]
      refine ⟨(a, k) :: v, by simp [hl], fun c ↦ ?_, hp', ?_, fun r z ↦ ?_⟩
      · rw [turns, turns, ht, add_left_comm]
      · rw [frames_cons, frames_cons (w := w), hp', hf]
      · rw [Active, Active, ha, hp]

/-- Add full turns at one occurrence of each disk. Even a block whose new
exponent is zero retains its test. -/
theorem rebalance (hm : m ≠ 0) (hn : n ≠ 0) (hd : d ≠ 0)
    (hw : ∀ z, point m n w z = z + d) (t : Bool → ℤ)
    (ht : ∀ b, (order m n b : ℤ) ∣ t b - turns w b) :
    ∃ v : Word, v.length = w.length ∧ turns v = t ∧
      point m n v = point m n w ∧ frames m n v = frames m n w ∧
      ∀ r z, Active m n r v z ↔ Active m n r w z := by
  obtain ⟨u, hu, tu, pu, fu, au⟩ := adjust hm hn false (uses_both hd hw false) (ht false)
  have eu (z) : point m n u z = z + d := by rw [pu, hw]
  obtain ⟨v, hv, tv, pv, fv, av⟩ := adjust hm hn true (uses_both hd eu true) (ht true)
  refine ⟨v, hv.trans hu, ?_, pv.trans pu, fv.trans fu, fun r z ↦ (av r z).trans (au r z)⟩
  funext b
  cases b <;> simp [tv, tu]

/-- The two residue factors multiply to the linear part. -/
theorem slope (m n : ℕ) (w : Word) (z : ℂ) :
    point m n w z - point m n w 0 =
      (root m ^ turns w false * root n ^ turns w true) * z := by
  have sq (j : ℕ) (k : ℤ) : (halfPhase j ^ k) ^ 2 = root j ^ k := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, halfPhase_sq]
  rw [point_sub, character, mul_pow, sq, sq, sub_zero]

theorem residue_ratio (h : point m n u = point m n v) :
    root m ^ turns u false / root m ^ turns v false =
      root n ^ turns v true / root n ^ turns u true := by
  rw [div_eq_div_iff (zpow_ne_zero _ (root_ne _)) (zpow_ne_zero _ (root_ne _)), mul_comm
    (root n ^ turns v true)]
  have e := slope m n u 1
  rw [h, slope, mul_one, mul_one] at e
  exact e.symm

/-- At a fixed affine frame the left residues differ by a common root of unity. -/
theorem ratio_gcd (hm : m ≠ 0) (hn : n ≠ 0) (h : point m n u = point m n v) :
    (root m ^ turns u false / root m ^ turns v false) ^ m.gcd n = 1 := by
  have powers (j : ℕ) (hj : j ≠ 0) (k : ℤ) : (root j ^ k) ^ j = 1 := by
    have hr : IsPrimitiveRoot (root j) j := isPrimitiveRoot_factor hj
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hr.pow_eq_one, one_zpow]
  rw [pow_gcd_eq_one]
  constructor
  · rw [div_pow, powers _ hm, powers _ hm, one_div, inv_one]
  · rw [residue_ratio h, div_pow, powers _ hn, powers _ hn, one_div, inv_one]

/-- For equal affine frames the left residue determines the right residue. -/
theorem both_residues (hm : m ≠ 0) (hn : n ≠ 0) (h : point m n u = point m n v)
    (he : (m : ℤ) ∣ turns u false - turns v false) :
    ∀ b, (order m n b : ℤ) ∣ turns u b - turns v b := by
  rintro (_ | _)
  · exact he
  apply (root_eq_iff hn _ _).mp
  have hr := residue_ratio h
  rw [(root_eq_iff hm _ _).mpr he, div_self (zpow_ne_zero _ (root_ne _))] at hr
  exact ((div_eq_one_iff_eq (zpow_ne_zero _ (root_ne _))).mp hr.symm).symm

/-- Coprime orders need no residue memory beyond the affine frame. -/
theorem coprime_residues (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n)
    (h : point m n u = point m n v) :
    ∀ b, (order m n b : ℤ) ∣ turns u b - turns v b := by
  have hr := ratio_gcd hm hn h
  rw [hc.gcd_eq_one, pow_one, div_eq_one_iff_eq (zpow_ne_zero _ (root_ne _))] at hr
  exact both_residues hm hn h ((root_eq_iff hm _ _).mp hr)

private theorem splice (p : Word) (h : u <:+ v) (e : point m n u = point m n v) :
    point m n (p ++ u) = point m n (p ++ v) ∧
    frames m n (p ++ u) ⊆ frames m n (p ++ v) ∧
    ∀ r z, Active m n r (p ++ v) z → Active m n r (p ++ u) z := by
  have eq (q : Word) : point m n (q ++ u) = point m n (q ++ v) := by
    funext z
    rw [point_append, point_append, e]
  refine ⟨eq p, ?_⟩
  induction p with
  | nil =>
    refine ⟨frames_mono h, fun r z hv ↦ ?_⟩
    obtain ⟨q, rfl⟩ := h
    change Active m n r (q ++ u) z at hv
    clear eq e
    induction q with
    | nil => exact hv
    | cons p q ih =>
      obtain ⟨a, k⟩ := p
      exact ih hv.1
  | cons b p ih =>
    obtain ⟨a, k⟩ := b
    constructor
    · rw [List.cons_append, List.cons_append, frames_cons, frames_cons (w := p ++ v)]
      have e' : point m n ((a, k) :: (p ++ u)) = point m n ((a, k) :: (p ++ v)) :=
        eq ((a, k) :: p)
      rw [e']
      exact insert_subset_insert ih.1
    · intro r z hv
      rw [List.cons_append, Active] at hv ⊢
      exact ⟨ih.2 r z hv.1, by rw [eq p]; exact hv.2⟩

/-- Delete a loop in execution order and restore the original literal totals. -/
theorem erase (hm : m ≠ 0) (hn : n ≠ 0) (hd : d ≠ 0)
    (hw : ∀ z, point m n w z = z + d) (hv : v <:+ w) (hu : u <:+ v)
    (he : point m n u = point m n v) (ht : (m : ℤ) ∣ turns v false - turns u false) :
    ∃ y, Reduces m n w y ∧ y.length + v.length = w.length + u.length := by
  obtain ⟨p, rfl⟩ := hv
  obtain ⟨ep, fp, ap⟩ := splice p hu he
  have h (z) : point m n (p ++ u) z = z + d := by rw [ep, hw]
  have hs (b) : (order m n b : ℤ) ∣ turns (p ++ v) b - turns (p ++ u) b := by
    rw [turns_append, turns_append, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
    exact both_residues hm hn he.symm ht b
  obtain ⟨y, ey, ty, py, fy, ay⟩ := rebalance hm hn hd h _ hs
  refine ⟨y, ⟨py.trans ep, ty, fun r z hz ↦ (ay r z).mpr (ap r z hz), fy.subset.trans fp⟩, ?_⟩
  rw [ey, List.length_append, List.length_append, add_right_comm]

/-- Minimize block length subject to retaining the signed totals, affine
map and all previous placements, using only the original frames. -/
def Shortest (m n : ℕ) (w : Word) : Prop :=
  ∀ v, Reduces m n w v → w.length ≤ v.length

theorem exists_shortest (m n : ℕ) (w : Word) :
    ∃ v, Reduces m n w v ∧ v.length ≤ w.length ∧ Shortest m n v := by
  classical
  have ex : ∃ k, ∃ v : Word, Reduces m n w v ∧ v.length = k :=
    ⟨_, w, Reduces.refl _ _ _, rfl⟩
  obtain ⟨v, hv, hl⟩ := Nat.find_spec ex
  exact ⟨v, hv, hl.le.trans (Nat.find_min' ex ⟨w, Reduces.refl _ _ _, rfl⟩),
    fun y hy ↦ hl.le.trans (Nat.find_min' ex ⟨y, hv.trans hy, rfl⟩)⟩

/-- Suffixes of a shortest spelling cannot repeat the same frame and residue. -/
theorem Shortest.simple (hs : Shortest m n w) (hm : m ≠ 0) (hn : n ≠ 0)
    (hd : d ≠ 0) (hw : ∀ z, point m n w z = z + d)
    (hu : u <:+ w) (hv : v <:+ w) (he : point m n u = point m n v)
    (ht : root m ^ turns u false = root m ^ turns v false) : u = v := by
  rcases List.suffix_or_suffix_of_suffix hu hv with h | h
  · obtain ⟨y, hy, hl⟩ := erase hm hn hd hw hv h he ((root_eq_iff hm _ _).mp ht.symm)
    have := hs y hy
    exact h.eq_of_length (le_antisymm h.length_le (by omega))
  · obtain ⟨y, hy, hl⟩ := erase hm hn hd hw hu h he.symm ((root_eq_iff hm _ _).mp ht)
    have := hs y hy
    exact (h.eq_of_length (le_antisymm h.length_le (by omega))).symm

/-- Count possible residue factors relative to one representative of each frame. -/
theorem Shortest.length_lt_of_order (hs : Shortest m n w) (hm : m ≠ 0) (hn : n ≠ 0)
    (hd : d ≠ 0) (hw : ∀ z, point m n w z = z + d)
    {k : ℕ} (hk : k ≠ 0)
    (he : ∀ {u v : Word}, point m n u = point m n v →
      (root m ^ turns u false / root m ^ turns v false) ^ k = 1) :
    w.length < (frames m n w).ncard * k := by
  classical
  let : Fintype (frames m n w) := (finite_frames m n w).fintype
  let : NeZero k := ⟨hk⟩
  let U := Fin (w.length + 1)
  let s (i : U) := w.drop i
  let f (i : U) : frames m n w := ⟨point m n (s i), s i, List.drop_suffix _ _, rfl⟩
  have reps (g : frames m n w) : ∃ v, point m n v = g.val := by
    obtain ⟨v, _, e⟩ := g.property
    exact ⟨v, e⟩
  choose t ht using reps
  let a (u : Word) := root m ^ turns u false
  have code (i : U) : ∃ j : Fin k, Letter.factor k .a ^ (j : ℕ) = a (s i) / a (t (f i)) := by
    obtain ⟨j, hj, e⟩ := (isPrimitiveRoot_factor hk).eq_pow_of_pow_eq_one
      (he (show point m n (s i) = point m n (t (f i)) from (ht (f i)).symm))
    exact ⟨⟨j, hj⟩, e⟩
  choose c hc using code
  have hi : Function.Injective (fun i ↦ (f i, c i)) := by
    intro i j h
    obtain ⟨hf, he⟩ := Prod.mk.inj h
    have eq := hc i
    rw [he, hc j, hf] at eq
    have hs' : s j = s i := hs.simple hm hn hd hw (List.drop_suffix _ _) (List.drop_suffix _ _)
      (congrArg Subtype.val hf.symm) ((div_left_inj₀ (zpow_ne_zero _ (root_ne _))).mp eq)
    have hlen := congrArg List.length hs'
    simp only [s, List.length_drop] at hlen
    exact Fin.ext (by omega)
  have bound := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod, Set.fintypeCard_eq_ncard, Fintype.card_fin, Fintype.card_fin] at bound
  exact bound

/-- A shortest spelling uses at most the gcd many suffixes per frame. -/
theorem Shortest.length_lt (hs : Shortest m n w) (hm : m ≠ 0) (hn : n ≠ 0)
    (hd : d ≠ 0) (hw : ∀ z, point m n w z = z + d) :
    w.length < (frames m n w).ncard * m.gcd n :=
  hs.length_lt_of_order hm hn hd hw (Nat.gcd_ne_zero_left hm) (ratio_gcd hm hn)

/-- Simultaneous compression for all active inputs and radii. -/
theorem reduce (hm : m ≠ 0) (hn : n ≠ 0) (hd : d ≠ 0) (hw : ∀ z, point m n w z = z + d) :
    ∃ v, Reduces m n w v ∧ v.length ≤ w.length ∧ Shortest m n v ∧
      v.length < (frames m n w).ncard * m.gcd n := by
  obtain ⟨v, hv, hl, hs⟩ := exists_shortest m n w
  exact ⟨v, hv, hl, hs, (hs.length_lt hm hn hd (by rw [hv.map_eq]; exact hw)).trans_le
    (Nat.mul_le_mul_right _ (ncard_le_ncard hv.subset (finite_frames _ _ _)))⟩

end TDCSG.CriticalRadius.Sturmian.SpellingReduction

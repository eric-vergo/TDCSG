/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CutDiscrepancyWalk
public import TDCSG.Walls.AdaptiveRow

/-! # Double occurrence words of maximal fivefold sensor tables -/

@[expose] public noncomputable section

open Set Metric
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis

namespace TDCSG.Walls.SwitchTable

open AdaptiveRow

variable {m : ℕ} {r : ℝ} {E : Set ℂ} {T : Fin (2 * m) → Word m}

/-- A fixed mask complements the designated columns on every packet. -/
def Installed (r : ℝ) (E : Set ℂ) (u : Fin m → ℂ) (v : Word m)
    (T : Fin (2 * m) → Word m) : Prop :=
  (∀ j, u j ∉ E) ∧ ∀ i, ∀ z ∈ closedBall (seed i) (width r (2 * m)),
    ∀ j, u j ∈ sample z 0 r ↔ v j ≠ T i j

/-- Cyclic successor, including the edge out of the final row. -/
def next (i : Fin (2 * m)) : Fin (2 * m) :=
  if h : i.val + 1 < 2 * m then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

/-- The index of each directed switch, labelled by the departing bit. -/
def Directed (T : Fin (2 * m) → Word m) (e : Fin m × Bool ≃ Fin (2 * m)) : Prop :=
  ∀ i j b, e (j, b) = i ↔ T i j = b ∧ T i j ≠ T (next i) j

private theorem next_val (i : Fin (2 * m)) :
    (next i).val = i.val + 1 ∨ ((next i).val = 0 ∧ i.val + 1 = 2 * m) := by
  unfold next
  split <;> simp
  omega

variable {e : Fin m × Bool ≃ Fin (2 * m)}

private theorem bit_eq (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) {i k : ℕ}
    (hik : i ≤ k) (j : Fin m) :
    walk e v i j = walk e v k j ↔
      ((e (j, false)).val ∈ Ico i k ↔ (e (j, true)).val ∈ Ico i k) := by
  simp only [walk, mem_Ico]
  cases v j <;> simp <;> grind

/-- Equal rows delimit a block of switches containing both occurrences or neither
of each letter. This tests for repeated rows independently of the starting word. -/
theorem collision_iff (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) {i k : ℕ}
    (hik : i ≤ k) :
    walk e v i = walk e v k ↔ ∀ j,
      ((e (j, false)).val ∈ Ico i k ↔ (e (j, true)).val ∈ Ico i k) := by
  rw [funext_iff]
  exact forall_congr' (bit_eq e v hik)

/-- Each cyclic edge flips exactly its assigned coordinate, including the wrap. -/
theorem walk_change_iff (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) (i : Fin (2 * m))
    (j : Fin m) :
    walk e v i.val j ≠ walk e v (next i).val j ↔ ∃ b, e (j, b) = i := by
  have h : walk e v (next i).val = walk e v (i.val + 1) := by
    rcases next_val i with h | ⟨h, h'⟩
    · rw [h]
    · rw [h, h', collision_iff e v (Nat.zero_le _)]
      simp
  rw [h, Ne, bit_eq e v (Nat.le_succ _)]
  have hs (x : Fin (2 * m)) : x.val ∈ Ico i.val (i.val + 1) ↔ x = i := by
    rw [mem_Ico]
    omega
  have hn : e (j, false) ≠ e (j, true) := e.injective.ne (by simp)
  rw [hs, hs, Bool.exists_bool]
  grind

theorem Directed.change_iff (h : Directed T e) (i : Fin (2 * m)) (j : Fin m) :
    T i j ≠ T (next i) j ↔ ∃ b, e (j, b) = i :=
  ⟨fun hn ↦ ⟨_, (h i j _).mpr ⟨rfl, hn⟩⟩, fun ⟨b, hb⟩ ↦ ((h i j b).mp hb).2⟩

/-- The two directed switches at each coordinate together exhaust the edges. -/
theorem Directed.unique_change (h : Directed T e) (i : Fin (2 * m)) :
    ∃! j, T i j ≠ T (next i) j := by
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective i
  refine ⟨j, (h.change_iff _ _).mpr ⟨b, rfl⟩, fun k hk ↦ ?_⟩
  obtain ⟨c, hc⟩ := (h.change_iff _ _).mp hk
  exact congrArg Prod.fst (e.injective hc)

private theorem bit_ext (v a b : Bool) : (v ≠ a ↔ v ≠ b) ↔ a = b := by
  cases v <;> cases a <;> cases b <;> decide

/-- Reading the switches from row zero reconstructs the entire table. -/
theorem Directed.eq_walk (h : Directed T e) (hm : 0 < m) (i : Fin (2 * m)) :
    T i = walk e (T ⟨0, by omega⟩) i.val := by
  let v := T ⟨0, by omega⟩
  suffices ∀ k (hk : k < 2 * m), T ⟨k, hk⟩ = walk e v k from this i.val i.isLt
  intro k
  induction k with
  | zero => intro hk; funext j; simp [walk, v]
  | succ k ih =>
    intro hk
    let p : Fin (2 * m) := ⟨k, by omega⟩
    have hn : next p = ⟨k + 1, hk⟩ := by simp [next, p, hk]
    funext j
    have hb := (h.change_iff p j).trans (walk_change_iff e v p j).symm
    rw [hn, show T p = walk e v k from ih p.isLt] at hb
    change (_ ≠ _ ↔ walk e v k j ≠ walk e v (k + 1) j) at hb
    exact (bit_ext _ _ _).mp hb

private theorem unique_edge (hr : necklaceRadius 5 ≤ r)
    {x : Fin (2 * m) → ℝ} (hx : Monotone x) (hspan : ∀ i j, x i - x j < 2)
    (u : Fin m → ℂ) (v : Word m) (ht : ∀ i j, u j ∈ row r (x i) ↔ v j ≠ T i j)
    {i k : Fin (2 * m)} {j : Fin m} (hi : T i j ≠ T (next i) j)
    (hk : T k j ≠ T (next k) j) (he : T i j = T k j) : i = k := by
  have hchange (a : Fin (2 * m)) (ha : T a j ≠ T (next a) j) :
      ¬ (u j ∈ row r (x a) ↔ u j ∈ row r (x (next a))) := by
    rwa [ht, ht, bit_ext]
  have hl (a b : Fin (2 * m)) (hab : a < b) (ha : T a j ≠ T (next a) j)
      (hb : T b j ≠ T (next b) j) (heq : T a j = T b j) : False := by
    have he' : u j ∈ row r (x a) ↔ u j ∈ row r (x b) := by rw [ht, ht, heq]
    have ha' := hchange a ha
    have hb' := hchange b hb
    have := next_val a
    have h₁ := hx (show a ≤ next a by omega)
    have h₂ := hx (show next a ≤ b by omega)
    rcases next_val b with h | ⟨h, -⟩
    · apply AdaptiveReadout.not_four_alternating hr (u j) h₁ h₂
        (hx (show b ≤ next b by omega)) (hspan _ _)
      tauto
    · apply AdaptiveReadout.not_four_alternating hr (u j)
        (hx (show next b ≤ a by omega)) h₁ h₂ (hspan _ _)
      tauto
  rcases lt_trichotomy i k with h | h | h
  · exact (hl i k h hi hk he).elim
  · exact h
  · exact (hl k i h hk hi he.symm).elim

/-- At equality in the site bound, every edge uses one directed switch.
The argument needs separation only at the ordered offsets. -/
theorem switches (hr : necklaceRadius 5 ≤ r)
    {x : Fin (2 * m) → ℝ} (hx : Monotone x) (hspan : ∀ i j, x i - x j < 2)
    (u : Fin m → ℂ) (v : Word m) (ht : ∀ i j, u j ∈ row r (x i) ↔ v j ≠ T i j)
    (hi : Function.Injective T) : ∃! e, Directed T e := by
  have hchange (i : Fin (2 * m)) : ∃ j, T i j ≠ T (next i) j := by
    by_contra! hall
    have := hi (funext hall)
    have := next_val i
    omega
  choose g hg using hchange
  let key (i : Fin (2 * m)) := (g i, T i (g i))
  have hinj : Function.Injective key := by
    intro i k he
    have hj : g i = g k := congrArg Prod.fst he
    have hb : T i (g i) = T k (g k) := congrArg Prod.snd he
    have h := hg i
    rw [hj] at h hb
    exact unique_edge hr hx hspan u v ht h (hg k) hb
  let f := Equiv.ofBijective key
    ((Fintype.bijective_iff_injective_and_card key).mpr ⟨hinj, by simp [Nat.mul_comm]⟩)
  have hkey (i : Fin (2 * m)) (j : Fin m) (b : Bool) (he : f.symm (j, b) = i) :
      T i j = b ∧ T i j ≠ T (next i) j := by
    have hf : (j, b) = (g i, T i (g i)) := f.symm_apply_eq.mp he
    cases hf
    exact ⟨rfl, hg i⟩
  have hd : Directed T f.symm := by
    refine fun i j b ↦ ⟨hkey i j b, fun ⟨hb, hc⟩ ↦ ?_⟩
    obtain ⟨he, hs⟩ := hkey _ j b rfl
    exact unique_edge hr hx hspan u v ht hs hc (he.trans hb.symm)
  refine ⟨f.symm, hd, fun e he ↦ ?_⟩
  apply Equiv.ext
  rintro ⟨j, b⟩
  exact ((hd _ j b).mpr ((he _ j b).mp rfl)).symm

/-- Separation at the packet centers alone determines a unique directed switch order. -/
theorem center_switches (hr : necklaceRadius 5 ≤ r)
    (u : Fin m → ℂ) (v : Word m) (ht : ∀ i j, u j ∈ sample (seed i) 0 r ↔ v j ≠ T i j)
    (hi : Function.Injective T) : ∃! e, Directed T e := by
  let x (i : Fin (2 * m)) := 2 * (i.val : ℝ) * step (2 * m)
  have hx : Monotone x := fun _ _ h ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) (step_pos _).le
  have hspan (i j) : x i - x j < 2 := by
    unfold x
    linarith [(offset_bounds i).2, (offset_bounds j).1, step_pos (2 * m)]
  refine switches hr hx hspan u v ?_ hi
  intro i j
  have he := ht i j
  have hv := valid_seed hr i (mem_closedBall_self (width_pos hr _).le)
  rw [sample_eq_row (criticalRadius_five_lt_necklaceRadius.trans_le hr) hv] at he
  simpa [seed, x] using he

/-- Even when the walk revisits a row, the sites recording it must be distinct. -/
theorem Installed.injective {u : Fin m → ℂ} {v : Word m}
    (h : Installed r E u v (fun i ↦ walk e v i.val)) (hr : necklaceRadius 5 ≤ r) :
    Function.Injective u := by
  intro j k he
  have same (i : Fin (2 * m)) : (v j ≠ walk e v i.val j) ↔ (v k ≠ walk e v i.val k) := by
    have ht := h.2 i _ (mem_closedBall_self (width_pos hr _).le)
    rw [← ht j, ← ht k, he]
  let i := e (j, false)
  have hc := (walk_change_iff e v i j).mpr ⟨false, rfl⟩
  rw [Ne, ← bit_ext (v j), same i, same (next i), bit_ext] at hc
  obtain ⟨b, hb⟩ := (walk_change_iff e v i k).mp hc
  exact congrArg Prod.fst (e.injective hb.symm)

/-- After removing one common erasure, install the whole walk using its initial
word as the complement mask. Each bit is stable on each closed seed packet. -/
theorem install (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E)
    (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    ∃ a : Fin m → Label, (∀ j, weight (a j) = 0) ∧ Function.Injective (internal ∘ a) ∧
      Installed r E (internal ∘ a) v (fun i ↦ walk e v i.val) := by
  let f (j : Fin m) (b : Bool) := (e (j, b)).val
  choose a ha hs ht using fun j ↦ interval_test hr (2 * m) hE
    (min (f j false) (f j true) + 1) (max (f j false) (f j true) + 1) (by omega)
  have h : Installed r E (internal ∘ a) v (fun i ↦ walk e v i.val) := by
    refine ⟨hs, fun i z hz j ↦ ?_⟩
    rw [Function.comp_apply, ht j i z hz]
    simp only [f, walk]
    cases v j <;> simp <;> grind
  exact ⟨a, ha, h.injective hr, h⟩

/-- Classification at the sharp site budget, up to a fixed complement per column.
The order of rows is fixed and all sites must survive the same disclosed erasure. -/
theorem installed_iff (hr : necklaceRadius 5 ≤ r) (hm : 0 < m)
    (hE : ¬ RelativelyDense E) (hi : Function.Injective T) :
    (∃ u v, Installed r E u v T) ↔
      ∃ (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m), ∀ i, T i = walk e v i.val := by
  constructor
  · rintro ⟨u, v, h⟩
    obtain ⟨e, he, -⟩ := center_switches hr u v
      (fun i ↦ h.2 i _ (mem_closedBall_self (width_pos hr _).le)) hi
    exact ⟨e, _, he.eq_walk hm⟩
  · rintro ⟨e, v, h⟩
    obtain ⟨a, -, -, ha⟩ := install hr hE e v
    rw [show T = fun i ↦ walk e v i.val from funext h]
    exact ⟨_, _, ha⟩

variable {u : Fin m → ℂ} {v : Word m} {z w : ℂ}

/-- After installation retain any subset of the sensors. Equality of the two
physical records means that no retained letter occurs just once in the block. -/
theorem Installed.collision_iff (h : Installed r E u v (fun i ↦ walk e v i.val))
    (S : Set (Fin m)) {i k : Fin (2 * m)} (hik : i ≤ k)
    (hz : z ∈ closedBall (seed i) (width r (2 * m)))
    (hw : w ∈ closedBall (seed k) (width r (2 * m))) :
    (∀ j ∈ S, u j ∈ sample z 0 r ↔ u j ∈ sample w 0 r) ↔ ∀ j ∈ S,
      ((e (j, false)).val ∈ Ico i.val k.val ↔ (e (j, true)).val ∈ Ico i.val k.val) := by
  simp only [h.2 i z hz, h.2 k w hw, bit_ext, bit_eq e v (show i.val ≤ k.val from hik)]

/-- Losing one installed site collapses exactly its two edges among adjacent
packets. Other collisions may involve nonadjacent packets. -/
theorem Installed.adjacent_iff (h : Installed r E u v (fun i ↦ walk e v i.val))
    {i : Fin (2 * m)} (j : Fin m)
    (hz : z ∈ closedBall (seed i) (width r (2 * m)))
    (hw : w ∈ closedBall (seed (next i)) (width r (2 * m))) :
    (∀ k, k ≠ j → (u k ∈ sample z 0 r ↔ u k ∈ sample w 0 r)) ↔ ∃ b, e (j, b) = i := by
  simp only [h.2 i z hz, h.2 (next i) w hw, bit_ext]
  constructor
  · intro he
    obtain ⟨⟨k, b⟩, rfl⟩ := e.surjective i
    by_cases hk : k = j
    · exact ⟨b, by rw [hk]⟩
    · exact ((walk_change_iff e v _ k).mpr ⟨b, rfl⟩ (he k hk)).elim
  · rintro ⟨b, rfl⟩ k hk
    by_contra hn
    obtain ⟨c, hc⟩ := (walk_change_iff e v _ k).mp hn
    exact hk (congrArg Prod.fst (e.injective hc))

end TDCSG.Walls.SwitchTable

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.AdaptiveRowGeometry

/-! # Exact query costs for registered fivefold rows -/

@[expose] public noncomputable section

open Set Metric Filter
open scoped Topology
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel

namespace TDCSG.Walls.AdaptiveRow

/-- A binary decision tree with surviving sites at the nodes and guesses at the leaves. -/
inductive Tree (E : Set ℂ) : ℕ → Type
  | leaf (guess : ℕ) : Tree E 0
  | node {d : ℕ} (site : ℂ) (outside : site ∉ E) (yes no : Tree E d) : Tree E (d + 1)

variable {n m d : ℕ} {r δ : ℝ} {E : Set ℂ}

open Classical in
/-- Only the answer at the current address selects the next node. -/
def Tree.run : {d : ℕ} → Tree E d → Set ℂ → ℕ
  | _, .leaf k, _ => k
  | _, .node u _ yes no, S => if u ∈ S then yes.run S else no.run S

/-- Identify the packet of an unknown seed by an adaptive sequence of bits. -/
def Adaptive (r : ℝ) (n : ℕ) (δ : ℝ) (E : Set ℂ) (d : ℕ) : Prop :=
  ∃ t : Tree E d, ∀ i : Fin n, ∀ z ∈ closedBall (seed i) δ, t.run (sample z 0 r) = i.val

/-- Identify the same packet by a single list of addresses and a fixed decoder. -/
def Fixed (r : ℝ) (n : ℕ) (δ : ℝ) (E : Set ℂ) (m : ℕ) : Prop :=
  ∃ u : Fin m → ℂ, (∀ j, u j ∉ E) ∧ ∃ decode : (Fin m → Prop) → ℕ,
    ∀ i : Fin n, ∀ z ∈ closedBall (seed i) δ, decode (fun j ↦ u j ∈ sample z 0 r) = i.val

private theorem Tree.outputs (t : Tree E d) :
    ∃ s : Finset ℕ, s.card ≤ 2 ^ d ∧ ∀ S, t.run S ∈ s := by
  induction t with
  | leaf k => exact ⟨{k}, by simp, fun S ↦ by simp [run]⟩
  | @node d u _ yes no ihy ihn =>
    obtain ⟨s, hs, hy⟩ := ihy
    obtain ⟨t, ht, hn⟩ := ihn
    refine ⟨s ∪ t, (Finset.card_union_le ..).trans ?_, fun S ↦ ?_⟩
    · rw [pow_succ]
      omega
    · rw [run, Finset.mem_union]
      split
      · exact .inl (hy S)
      · exact .inr (hn S)

/-- The leaf count already limits identification of packet centers alone. -/
theorem Adaptive.card_le (h : Adaptive r n δ E d) (hδ : 0 ≤ δ) : n ≤ 2 ^ d := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs, h⟩ := t.outputs
  suffices Finset.range n ⊆ s from (Finset.card_range n).symm.le.trans
    ((Finset.card_le_card this).trans hs)
  intro k hk
  let i : Fin n := ⟨k, Finset.mem_range.mp hk⟩
  have hmem := h (sample (seed i) 0 r)
  rwa [ht i _ (mem_closedBall_self hδ)] at hmem


/-- Closing the ordered list into a cycle saves one more change. A site cannot
be charged twice with the same direction of change, even across the wrap. -/
theorem card_le_of_separated (hr : necklaceRadius 5 ≤ r) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : Monotone x) (hspan : ∀ i j, x i - x j < 2)
    (u : Fin m → ℂ) (hsep : Function.Injective (fun i ↦ fun l ↦ u l ∈ row r (x i))) :
    n ≤ 2 * m := by
  classical
  let next (i : Fin n) : Fin n :=
    if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩
  have hnext (i : Fin n) : (next i).val = i.val + 1 ∨
      ((next i).val = 0 ∧ i.val + 1 = n) := by
    unfold next
    split <;> simp
    omega
  have hchange (i : Fin n) : ∃ l, ¬ (u l ∈ row r (x i) ↔ u l ∈ row r (x (next i))) := by
    by_contra! h
    have : i = next i := hsep (funext fun l ↦ propext (h l))
    have := hnext i
    omega
  choose g hg using hchange
  let key (i : Fin n) := (decide (u (g i) ∈ row r (x i)), g i)
  have hlt (i j : Fin n) (hij : i < j) (he : key i = key j) : False := by
    have hu : g i = g j := congrArg Prod.snd he
    have heq : u (g i) ∈ row r (x i) ↔ u (g j) ∈ row r (x j) := by
      have hb : decide (u (g i) ∈ row r (x i)) = decide (u (g j) ∈ row r (x j)) :=
        congrArg Prod.fst he
      simpa using hb
    have hi := hg i
    have hj := hg j
    rw [hu] at heq hi
    have h₁ := hnext i
    have hi' : i ≤ next i := by omega
    have hij' : next i ≤ j := by omega
    rcases hnext j with h | ⟨h, -⟩
    · apply AdaptiveReadout.not_four_alternating hr (u (g j)) (hx hi')
        (hx hij') (hx (show j ≤ next j by omega)) (hspan _ _)
      tauto
    · apply AdaptiveReadout.not_four_alternating hr (u (g j))
        (hx (show next j ≤ i by omega)) (hx hi') (hx hij') (hspan _ _)
      tauto
  have hinj : Function.Injective key := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hlt i j h he).elim
    · exact h
    · exact (hlt j i h he.symm).elim
  simpa using Fintype.card_le_of_injective key hinj

/-- Fixed addresses need at least half as many sites as packets. This
already holds on the centers, allowing arbitrary contacts and repetitions. -/
theorem Fixed.card_le (hr : necklaceRadius 5 ≤ r) (hn : 2 ≤ n)
    (h : Fixed r n δ E m) (hδ : 0 ≤ δ) : n ≤ 2 * m := by
  obtain ⟨u, -, decode, hd⟩ := h
  let x (i : Fin n) := 2 * (i.val : ℝ) * step n
  have hx : Monotone x := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by norm_num)) (step_pos n).le
  have hspan (i j : Fin n) : x i - x j < 2 := by
    unfold x
    linarith [(offset_bounds i).2, (offset_bounds j).1, step_pos n]
  have hc (i : Fin n) : decode (fun l ↦ u l ∈ row r (x i)) = i.val := by
    have hv := valid_seed hr i (mem_closedBall_self (width_pos hr n).le)
    have he := hd i _ (mem_closedBall_self hδ)
    rw [sample_eq_row (criticalRadius_five_lt_necklaceRadius.trans_le hr) hv] at he
    simpa [seed, x] using he
  refine card_le_of_separated hr hn hx hspan u fun i j he ↦ Fin.ext ?_
  exact (hc i).symm.trans ((congrArg decode he).trans (hc j))

/-- All addresses in the entire tree belong to one installed list. -/
def Tree.Uses (u : Fin m → ℂ) : {d : ℕ} → Tree E d → Prop
  | _, .leaf _ => True
  | _, .node v _ yes no => v ∈ range u ∧ yes.Uses u ∧ no.Uses u

/-- Joint budget for installed addresses and path length. -/
def Budget (r : ℝ) (n : ℕ) (δ : ℝ) (E : Set ℂ) (m d : ℕ) : Prop :=
  ∃ u : Fin m → ℂ, (∀ j, u j ∉ E) ∧ ∃ t : Tree E d, t.Uses u ∧
    ∀ i : Fin n, ∀ z ∈ closedBall (seed i) δ, t.run (sample z 0 r) = i.val

theorem Budget.adaptive (h : Budget r n δ E m d) : Adaptive r n δ E d := by
  obtain ⟨-, -, t, -, ht⟩ := h
  exact ⟨t, ht⟩

private theorem Tree.simulate {t : Tree E d} {u : Fin m → ℂ}
    (h : t.Uses u) (S : Set ℂ) : t.run (u '' {j | u j ∈ S}) = t.run S := by
  induction t with
  | leaf => rfl
  | node v hv yes no hy hn =>
    rw [Uses] at h
    have he : v ∈ u '' {j | u j ∈ S} ↔ v ∈ S := by
      obtain ⟨j, rfl⟩ := h.1
      exact ⟨fun ⟨i, hi, he⟩ ↦ he ▸ (show u i ∈ S from hi), fun h ↦ ⟨j, h, rfl⟩⟩
    simp only [run, hy h.2.1, hn h.2.2]
    split <;> split <;> tauto

/-- Reading every installed address simulates the adaptive tree. -/
theorem Budget.fixed (h : Budget r n δ E m d) : Fixed r n δ E m := by
  obtain ⟨u, hu, t, ht, h⟩ := h
  refine ⟨u, hu, fun w ↦ t.run (u '' {j | w j}), fun i z hz ↦ ?_⟩
  exact (t.simulate ht _).trans (h i z hz)

private theorem search {u : Fin m → ℂ} (hu : ∀ j, u j ∉ E) (hm : 0 < m)
    (rev : Bool) (d base lo : ℕ) :
    ∃ t : Tree E d, t.Uses u ∧ ∀ k : ℕ, k < m → lo ≤ k → k < lo + 2 ^ d →
      ∀ S : Set ℂ, (∀ j, u j ∈ S ↔ if rev then k ≤ j.val else j.val < k) →
        t.run S = base + k := by
  induction d generalizing lo with
  | zero =>
    refine ⟨.leaf (base + lo), trivial, fun k _ h h' S _ ↦ ?_⟩
    rw [Tree.run]
    omega
  | succ d ih =>
    obtain ⟨low, hl, hlow⟩ := ih lo
    obtain ⟨high, hh, hhigh⟩ := ih (lo + 2 ^ d)
    let j : Fin m := ⟨min (m - 1) (lo + 2 ^ d - 1), by omega⟩
    have hj : (j : ℕ) = min (m - 1) (lo + 2 ^ d - 1) := rfl
    have hp : 0 < 2 ^ d := by positivity
    cases rev
    · refine ⟨.node (u j) (hu j) high low, ⟨mem_range_self _, hh, hl⟩,
        fun k hk h₁ h₂ S h ↦ ?_⟩
      rw [pow_succ] at h₂
      simp only [Tree.run, h, Bool.false_eq_true, ↓reduceIte]
      split
      · exact hhigh k hk (by omega) (by omega) S h
      · exact hlow k hk h₁ (by omega) S h
    · refine ⟨.node (u j) (hu j) low high, ⟨mem_range_self _, hl, hh⟩,
        fun k hk h₁ h₂ S h ↦ ?_⟩
      rw [pow_succ] at h₂
      simp only [Tree.run, h, ↓reduceIte]
      split
      · exact hlow k hk h₁ (by omega) S h
      · exact hhigh k hk (by omega) (by omega) S h

private theorem shared (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E)
    (hm : 0 < m) (hn : n ≤ 2 * m) (hd : m ≤ 2 ^ d) :
    Budget r n (width r n) E m (d + 1) := by
  choose a _ ha ht using fun j : Fin m ↦
    interval_test hr n hE (j.val + 1) (j.val + m + 1) (by omega)
  let u := fun j ↦ internal (a j)
  have hu (j) : u j ∉ E := ha j
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨low, hl, hlow⟩ := search hu hm false d 0 0
  obtain ⟨high, hh, hhigh⟩ := search hu hm true d m 0
  refine ⟨u, hu, .node (u last) (hu last) high low, ⟨mem_range_self _, hh, hl⟩,
    fun i z hz ↦ ?_⟩
  have hit (j) : u j ∈ sample z 0 r ↔ j.val + 1 ≤ i.val ∧ i.val < j.val + m + 1 :=
    ht j i z hz
  have hlast : (last : ℕ) = m - 1 := rfl
  simp only [Tree.run, hit]
  split
  · have hw (j) : u j ∈ sample z 0 r ↔ if true then i.val - m ≤ j.val else j.val < i.val - m := by
      simp only [hit, ↓reduceIte]
      omega
    exact (hhigh (i.val - m) (by omega) (by omega) (by omega) _ hw).trans (by omega)
  · have hw (j) : u j ∈ sample z 0 r ↔ if false then i.val ≤ j.val else j.val < i.val := by
      simp only [hit, Bool.false_eq_true, ↓reduceIte]
      omega
    exact (hlow i.val (by omega) (by omega) (by omega) _ hw).trans (by omega)

private theorem Tree.Uses.mono {k : ℕ} {u : Fin k → ℂ} {v : Fin m → ℂ} {t : Tree E d}
    (h : t.Uses u) (hsub : range u ⊆ range v) : t.Uses v := by
  induction t with
  | leaf => trivial
  | node _ _ _ _ hy hn =>
    rw [Uses] at h ⊢
    exact ⟨hsub h.1, hy h.2.1, hn h.2.2⟩

private theorem Budget.pad {k : ℕ} (h : Budget r n δ E k d) (hk : 0 < k) (hkm : k ≤ m) :
    Budget r n δ E m d := by
  obtain ⟨u, hu, t, ht, h⟩ := h
  let v := fun j : Fin m ↦ u ⟨j.val % k, Nat.mod_lt _ hk⟩
  refine ⟨v, fun _ ↦ hu _, t, ht.mono ?_, h⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨i.val, i.isLt.trans_le hkm⟩, congrArg u (Fin.ext ?_)⟩
  exact Nat.mod_eq_of_lt i.isLt

/-- The optimal depth and the optimal number of installed sites can be
attained together. The list may be selected after learning the erasure. -/
theorem budget_iff (hr : necklaceRadius 5 ≤ r) (hn : 2 ≤ n) (hE : ¬ RelativelyDense E) :
    Budget r n (width r n) E m d ↔ n ≤ 2 * m ∧ n ≤ 2 ^ d := by
  have hw := (width_pos hr n).le
  refine ⟨fun h ↦ ⟨h.fixed.card_le hr hn hw, h.adaptive.card_le hw⟩, ?_⟩
  rintro ⟨hm, hd⟩
  cases d with
  | zero => omega
  | succ d =>
    rw [pow_succ] at hd
    exact (shared (m := (n + 1) / 2) (d := d) hr hE (by omega) (by omega) (by omega)).pad
      (by omega) (by omega)

/-- Exact adaptive depth at each admissible radius. -/
theorem adaptive_iff (hr : necklaceRadius 5 ≤ r) (hn : 2 ≤ n) (hE : ¬ RelativelyDense E) :
    Adaptive r n (width r n) E d ↔ n ≤ 2 ^ d :=
  ⟨fun h ↦ h.card_le (width_pos hr n).le,
    fun hd ↦ ((budget_iff (m := n) hr hn hE).mpr ⟨by omega, hd⟩).adaptive⟩

/-- Exact fixed cost at each admissible radius. -/
theorem fixed_iff (hr : necklaceRadius 5 ≤ r) (hn : 2 ≤ n) (hE : ¬ RelativelyDense E) :
    Fixed r n (width r n) E m ↔ n ≤ 2 * m :=
  ⟨fun h ↦ h.card_le hr hn (width_pos hr n).le,
    fun hm ↦ ((budget_iff (d := n) hr hn hE).mpr ⟨hm, (Nat.lt_two_pow_self).le⟩).fixed⟩

/-- The same closed packets give infinite orbits and sharp query bounds.
The packet width is chosen before the common erasure. -/
theorem exact_costs (hr : necklaceRadius 5 ≤ r) (hn : 2 ≤ n) :
    0 < width r n ∧
    (∀ i : Fin n, ∀ z ∈ closedBall (seed i) (width r n), (orbit 5 5 r r z).Infinite) ∧
    ∀ E : Set ℂ, ¬ RelativelyDense E →
      (∀ d, Adaptive r n (width r n) E d ↔ n ≤ 2 ^ d) ∧
      (∀ m, Fixed r n (width r n) E m ↔ n ≤ 2 * m) :=
  ⟨width_pos hr n, fun i _ hz ↦ (infinite_orbit_iff_seedThreshold_le five_radii).mpr
    (valid_seed hr i hz), fun _ hE ↦ ⟨fun _ ↦ adaptive_iff hr hn hE, fun _ ↦ fixed_iff hr hn hE⟩⟩

end TDCSG.Walls.AdaptiveRow

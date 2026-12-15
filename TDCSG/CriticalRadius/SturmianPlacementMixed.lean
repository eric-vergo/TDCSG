/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianPlacement
public import TDCSG.Walls.MixedSpellingMoves
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Family.RepeatWord

/-!
# Mechanical tracks for unequal disk orders

Signed blocks act rightmost first. Expansion at the common order preserves
each active test. In the other direction, a conjugated commutator spells
the required translations with zero signed exponent sums at both centres.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Set Metric Physics.SpinMask Walls.MixedSpelling

variable {m n : ℕ} {a : ℝ} {h : ℂ}

/-- The selected signed blocks must all be active. Only the endpoints between
successive records are counted in the infinite range requirement. -/
def MixedTracks (m n : ℕ) (r : ℝ) (w : Bool → Word) (s : ℕ → Bool) (z : ℕ → ℂ) : Prop :=
  (∀ i, Active m n r (w (s i)) (z i)) ∧
  (∀ i, z (i + 1) = point m n (w (s i)) (z i)) ∧ (range z).Infinite

private theorem repeat_turn (n : ℕ) (l : Letter) (k : ℕ) (z : ℂ) :
    globalWord n (List.replicate k l) z = l.center + l.factor n ^ k * (z - l.center) ∧
    ∀ r, z ∈ closedBall l.center r → WordValid n r (List.replicate k l) z z := by
  induction k generalizing z with
  | zero => simp [globalWord, WordValid]
  | succ k ih =>
    rw [List.replicate_succ]
    constructor
    · rw [globalWord, (ih _).1, Letter.glob, add_sub_cancel_left, pow_succ, mul_assoc]
    · intro r hz
      exact ⟨hz, hz, (ih _).2 r (by rwa [mem_closedBall, l.dist_glob, ← mem_closedBall])⟩

private theorem expand_block (hN : m.lcm n ≠ 0) (b : Bool) (k : ℤ) :
    ∃ v : List Letter, (∀ z, globalWord (m.lcm n) v z = rot m n b k z) ∧
      ∀ r z, WordValid (m.lcm n) r v z z ↔ dist z (Physics.SpinMask.center b) ≤ r := by
  have hd : order m n b ∣ m.lcm n := by
    cases b
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _
  have he : root (order m n b) ^ m.lcm n = 1 :=
    ((isPrimitiveRoot_factor (ne_zero_of_dvd_ne_zero hN hd)).pow_eq_one_iff_dvd _).mpr hd
  have hpow : (root (order m n b) ^ k) ^ m.lcm n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]
  let : NeZero (m.lcm n) := ⟨hN⟩
  obtain ⟨j, _, hj⟩ := (isPrimitiveRoot_factor hN).eq_pow_of_pow_eq_one hpow
  let l : Letter := if b then .b else .a
  have hc : l.center = Physics.SpinMask.center b := by cases b <;> rfl
  have hf : l.factor (m.lcm n) = Letter.factor (m.lcm n) .a := by cases b <;> rfl
  -- Add a full turn to preserve the disk test even when the action is the identity.
  refine ⟨List.replicate (j + m.lcm n) l, fun z ↦ ?_, fun r z ↦ ?_⟩
  · rw [(repeat_turn _ _ _ _).1, hc, hf, pow_add, (isPrimitiveRoot_factor hN).pow_eq_one,
      mul_one, hj, rot]
  · rw [← hc, ← mem_closedBall]
    refine ⟨?_, (repeat_turn _ _ _ _).2 r⟩
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show j + m.lcm n ≠ 0 by omega)
    rw [ht, List.replicate_succ]
    exact fun hv ↦ hv.1

/-- Every mixed word expands to a chronological word at the common order,
preserving its entire action and all closed tests, at every radius. -/
theorem expand_mixed (hN : m.lcm n ≠ 0) (u : Word) :
    ∃ v : List Letter, (∀ z, globalWord (m.lcm n) v z = point m n u z) ∧
      ∀ r z, WordValid (m.lcm n) r v z z ↔ Active m n r u z := by
  induction u with
  | nil => exact ⟨[], fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
  | cons block u ih =>
    obtain ⟨b, k⟩ := block
    obtain ⟨v, hv, hv'⟩ := ih
    obtain ⟨t, ht, ht'⟩ := expand_block hN b k
    refine ⟨v ++ t, fun z ↦ ?_, fun r z ↦ ?_⟩
    · rw [Family.globalWord_append, hv, ht, point]
    · rw [Family.wordValid_append_iff, hv', hv, ht', Active]

private theorem expand_pair (hN : m.lcm n ≠ 0) (w : Bool → Word) :
    ∃ v : Bool → List Letter, (∀ b z, globalWord (m.lcm n) (v b) z = point m n (w b) z) ∧
      ∀ r s z, Tracks (m.lcm n) r v s z ↔ MixedTracks m n r w s z := by
  choose v he hv using fun b ↦ expand_mixed hN (w b)
  refine ⟨v, he, fun r s z ↦ ?_⟩
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun i ↦ (hv _ _ _).mp (h₁ i), fun i ↦ ?_, h₃⟩
    rw [h₂, IntervalWalk.applyWord_eq_globalWord_of_valid (h₁ i), he]
  · rintro ⟨h₁, h₂, h₃⟩
    have valid (i) := (hv _ _ _).mpr (h₁ i)
    refine ⟨valid, fun i ↦ ?_, h₃⟩
    rw [h₂, IntervalWalk.applyWord_eq_globalWord_of_valid (valid i), he]

/-- Optimal placement for fixed mixed spellings. The same base works at
the minimum for all phases, including phases that hit the common endpoint. -/
theorem minimum_mixedTracks {w : Bool → Word} (hN : m.lcm n ≠ 0)
    (ha : Irrational a) (hp : 0 < a) (ho : a < 1) (hh : h ≠ 0)
    (hw : ∀ b y, point m n (w b) y = y + (if b then a - 1 else a) • h) :
    ∃ c ∈ cyclotomicField (m.lcm n), ∃ R : ℝ, IsAlgebraic ℚ R ∧
      (R : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) ∧
      (∀ x, MixedTracks m n R w (bit a x) (fun i ↦ c + site h a x i)) ∧
      ∀ x r, 0 ≤ r → (R ≤ r ↔ ∃ z, MixedTracks m n r w (bit a x) z) := by
  obtain ⟨v, he, hv⟩ := expand_pair hN w
  have H (b y) := (he b y).trans (hw b y)
  obtain ⟨c, hc, R, hR, hs, eq, _, hl⟩ := minimum_tracks hN ha hp ho hh H
  have hr : 0 ≤ R := by
    rw [← eq]
    exact le_max_of_le_left (le_max_of_le_left (Continuation.wordCost_nonneg _ _ _))
  refine ⟨c, hc, R, hR, hs, fun x ↦ (hv _ _ _).mp ?_, fun x r hrr ↦ ?_⟩
  · exact (tracks_iff_selectedCost hN ha hp ho hr v _).mpr ⟨c, h, hh, H, eq.le, fun _ ↦ rfl⟩
  · simp only [hl x r hrr, hv]

private def ZeroTurns (m n : ℕ) (d : ℂ) : Prop :=
  ∃ w : Word, turns w = 0 ∧ ∀ z, point m n w z = z + d

private theorem rotate_zeroTurns {d : ℂ} (hd : ZeroTurns m n d) (b : Bool) (k : ℤ) :
    ZeroTurns m n (root (order m n b) ^ k * d) := by
  obtain ⟨w, hw, he⟩ := hd
  let u : Word := [(b, k)]
  refine ⟨u ++ w ++ undo u, by simp [hw], fun z ↦ ?_⟩
  rw [point_append, point_append, he]
  have h (x) : point m n u (x + d) = point m n u x + root (order m n b) ^ k * d := by
    simp only [u, point, rot]
    ring
  rw [h, undo_point]

private theorem common_zeroTurns (hm : m ≠ 0) (hn : n ≠ 0) {d : ℂ} (hd : ZeroTurns m n d) :
    ZeroTurns m n (Letter.factor (m.lcm n) .a * d) := by
  have he : Letter.factor (m.lcm n) .a = root m ^ m.gcdB n * root n ^ m.gcdA n := by
    simp only [root, Letter.factor, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    have hl := Nat.lcm_ne_zero hm hn
    have h : ((m : ℂ) * m.gcdA n + (n : ℂ) * m.gcdB n) * m.lcm n = (m : ℂ) * n := by
      have e := congrArg (Int.cast (R := ℂ)) (Nat.gcd_eq_gcd_ab m n)
      push_cast at e
      rw [← e]
      exact_mod_cast Nat.gcd_mul_lcm m n
    field_simp
    linear_combination h
  rw [he, mul_assoc]
  exact rotate_zeroTurns (rotate_zeroTurns hd true (m.gcdA n)) false (m.gcdB n)

private theorem mul_zeroTurns (hm : m ≠ 0) (hn : n ≠ 0) {u : ℂ}
    (hu : u ∈ Subring.closure {Letter.factor (m.lcm n) .a}) :
    ∀ d, ZeroTurns m n d → ZeroTurns m n (u * d) := by
  induction hu using Subring.closure_induction with
  | mem x hx =>
    rw [mem_singleton_iff.mp hx]
    exact fun _ ↦ common_zeroTurns hm hn
  | zero => exact fun _ _ ↦ ⟨[], rfl, by simp [point]⟩
  | one => simp
  | add x y _ _ hx hy =>
    intro d hd
    obtain ⟨w, hw, he⟩ := hx d hd
    obtain ⟨v, hv, hf⟩ := hy d hd
    exact ⟨v ++ w, by simp [hw, hv], fun z ↦ by rw [point_append, hf, he, add_mul, add_assoc]⟩
  | neg x _ hx =>
    intro d hd
    obtain ⟨w, hw, he⟩ := hx d hd
    refine ⟨undo w, by simp [hw], fun z ↦ ?_⟩
    have e := point_undo (m := m) (n := n) w (z - x * d)
    rwa [he, sub_add_cancel, sub_eq_add_neg, ← neg_mul] at e
  | mul x y _ _ hx hy =>
    intro d hd
    rw [mul_assoc]
    exact hx _ (hy _ hd)

private theorem rotation_fraction (ha : (a : ℂ) ∈ cyclotomicField n) :
    ∃ p ∈ Subring.closure {Letter.factor n .a},
      ∃ q ∈ Subring.closure {Letter.factor n .a}, p / q = (a : ℂ) := by
  apply Subfield.mem_closure_iff.mp
  have le : (cyclotomicField n).toSubfield ≤ Subfield.closure {Letter.factor n .a} := by
    rw [cyclotomicField, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨r, rfl⟩ | hx)
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem (Subfield.closure {Letter.factor n .a}) r
    · exact Subfield.subset_closure hx
  exact le ha

/-- Both translations have spellings with zero signed turn totals on each
disk. The common scale uses one denominator and one commutator. -/
theorem spell_mixed_pair (hm : 1 < m) (hn : 1 < n) (hp : 0 < a)
    (ha : (a : ℂ) ∈ cyclotomicField (m.lcm n)) :
    ∃ (h : ℂ) (w : Bool → Word), h ≠ 0 ∧ (∀ b, turns (w b) = 0) ∧ ∀ b z,
      point m n (w b) z = z + (if b then a - 1 else a) • h := by
  obtain ⟨p, hp', q, hq, e⟩ := rotation_fraction ha
  have hq' : q ≠ 0 := by
    rintro rfl
    rw [div_zero] at e
    exact Complex.ofReal_ne_zero.mpr hp.ne' e.symm
  have he := (div_eq_iff hq').mp e
  have hm' : m ≠ 0 := by omega
  have hn' : n ≠ 0 := by omega
  have h₁ : root m ≠ 1 := (isPrimitiveRoot_factor hm').ne_one hm
  have h₂ : root n ≠ 1 := (isPrimitiveRoot_factor hn').ne_one hn
  have hd : chord m n 1 1 ≠ 0 := by
    simp [chord, sub_ne_zero.mpr h₁.symm, sub_ne_zero.mpr h₂.symm]
  obtain ⟨t, _, ht, hte⟩ := move_chord m n 1 1
  have ht' : ZeroTurns m n (chord m n 1 1) := ⟨t, ht, hte⟩
  obtain ⟨u, hu, hue⟩ := mul_zeroTurns hm' hn' hp' _ ht'
  obtain ⟨v, hv, hve⟩ := mul_zeroTurns hm' hn' (sub_mem hp' hq) _ ht'
  refine ⟨q * chord m n 1 1, fun b ↦ if b then v else u, mul_ne_zero hq' hd,
    fun b ↦ by cases b <;> simp [hu, hv], fun b z ↦ ?_⟩
  cases b <;> simp [hue, hve, Complex.real_smul, he] <;> ring

/-- The common rotation field characterizes the slopes for mixed orders.
The necessity direction allows unrestricted signed totals. -/
theorem mixedTracks_iff (hm : 1 < m) (hn : 1 < n) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (x : ℝ) :
    (∃ r w z, MixedTracks m n r w (bit a x) z) ↔ (a : ℂ) ∈ cyclotomicField (m.lcm n) := by
  have hN := Nat.lcm_ne_zero (show m ≠ 0 by omega) (show n ≠ 0 by omega)
  constructor
  · rintro ⟨r, w, z, H⟩
    obtain ⟨v, _, hv⟩ := expand_pair hN w
    obtain ⟨h₁, h₂, h₃⟩ := (hv r _ _).mpr H
    exact (word_slope hN ha hp ho v h₁ h₂ h₃).1
  · intro h
    obtain ⟨d, w, hd, _, hw⟩ := spell_mixed_pair hm hn hp h
    obtain ⟨c, _, R, _, _, H, _⟩ := minimum_mixedTracks hN ha hp ho hd hw
    exact ⟨R, w, _, H x⟩

end TDCSG.CriticalRadius.Sturmian

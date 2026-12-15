/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TwelfthSearch
public import TDCSG.Continuation.HalfCertificateCarry

/-!
# Soundness of the paired carry test
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half.Twelfth

structure Row (X : ℕ → ℕ) : Prop where
  first : X 2 ∈ initial
  mem : ∀ i, X i < 13
  prod : ∀ i j, X (i * j) = mul (X i) (X j)

def root (X : ℕ → ℕ) (i : ℕ) : ℤ := (radical (X i) : ℤ) - 2

variable {X Y : ℕ → ℕ} {n : ℕ} {h : List Pair}

private def History (X Y : ℕ → ℕ) (n : ℕ) (h : List Pair) : Prop :=
  ∀ i, 2 ≤ i → i < n → i ≤ 12 → h[n - 1 - i]! = (X i, Y i)

private theorem even (hx : Row X) (hy : Row Y) (hh : History X Y n h)
    (hn : 3 ≤ n) (hl : n ≤ 23) (ho : n % 2 = 1) :
    evenPair n h = (X (n + 1), Y (n + 1)) := by
  rw [evenPair, hh 2 (by decide) hn (by decide), hh _ (by omega) (by omega) (by omega)]
  simp only [← hx.prod, ← hy.prod, show 2 * ((n + 1) / 2) = n + 1 by omega]

private theorem representative (hx : Row X) (n : ℕ) :
    ∃ x, x < 13 ∧ digit x = digit (X n) ∧ radical x = radical (X n) ∧
      (n ≤ 12 → x = X n) ∧ (12 < n → x ≤ 6) := by
  by_cases hn : n ≤ 12
  · exact ⟨_, hx.mem n, rfl, rfl, fun _ ↦ rfl, by omega⟩
  have ht : ∀ a : Fin 13, ∃ x : Fin 7, digit x = digit a ∧ radical x = radical a := by decide
  obtain ⟨x, h₁, h₂⟩ := ht ⟨_, hx.mem n⟩
  exact ⟨x, by omega, h₁, h₂, by omega, by omega⟩

private theorem choosePair (hx : Row X) (hy : Row Y) (hh : History X Y n h)
    (hn : 3 ≤ n) (hl : n ≤ 23) (ho : n % 2 = 1) {j : ℕ}
    (hj : sig (X n, Y n) = j) :
    ∃ a ∈ (if n % 3 == 0 && n != 3 then
      (choices false false 3 n h).filter (fun a ↦ sig a == j)
      else table (decide (12 < n)) j),
      digit a.1 = digit (X n) ∧ digit a.2 = digit (Y n) ∧
      radical a.1 = radical (X n) ∧ radical a.2 = radical (Y n) ∧
      (n ≤ 12 → a = (X n, Y n)) := by
  split
  · rename_i hp
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp
    refine ⟨(X n, Y n), List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr hj⟩, rfl, rfl, rfl, rfl,
      fun _ ↦ rfl⟩
    rw [choices, ite_eq_right (by simp [hp.2]), hh 3 (by decide) (by omega) (by decide),
      hh _ (by omega) (by omega) (by omega)]
    simp [← hx.prod, ← hy.prod, show 3 * (n / 3) = n by omega]
  obtain ⟨x, ax, bx, cx, dx, ex⟩ := representative hx n
  obtain ⟨y, ay, by', cy, dy, ey⟩ := representative hy n
  refine ⟨(x,y), ?_, bx, by', cx, cy, fun h ↦ Prod.ext (dx h) (dy h)⟩
  have hj' : j < 16 := by unfold sig at hj; omega
  rw [show table (decide (12 < n)) j = _ from table_eq _ ⟨j, hj'⟩]
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨x, List.mem_range.mpr ax,
    List.mem_map.mpr ⟨y, List.mem_range.mpr ay, rfl⟩⟩, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨by simpa only [sig, bx, by', cx, cy] using hj, ?_⟩
  omega

private theorem paired {x y R : ℕ → ℤ} (hp : Prefix x y true 24 R)
    (hn : 3 ≤ n) (hl : n ≤ 23)
    {f r a b c d : ℕ}
    (hf : (f : ℤ) = forward x y (n - 1) + 4) (hr : (r : ℤ) = R (n - 1) + 4)
    (ha : x n = a - (2 : ℤ)) (hb : y n = b - (2 : ℤ))
    (hc : x (n + 1) = c - (2 : ℤ)) (hd : y (n + 1) = d - (2 : ℤ)) :
    (a + b) % 4 = need r (c + d) ∧
    ((4 * f + 2 * a + c - (12 + 2 * b + d) : ℕ) : ℤ) = forward x y (n + 1) + 4 ∧
    (((r + a + b + 2 * (c + d)) / 4 : ℕ) : ℤ) = R (n + 1) + 4 := by
  have h₁ := hp.step n (by omega) (by omega)
  have h₂ := hp.step (n + 1) (by omega) (by omega)
  have h₃ := abs_lt.mp (hp.bound (n + 1) (by omega))
  have h₄ : forward x y n = 2 * forward x y (n - 1) + x n - y n := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), forward, Nat.sub_add_cancel (by omega)]
  have h₅ : forward x y (n + 1) = 2 * forward x y n + x (n + 1) - y (n + 1) := by rw [forward]
  simp only [↓reduceIte, Nat.add_sub_cancel] at h₁ h₂
  rw [Int.ofNat_sub (by omega : 12 + 2 * b + d ≤ 4 * f + 2 * a + c)]
  unfold need
  omega

variable {R S : ℕ → ℤ}

private theorem survives (hx : Row X) (hy : Row Y)
    (hp : Prefix (read X) (read Y) true 24 R) (hq : Prefix (root X) (root Y) true 24 S)
    (hg : ∀ i ≤ 24, |forward (root X) (root Y) i| < 2)
    (fuel : ℕ) {f g r s : ℕ} (hn : 3 ≤ n) (hl : n + 2 * fuel = 25)
    (hh : History X Y n h)
    (hf : (f : ℤ) = forward (read X) (read Y) (n - 1) + 4)
    (hk : (g : ℤ) = forward (root X) (root Y) (n - 1) + 4)
    (hr : (r : ℤ) = R (n - 1) + 4) (hs : (s : ℤ) = S (n - 1) + 4) :
    search n f g r s h fuel ≠ true := by
  induction fuel generalizing n h f g r s with
  | zero => simp [search]
  | succ fuel ih =>
    have hn' : n ≤ 23 := by omega
    have ho : n % 2 = 1 := by omega
    obtain ⟨h₁, h₂, h₃⟩ := paired hp hn hn' hf hr (a := digit (X n)) (b := digit (Y n))
      (c := digit (X (n + 1))) (d := digit (Y (n + 1))) rfl rfl rfl rfl
    obtain ⟨h₄, h₅, h₆⟩ := paired hq hn hn' hk hs (a := radical (X n)) (b := radical (Y n))
      (c := radical (X (n + 1))) (d := radical (Y (n + 1))) rfl rfl rfl rfl
    obtain ⟨a, ha, ha₁, ha₂, ha₃, ha₄, ha₅⟩ := choosePair hx hy hh hn hn' ho
      (congrArg₂ (fun x y : ℕ ↦ x * 4 + y) h₁ h₄)
    intro ht
    rw [search, even hx hy hh hn hn' ho, List.all_eq_true] at ht
    specialize ht a ha
    dsimp only at ht
    rw [ha₁, ha₂, ha₃, ha₄] at ht
    have hb := abs_lt.mp (hp.bound (n + 1) (by omega))
    have hc := abs_lt.mp (hg (n + 1) (by omega))
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    rcases ht with (((he | he) | he) | he) | ht
    · omega
    · omega
    · omega
    · omega
    apply ih (n := n + 2) (h := (X (n + 1), Y (n + 1)) :: a :: h) (by omega) (by omega)
      _ h₂ h₅ h₃ h₆ ht
    intro i hi hi' ht'
    by_cases hl' : i < n
    · rw [show n + 2 - 1 - i = n - 1 - i + 1 + 1 by omega, List.getElem!_cons_succ,
        List.getElem!_cons_succ]
      exact hh _ hi hl' ht'
    rcases show i = n ∨ i = n + 1 by omega with rfl | rfl
    · simpa using ha₅ ht'
    simp

/-- The two separate carry bounds and reflection at opposite parities are
inconsistent through term 24 unless both rows vanish at two. -/
theorem obstruction (hx : Row X) (hy : Row Y)
    (hp : Prefix (read X) (read Y) true 24 R) (hq : Prefix (root X) (root Y) true 24 S)
    (hg : ∀ i ≤ 24, |forward (root X) (root Y) i| < 2)
    (hx₁ : X 1 = 0) (hy₁ : Y 1 = 0) (hz : X 2 ≠ 12 ∨ Y 2 ≠ 12) : False := by
  have ht := List.all_eq_true.mp (exhaust hx.first) _ hy.first
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
  rcases ht with ⟨ha, hb⟩ | ht
  · exact hz.elim (· ha) (· hb)
  have h₁ := hp.step 1 (by decide) (by decide)
  have h₂ := hp.step 2 (by decide) (by decide)
  have h₃ := hq.step 1 (by decide) (by decide)
  have h₄ := hq.step 2 (by decide) (by decide)
  have h₅ := abs_lt.mp (hp.bound 2 (by decide))
  have h₆ := abs_lt.mp (hg 2 (by decide))
  have h₇ : forward (read X) (read Y) 2 = 0 + read X 2 - read Y 2 := by
    simp [forward, read, hx₁, hy₁]
  have h₈ : forward (root X) (root Y) 2 = 0 + root X 2 - root Y 2 := by
    simp [forward, root, hx₁, hy₁]
  simp only [Nat.sub_self, show 2 - 1 = (1 : ℕ) by decide, hp.back, hq.back,
    read, root, hx₁, hy₁, ↓reduceIte]
    at h₁ h₂ h₃ h₄ h₇ h₈
  norm_num [digit, radical] at h₁ h₃
  simp only [start, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ht
  rcases ht with (((((he | he) | he) | he) | he) | he) | ht
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  apply survives hx hy hp hq hg 11 (n := 3) (h := [(X 2,Y 2)]) (by decide) (by decide)
    _ _ _ _ _ ht
  · intro i hi hi' _
    have : i = 2 := by omega
    simp [this]
  all_goals (norm_num only at *; omega)

end TDCSG.Continuation.RealThermal.Half.Twelfth

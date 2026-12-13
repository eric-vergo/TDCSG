/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Exterior

/-!
# Programming the exterior test centres

After an arbitrary prefix, the next run of one to `n` forward turns chooses any
displacement `±2 ζ^i` to the opposite centre. A left run and a right run thus give
any difference `2 (ζ^i - ζ^j)`, with exactly the two indicated tests. An infinite
path of these differences has one coherent family of finite word prefixes.
-/

@[expose] public section

open TDCSG.Family Set

namespace TDCSG.Exterior

noncomputable section

/-- Positive rotation, the inverse of a forward turn. -/
def zeta (n : ℕ) := Letter.factor n .aInv

/-- A pair of runs, ending immediately before the next left test. -/
def extend (w : List Letter) (u v : ℕ) :=
  w ++ List.replicate u Letter.a ++ List.replicate v Letter.b

variable {n : ℕ}

theorem zeta_pow (hn : 0 < n) : zeta n ^ n = 1 := by
  have h := exp_rotationAngle_pow_self hn.ne'
  rw [Complex.exp_neg, inv_pow, inv_eq_one] at h
  exact h

private theorem pow_mod (hn : 0 < n) (k : ℕ) : zeta n ^ (k % n) = zeta n ^ k := by
  conv => rhs; rw [← Nat.mod_add_div k n, pow_add, pow_mul, zeta_pow hn, one_pow, mul_one]

private theorem choose_length (hn : 0 < n) (e i : ℕ) :
    ∃ k ∈ Icc 1 n, zeta n ^ e * zeta n ^ k = zeta n ^ i := by
  let t := i + n - e % n - 1
  have h := Nat.mod_lt e hn
  have ht : e % n + (t + 1) = i + n := by unfold t; omega
  refine ⟨t % n + 1, ⟨by omega, by have := Nat.mod_lt t hn; omega⟩, ?_⟩
  rw [pow_succ, pow_mod hn t, ← pow_succ, ← pow_mod hn e, ← pow_add, ht,
    pow_add, zeta_pow hn, mul_one]

private theorem factor_power (hn : 0 < n) (l : Letter) :
    ∃ k : ℕ, l.factor n = zeta n ^ k := by
  have hf : Letter.factor n .a = zeta n ^ (n - 1) := by
    apply mul_right_cancel₀ (show zeta n ≠ 0 from Complex.exp_ne_zero _)
    rw [← pow_succ, Nat.sub_add_cancel hn, zeta_pow hn]
    simp [zeta, Letter.factor, ← Complex.exp_add]
  cases l
  · exact ⟨_, hf⟩
  · exact ⟨1, (pow_one _).symm⟩
  · exact ⟨_, hf⟩
  · exact ⟨1, (pow_one _).symm⟩

private theorem slope_power (hn : 0 < n) (w : List Letter) :
    ∃ e : ℕ, ∀ x y, globalWord n w x - globalWord n w y = zeta n ^ e * (x - y) := by
  induction w with
  | nil => exact ⟨0, fun x y ↦ by simp [globalWord]⟩
  | cons l w ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨k, hk⟩ := factor_power hn l
    refine ⟨e + k, fun x y ↦ ?_⟩
    rw [globalWord, globalWord, he, Letter.glob, Letter.glob, hk, pow_add]
    ring

private theorem block (n k : ℕ) (l : Letter) (x : ℂ) :
    globalWord n (List.replicate k l) x = l.center + l.factor n ^ k * (x - l.center) := by
  induction k generalizing x with
  | zero => simp [globalWord]
  | succ k ih => rw [List.replicate_succ, globalWord, ih, Letter.glob, pow_succ]; ring

theorem pull_block (n : ℕ) (w : List Letter) (l m : Letter) (k : ℕ) :
    pull n (w ++ List.replicate k l) m =
      globalWord n (w.reverse.map inverseLetter)
        (l.center + (inverseLetter l).factor n ^ k * (m.center - l.center)) := by
  have h : (inverseLetter l).center = l.center := by cases l <;> rfl
  rw [pull, List.reverse_append, List.reverse_replicate, List.map_append, List.map_replicate,
    globalWord_append, block, h]

theorem walls_block (n : ℕ) (w : List Letter) (l : Letter) {k : ℕ} (hk : 0 < k) :
    walls n (w ++ List.replicate k l) = insert (pull n w l) (walls n w) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, walls_snoc, pull_block]
    cases k with
    | zero => simp [pull]
    | succ k => simp [ih (Nat.succ_pos _), pull]

/-- The run length selects the direction in source coordinates, even after an arbitrary prefix. -/
theorem switch (hn : 0 < n) (w : List Letter) (l m : Letter)
    (hl : l = .a ∨ l = .b) (i : ℕ) :
    ∃ k ∈ Icc 1 n, pull n (w ++ List.replicate k l) m =
      pull n w l + zeta n ^ i * (m.center - l.center) := by
  obtain ⟨e, he⟩ := slope_power hn (w.reverse.map inverseLetter)
  obtain ⟨k, hk, heq⟩ := choose_length hn e i
  have hf : (inverseLetter l).factor n = zeta n := by rcases hl with rfl | rfl <;> rfl
  refine ⟨k, hk, ?_⟩
  rw [pull_block, pull, hf, add_comm (globalWord ..), ← sub_eq_iff_eq_add, he,
    add_sub_cancel_left, ← mul_assoc, heq]

/-- Each pair of runs adds precisely the starting left and intermediate right tests.
The endpoint left test belongs to the next run. -/
theorem macrostep (hn : 0 < n) (w : List Letter) (i j : ℕ) :
    ∃ u v : ℕ, u ∈ Icc 1 n ∧ v ∈ Icc 1 n ∧
      pull n (extend w u v) .a = pull n w .a + 2 * (zeta n ^ i - zeta n ^ j) ∧
      walls n (extend w u v) =
        insert (pull n w .a + 2 * zeta n ^ i) (insert (pull n w .a) (walls n w)) := by
  obtain ⟨u, hu, ha⟩ := switch hn w .a .b (.inl rfl) i
  obtain ⟨v, hv, hb⟩ := switch hn (w ++ List.replicate u .a) .b .a (.inr rfl) j
  have h : pull n (w ++ List.replicate u .a) .b = pull n w .a + 2 * zeta n ^ i := by
    rw [ha, Letter.center, Letter.center, leftCenter, rightCenter]
    ring
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · rw [extend, hb, h, Letter.center, Letter.center, leftCenter, rightCenter]
    ring
  · rw [extend, walls_block n _ _ hv.1, walls_block n w _ hu.1, h]

/-- Consecutive words record complete pairs of positive runs. -/
def Programs (n : ℕ) (p : ℕ → ℂ) (W : ℕ → List Letter) : Prop :=
  W 0 = [] ∧ (∀ k, pull n (W k) .a = p k) ∧
    ∀ k, ∃ u v : ℕ, u ∈ Icc 1 n ∧ v ∈ Icc 1 n ∧ W (k+1) = extend (W k) u v

/-- One coherent sequence of finite words programs the whole path. -/
theorem program (hn : 0 < n) {p : ℕ → ℂ} (hp : p 0 = -1)
    (h : ∀ k, ∃ i j : ℕ, p (k + 1) = p k + 2 * (zeta n ^ i - zeta n ^ j)) :
    ∃ W, Programs n p W := by
  choose i j he using h
  choose u v huv using fun (k : ℕ) (w : List Letter) ↦ macrostep hn w (i k) (j k)
  let W : ℕ → List Letter :=
    Nat.rec [] fun k w ↦ extend w (u k w) (v k w)
  refine ⟨W, rfl, ?_, fun k ↦ ⟨_, _, (huv k (W k)).1, (huv k (W k)).2.1, rfl⟩⟩
  intro k
  induction k with
  | zero => exact hp.symm
  | succ k ih =>
    exact (huv k (W k)).2.2.1.trans (by rw [ih, he k])

theorem Programs.test {p : ℕ → ℂ} {W : ℕ → List Letter} (h : Programs n p W) (k : ℕ) :
    W k ++ [Letter.a] <+: W (k+1) := by
  obtain ⟨u, v, hu, _, hv⟩ := h.2.2 k
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by have := hu.1; omega)
  rw [hv, extend, List.replicate_succ]
  exact ⟨List.replicate u .a ++ List.replicate v .b, by simp⟩

end

end TDCSG.Exterior

end

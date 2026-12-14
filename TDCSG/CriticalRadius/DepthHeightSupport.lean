/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CyclotomicSize
public import TDCSG.CriticalRadius.ThresholdContacts

/-!
# Short paths supporting frame thresholds

Grow a rooted family of distinct reachable frames one edge at a time. A single new
pulled-back disk test suffices at each extension. The lengths of the stored paths
control all embeddings of the centers in the resulting minimum enclosing disk.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

/-- A forward path of length `i` whose pulled-back test centers all belong to `A`. -/
inductive FramePath (n : ℕ) (A : Finset ℂ) : ℕ → ℂ × ℂ → Prop
  | one : FramePath n A 0 (1, 0)
  | step {i : ℕ} {u b c : ℂ} (h : FramePath n A i (u, b))
      (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (ht : (c - b) / u ∈ A) :
      FramePath n A (i + 1) (Letter.factor n .a * u, c + Letter.factor n .a * (b - c))

variable {n i k : ℕ} {p : ℂ} {r : ℝ} {A B : Finset ℂ} {f : ℂ × ℂ}

namespace FramePath

theorem mono (hf : FramePath n A i f) (h : A ⊆ B) : FramePath n B i f := by
  induction hf with
  | one => exact .one
  | step _ hc ht ih => exact .step ih hc (h ht)

private theorem size_center {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    CyclotomicSize n 1 c := by
  rcases hc with rfl | rfl
  · exact (CyclotomicSize.one n).neg
  · exact CyclotomicSize.one n

/-- The linear part is a root of unity. Each translation step costs at most two
in every embedding. -/
theorem bounds (hf : FramePath n A i f) (hn : n ≠ 0) :
    ‖f.1‖ = 1 ∧ CyclotomicSize n 1 f.1 ∧ CyclotomicSize n (2 * i) f.2 := by
  have hq : CyclotomicSize n 1 (Letter.factor n .a) := by
    simpa only [pow_one] using CyclotomicSize.factor_pow hn 1
  induction hf with
  | one => exact ⟨norm_one, .one n, by simpa using CyclotomicSize.zero n⟩
  | @step i u b c _ hc _ ih =>
    obtain ⟨hu, hsu, hsb⟩ := ih
    have hsc := size_center (n := n) hc
    exact ⟨by simp only [norm_mul, Letter.norm_factor, hu, one_mul],
      (hq.mul hsu).mono (by norm_num),
      (hsc.add (hq.mul (hsb.sub hsc))).mono (by push_cast; linarith)⟩

/-- Enclosing the test centers replays the entire path. -/
theorem reachable (hf : FramePath n A i f) (hn : n ≠ 0) (h : (A : Set ℂ) ⊆ closedBall p r) :
    ReachableFrame n r p f := by
  induction hf with
  | one => exact .one
  | step hpath hc ht ih =>
    refine .step ih hc (mem_closedBall.2 ?_)
    rw [dist_affine_eq_dist_pullback (hpath.bounds hn).1, dist_comm]
    exact mem_closedBall.1 (h ht)

end FramePath

private theorem exists_exit_step {F : Finset (ℂ × ℂ)} (hroot : (1, 0) ∈ F)
    (hf : ReachableFrame n r p f) (hout : f ∉ F) :
    ∃ u b c : ℂ, (u, b) ∈ F ∧ c ∈ ({leftCenter, rightCenter} : Set ℂ) ∧
      u * p + b ∈ closedBall c r ∧
      (Letter.factor n .a * u, c + Letter.factor n .a * (b - c)) ∉ F := by
  induction hf with
  | one => contradiction
  | @step u b c _ hc hmem ih =>
    by_cases h : (u, b) ∈ F
    · exact ⟨u, b, c, h, hc, hmem, hout⟩
    · exact ih h

/-- A seed reaching at least `m + 1` frames reaches that many by paths of length at
most `m`, with at most `m` common tests and conjugate bound `2 * m - 1`. -/
theorem exists_short_frame_paths (hn : n ≠ 0) (m : ℕ)
    (hp : ((m + 1 : ℕ) : ℕ∞) ≤ (reachableFrames n r p).encard) :
    ∃ (F : Finset (ℂ × ℂ)) (A : Finset ℂ), (1, 0) ∈ F ∧ F.card = m + 1 ∧ A.card ≤ m ∧
      (A : Set ℂ) ⊆ closedBall p r ∧ (∀ a ∈ A, CyclotomicSize n (2 * m - 1) a) ∧
      ∀ f ∈ F, ∃ i ≤ m, FramePath n A i f := by
  classical
  induction m with
  | zero =>
    refine ⟨{(1, 0)}, ∅, by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro f hf
    rw [Finset.mem_singleton.1 hf]
    exact ⟨0, le_rfl, .one⟩
  | succ m ih =>
    have hlt := (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self (m + 1))).trans_le hp
    obtain ⟨F, A, hroot, hF, hA, hsub, hsize, hpaths⟩ := ih hlt.le
    have hnot : ¬reachableFrames n r p ⊆ (F : Set (ℂ × ℂ)) := by
      intro h
      apply hlt.not_ge
      simpa only [encard_coe_eq_coe_finsetCard, hF] using encard_le_encard h
    obtain ⟨f, hf, hout⟩ := not_subset.1 hnot
    obtain ⟨u, b, c, hprev, hc, hmem, hnew⟩ := exists_exit_step hroot hf hout
    obtain ⟨i, hi, hpath⟩ := hpaths _ hprev
    obtain ⟨hu, hsu, hsb⟩ := hpath.bounds hn
    let a := (c - b) / u
    let g := (Letter.factor n .a * u, c + Letter.factor n .a * (b - c))
    have ha : a ∈ closedBall p r := by
      rw [mem_closedBall, dist_comm, ← dist_affine_eq_dist_pullback hu]
      exact mem_closedBall.1 hmem
    have hinc : A ⊆ insert a A := Finset.subset_insert _ _
    refine ⟨insert g F, insert a A, Finset.mem_insert_of_mem hroot,
      by rw [Finset.card_insert_of_notMem hnew, hF],
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hA),
      by simpa only [Finset.coe_insert, insert_subset_iff] using And.intro ha hsub, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · dsimp only [a]
        rw [div_eq_mul_inv, Complex.inv_eq_conj hu]
        apply (((FramePath.size_center hc).sub hsb).mul hsu.conj).mono
        push_cast
        linarith [show (i : ℝ) ≤ m by exact_mod_cast hi]
      · exact (hsize x hx).mono (by push_cast; linarith)
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨i + 1, Nat.succ_le_succ hi, .step (hpath.mono hinc) hc (Finset.mem_insert_self _ _)⟩
      obtain ⟨j, hj, hjp⟩ := hpaths _ hx
      exact ⟨j, Nat.le_succ_of_le hj, hjp.mono hinc⟩

/-- At every attaining seed, at most `k + 1` tests suffice for the actual minimum
enclosing radius. All their centers have conjugate size at most `2 * k + 1`. -/
theorem exists_short_support_frameThreshold (hn : n ≠ 0)
    (hp : (k + 1 : ℕ) < (reachableFrames n (frameThreshold n k) p).encard) :
    ∃ A : Finset ℂ, A.card ≤ k + 1 ∧ (∀ a ∈ A, CyclotomicSize n (2 * k + 1) a) ∧
      (A : Set ℂ) ⊆ closedBall p (frameThreshold n k) ∧
      IsLeast {s : ℝ | ∃ q : ℂ, (A : Set ℂ) ⊆ closedBall q s} (frameThreshold n k) := by
  have hle : ((k + 2 : ℕ) : ℕ∞) ≤ (reachableFrames n (frameThreshold n k) p).encard := by
    cases he : (reachableFrames n (frameThreshold n k) p).encard with
    | top => exact le_top
    | coe m =>
      rw [he] at hp
      exact ENat.natCast_le_natCast.2 (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.1 hp))
  obtain ⟨F, A, _, hF, hA, hsub, hsize, hpaths⟩ := exists_short_frame_paths hn (k + 1) hle
  refine ⟨A, hA, fun a ha ↦ (hsize a ha).mono (by push_cast; linarith), hsub,
    ⟨p, hsub⟩, fun s ⟨q, hq⟩ ↦ frameThreshold_le_of_mem ⟨q, ?_⟩⟩
  have h : (F : Set (ℂ × ℂ)) ⊆ reachableFrames n s q := by
    intro f hf
    obtain ⟨_, _, hpath⟩ := hpaths f hf
    exact hpath.reachable hn hq
  apply lt_of_lt_of_le _ (encard_le_encard h)
  rw [encard_coe_eq_coe_finsetCard, hF]
  exact ENat.natCast_lt_natCast.2 (Nat.lt_succ_self _)

end TDCSG.CriticalRadius

end

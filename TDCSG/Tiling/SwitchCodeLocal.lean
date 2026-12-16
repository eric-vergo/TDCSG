/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeBasic

/-! # Scalar cancellation at a local direction of the walk -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

/-- A scalar form factoring through fewer than `k` rows vanishes. -/
theorem scalar_zero {ι : Type} [Fintype ι] (hk : Fintype.card ι < k)
    (A : Matrix (Fin k) ι ℂ) (B : Matrix ι (Fin k) ℂ)
    (hs : Scalar fun i j ↦ (A * B) i j) : A * B = 0 := by
  classical
  obtain ⟨c, hc⟩ := hs
  have he : A * B = Matrix.diagonal (fun _ ↦ c) := by
    ext i j
    dsimp only at hc
    rw [hc, Matrix.diagonal_apply]
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [he, Matrix.rank_diagonal] at hr
  by_cases hz : c = 0
  · simp [he, hz]
  simp [hz] at hr
  omega

private abbrev Rest (t : Fin m) := {j : Fin m // j ∉ ({t} : Finset (Fin m))} → Bool

private def rest (T : Fin (2 * m) → Word m) (e : Fin m × Bool ≃ Fin (2 * m))
    (t : Fin m) (b : Bool) : Rest t := fun j ↦ T (e (t, b)) j

private theorem edge (h : Directed T e) (t : Fin m) (a b : Bool) :
    (Distance.split {t}).symm (fun _ ↦ a, rest T e t b) =
      T (if b = a then e (t, b) else next (e (t, b))) := by
  apply (Distance.split {t}).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    change a = T _ j.val
    rw [Finset.mem_singleton.mp j.property]
    cases b <;> cases a <;> simp [before h, after h]
  · funext j
    change T (e (t, b)) j.val = T _ j.val
    split
    · rfl
    exact unchanged h _ _ _ (by simpa using j.property)

variable {t : Fin m}

private theorem Local.rest_pair (hl : Local T t) (h : Directed T e)
    (hs : Supported T V) (b : Bool) (i j : Fin k) :
    unitGram V {t} (fun _ ↦ b) (fun _ ↦ !b) i j =
      ∑ r ∈ ({rest T e t b, rest T e t (!b)} : Finset (Rest t)),
        conj (branch V {t} i (fun _ ↦ b) r) * branch V {t} j (fun _ ↦ !b) r := by
  rw [unitGram, overlap]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  by_cases hi : branch V {t} i (fun _ ↦ b) r = 0
  · simp [hi]
  by_cases hj : branch V {t} j (fun _ ↦ !b) r = 0
  · simp [hj]
  obtain ⟨x, hx⟩ := hs i _ hi
  obtain ⟨y, hy⟩ := hs j _ hj
  have hu := (Distance.split {t}).eq_symm_apply.mp hx
  have hv := (Distance.split {t}).eq_symm_apply.mp hy
  have hx' : T x t = b := congrFun (congrArg Prod.fst hu) ⟨t, by simp⟩
  have hy' : T y t = !b := congrFun (congrArg Prod.fst hv) ⟨t, by simp⟩
  have hn : T x t ≠ T y t := by simp [hx', hy']
  have he (l : Fin m) (hl' : l ≠ t) : T x l = T y l := by
    let z : {l : Fin m // l ∉ ({t} : Finset (Fin m))} := ⟨l, by simpa using hl'⟩
    exact (congrFun (congrArg Prod.snd hu) z).trans (congrFun (congrArg Prod.snd hv) z).symm
  exfalso
  apply hr
  rcases hl x y hn he with hxy | hyx
  · have hx'' := (h x t b).mpr ⟨hx', by rw [hxy]; exact hn⟩
    apply Finset.mem_insert.mpr
    left
    unfold rest
    rw [hx'']
    exact (congrArg Prod.snd hu).symm
  · have hy'' := (h y t (!b)).mpr ⟨hy', by rw [hyx]; exact hn.symm⟩
    apply Finset.mem_insert_of_mem
    apply Finset.mem_singleton.mpr
    unfold rest
    rw [hy'']
    exact (congrArg Prod.snd hv).symm

/-- In dimension above two, the two local off-diagonal products cancel. This
also holds if the two transitions coincide as physical word pairs. -/
theorem Local.cancel (hl : Local T t) (h : Directed T e) (hs : Supported T V)
    (hk : 3 ≤ k) (hd : Detects V {t}) (b : Bool) (i j : Fin k) :
    conj (amp T V (e (t, b)) i) * amp T V (next (e (t, b))) j +
      conj (amp T V (next (e (t, !b))) i) * amp T V (e (t, !b)) j = 0 := by
  let A : Matrix (Fin k) Bool ℂ :=
    Matrix.of fun l c ↦ conj (branch V {t} l (fun _ ↦ b) (rest T e t c))
  let B : Matrix Bool (Fin k) ℂ :=
    Matrix.of fun c l ↦ branch V {t} l (fun _ ↦ !b) (rest T e t c)
  have expand (l n : Fin k) :
      (A * B) l n = A l b * B b n + A l (!b) * B (!b) n := by
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases b <;> simp [add_comm]
  obtain ⟨c, hc⟩ := detects_iff.mp hd (fun _ ↦ b) (fun _ ↦ !b)
  have hs' : Scalar fun l n ↦ (A * B) l n := by
    by_cases he : rest T e t b = rest T e t (!b)
    · refine ⟨c + c, fun l n ↦ ?_⟩
      specialize hc l n
      rw [hl.rest_pair h hs, he, Finset.pair_eq_singleton, Finset.sum_singleton] at hc
      dsimp only
      rw [expand]
      simp only [A, B, Matrix.of_apply, he, hc]
      split <;> simp
    · refine ⟨c, fun l n ↦ ?_⟩
      dsimp only
      rw [expand, ← hc, hl.rest_pair h hs, Finset.sum_pair he]
      rfl
  have hz := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j)
    (scalar_zero (by simp; omega) A B hs')
  change (A * B) i j = 0 at hz
  rw [expand] at hz
  simpa [A, B, branch, edge h, amp] using hz

end TDCSG.Tiling.SwitchCode

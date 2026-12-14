/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.CollectiveMemorySingleton
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-!
# Finite probes and erasure tests after exact sector projection

Finite matching of a word family implements the support and sign tests on
each finite probe. A separate finite theorem keeps both reinsertions in
the same full sector when testing an erased matrix unit.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.CollectiveMemory

variable {X G : Type*}

/-- The matrix entry of a common monomial word on ordered slot lists. -/
def wordEntry [DecidableEq X] (move : X ≃ X) (phase : X → ℂ) (u v : List X) : ℂ :=
  if v.map move = u then (v.map phase).prod else 0

/-- A finite interpolation requirement on a monomial word family. It asks
for prescribed fixed letters and signs, and moves all other tested letters
out of the probe. The sign family can be the singleton constant-one family. -/
def FiniteInterpolation [DecidableEq X] (move : G → X ≃ X) (phase : G → X → ℂ)
    (signs : Set (X → ℂ)) : Prop :=
  ∀ (probe keep : Finset X), keep ⊆ probe → ∀ ε ∈ signs, ∃ g : G,
    (∀ x ∈ keep, move g x = x ∧ phase g x = ε x) ∧
    (∀ x ∈ probe, x ∉ keep → move g x ∉ probe)

/-- One word realizes a diagonal on every slot list in a finite probe.
Letters outside the fixed set give zero, even in cross entries. -/
theorem exists_wordEntry_eq [DecidableEq X] {move : G → X ≃ X} {phase : G → X → ℂ}
    {signs : Set (X → ℂ)} (h : FiniteInterpolation move phase signs)
    {probe keep : Finset X} (hk : keep ⊆ probe) {ε : X → ℂ} (hε : ε ∈ signs) :
    ∃ g, ∀ u v : List X, (∀ x ∈ u, x ∈ probe) → (∀ x ∈ v, x ∈ probe) →
      wordEntry (move g) (phase g) u v =
        if (∀ x ∈ v, x ∈ keep) ∧ u = v then (v.map ε).prod else 0 := by
  classical
  obtain ⟨g, hfix, hmove⟩ := h probe keep hk ε hε
  refine ⟨g, fun u v hu hv ↦ ?_⟩
  by_cases hv' : ∀ x ∈ v, x ∈ keep
  · have hm : v.map (move g) = v := by
      conv_rhs => rw [← List.map_id v]
      exact List.map_congr_left fun x hx ↦ (hfix x (hv' x hx)).1
    have hp : v.map (phase g) = v.map ε :=
      List.map_congr_left fun x hx ↦ (hfix x (hv' x hx)).2
    by_cases he : u = v
    · subst u
      rw [wordEntry, hm, hp]
      split_ifs with hpure hkeep
      · rfl
      · exact (hkeep ⟨hv', rfl⟩).elim
      · exact (hpure rfl).elim
      · rfl
    · simp only [wordEntry, hm, hp, he, Ne.symm he, and_false, ite_false]
  · have hn : v.map (move g) ≠ u := by
      push Not at hv'
      obtain ⟨x, hx, hnk⟩ := hv'
      intro he
      have hxu : move g x ∈ u := he ▸ List.mem_map_of_mem hx
      exact hmove x (hv x hx) hnk (hu _ hxu)
    simp [wordEntry, hn, hv']

/-- At each site record presence and, in the signed model, odd multiplicity. -/
def profile [DecidableEq X] (signed : Bool) (w : List X) (x : X) : Bool × Bool :=
  (0 < w.count x, signed && (w.count x % 2 = 1))

/-- Inserting the same erased list preserves equality of exact signed or unsigned profiles. -/
theorem profile_append_eq [DecidableEq X] {signed : Bool} {u v : List X}
    (h : profile signed u = profile signed v) (a : List X) :
    profile signed (a ++ u) = profile signed (a ++ v) := by
  funext x
  have hs := congrArg Prod.fst (congrFun h x)
  have hp := congrArg Prod.snd (congrFun h x)
  simp only [profile, List.count_append] at hs hp ⊢
  apply Prod.ext
  · simp only [decide_eq_decide] at hs ⊢
    omega
  · cases signed <;> simp only [Bool.false_and, Bool.true_and, decide_eq_decide] at hp ⊢
    omega

section Sector

variable {L A Y T : Type*} [Fintype Y] [DecidableEq L]

/-- Row Gram coefficient for one erased matrix unit, limited to a survivor event. -/
def sliceGram (ψ : L → A → Y → ℂ) (event : Y → Prop) (i j : L) (a b : A) : ℂ := by
  classical
  exact ∑ y, if event y then ψ i a y * conj (ψ j b y) else 0

/-- All erased matrix units tested jointly with a single exact survivor profile have
scalar compression. The profile may range over an infinite type. -/
def ScalarProfiles (ψ : L → A → Y → ℂ) (sig : Y → T) : Prop :=
  ∀ (a b : A) (t : T), ∃ d : ℂ, ∀ i j : L,
    sliceGram ψ (fun y ↦ sig y = t) i j a b = if i = j then d else 0

/-- Keep the full sector selected by the erased list and survivor profile. -/
def projectColumns (ψ : L → A → Y → ℂ) (sig : Y → T) (keep : A → T → Prop) :
    L → A → Y → ℂ := by
  classical
  exact fun i a y ↦ if keep a (sig y) then ψ i a y else 0

/-- Both reinsertions must pass the sector test. Summing the scalar profile
compressions then gives every erased matrix-unit compression in the projected code. -/
theorem project_scalar (ψ : L → A → Y → ℂ) (sig : Y → T) (keep : A → T → Prop)
    (h : ScalarProfiles ψ sig) :
    ∀ a b : A, ∃ d : ℂ, ∀ i j : L,
      sliceGram (projectColumns ψ sig keep) (fun _ ↦ True) i j a b =
        if i = j then d else 0 := by
  classical
  intro a b
  choose d hd using h a b
  let S := (Finset.univ.image sig).filter fun t ↦ keep a t ∧ keep b t
  refine ⟨∑ t ∈ S, d t, fun i j ↦ ?_⟩
  have he : sliceGram (projectColumns ψ sig keep) (fun _ ↦ True) i j a b =
      ∑ t ∈ S, sliceGram ψ (fun y ↦ sig y = t) i j a b := by
    simp only [sliceGram, projectColumns, ite_true]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : keep a (sig y) ∧ keep b (sig y)
    · rw [Finset.sum_eq_single (sig y)]
      · simp [hy.1, hy.2]
      · intro x _ hx
        simp [Ne.symm hx]
      · simp [S, hy]
    · have hz : sig y ∉ S := by simp [S, hy]
      have hm : ∀ t ∈ S, sig y ≠ t := by
        intro t ht eq
        exact hz (eq ▸ ht)
      rw [Finset.sum_eq_zero fun x hx ↦ by simp [hm x hx]]
      by_cases ha : keep a (sig y)
      · have hb : ¬ keep b (sig y) := fun hb ↦ hy ⟨ha, hb⟩
        simp [ha, hb]
      · simp [ha]
  rw [he]
  by_cases hij : i = j <;> simp [hd, hij]

end Sector

section Singleton

variable {L A B C T : Type*} [Fintype B] [Fintype C] [DecidableEq L]

/-- Scalar erased matrix units imply decoupling in the rank form. -/
theorem project_erasesA (ψ : Coefficients L A B C) (sig : B × C → T)
    (keep : A → T → Prop) (h : ScalarProfiles (fun i a p ↦ ψ i a p.1 p.2) sig) :
    ErasesA (fun i a b c ↦ projectColumns (fun i a p ↦ ψ i a p.1 p.2) sig keep i a (b, c)) := by
  classical
  choose d hd using project_scalar _ sig keep h
  refine ⟨Matrix.of d, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  simpa [sliceGram, Matrix.mul_apply, Matrix.conjTranspose_apply, cutA, repeatedBlock]
    using hd a b i j

variable [Fintype L] [Fintype A] {U : Type*}

/-- The two exact-profile presentations of a full sector permit use of the
Singleton bound on the same projected columns. -/
theorem singleton_after_project (ψ : Coefficients L A B C) (P : A → B → C → Prop)
    (sigA : B × C → T) (sigB : A × C → U) (keepA : A → T → Prop) (keepB : B → U → Prop)
    (ha : ∀ a b c, P a b c ↔ keepA a (sigA (b, c)))
    (hb : ∀ a b c, P a b c ↔ keepB b (sigB (a, c)))
    (hA : ScalarProfiles (fun i a p ↦ ψ i a p.1 p.2) sigA)
    (hB : ScalarProfiles (fun i b p ↦ ψ i p.1 b p.2) sigB)
    (hne : ∃ i a b c, P a b c ∧ ψ i a b c ≠ 0) :
    Fintype.card L ≤ Fintype.card C := by
  classical
  let φ : Coefficients L A B C := fun i a b c ↦ if P a b c then ψ i a b c else 0
  have hφ : φ ≠ 0 := by
    obtain ⟨i, a, b, c, hp, hn⟩ := hne
    intro hz
    exact hn (by simpa [φ, hp] using congrFun (congrFun (congrFun (congrFun hz i) a) b) c)
  apply singleton_by_ranks φ _ _ hφ
  · simpa only [projectColumns, ← ha, φ] using project_erasesA ψ sigA keepA hA
  · change ErasesA (fun i b a c ↦ if P a b c then ψ i a b c else 0)
    simpa only [projectColumns, swapAB, ← hb] using project_erasesA (swapAB ψ) sigB keepB hB

end Singleton

end TDCSG.Physics.CollectiveMemory

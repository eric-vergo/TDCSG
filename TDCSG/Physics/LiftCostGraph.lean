/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftCostBasic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Full-turn edits and the graph of inactive pairs

Read a word in multiplication order. A full turn at one block negates all
inputs except the two transported to its inactive sites by the remaining
suffix. The dual test for the resulting binary span is a graph coloring test.
-/

@[expose] public section

open Equiv TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock.LiftCost

abbrev V := Site → ZMod 2

/-- A unit vector in the binary mask space. -/
def basis (i : Site) : V := Pi.single i 1

def ends (b : Bool) : Site × Site := if b then (2, 3) else (4, 5)

/-- The two inputs inactive at the indicated disk after the suffix. -/
def edge (b : Bool) (w : Word) : Site × Site :=
  ((baseRun w)⁻¹ (ends b).1, (baseRun w)⁻¹ (ends b).2)

/-- One inactive pair per block in multiplication order. -/
def edges : Word → List (Site × Site)
  | [] => []
  | (b, _) :: w => edge b w :: edges w

/-- The binary column for one edit is the complement of an edge. -/
def column (e : Site × Site) : V := 1 + basis e.1 + basis e.2

def vector (S : Finset Site) : V := fun i ↦ if i ∈ S then 1 else 0

def decorate (b : Block) (a : ZMod 2) : Block :=
  (b.1, b.2 + if a = 0 then 0 else if b.1 then 2 else 4)

/-- Add either zero or one full turn inside each existing block. -/
inductive Edited : Word → Word → Prop
  | nil : Edited [] []
  | cons {u w : Word} (c : Block) (a : ZMod 2) (h : Edited u w) :
      Edited (decorate c a :: u) (c :: w)

theorem Edited.length {u w : Word} (h : Edited u w) : u.length = w.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem column_edge (b : Bool) (w : Word) (i : Site) :
    column (edge b w) i = if spinActive b (run w i) then 1 else 0 := by
  simp only [column, basis, edge, Pi.add_apply, Pi.one_apply, Pi.single_apply,
    Perm.eq_inv_iff_eq, baseRun_apply]
  generalize run w i = j
  revert b j
  decide +kernel

private theorem full_step (b : Block) (a : ZMod 2) (i : Site) :
    spinRun [decorate b a] (i, false) =
      spinRun [b] (i, decide (a ≠ 0) && spinActive b.1 i) := by
  have h : ∀ (c : Bool) (r : ZMod 2) (j : Site),
      (spinTurn c ^ (if r = 0 then 0 else if c then 2 else 4 : ℤ)) (j, false) =
      (j, decide (r ≠ 0) && spinActive c j) := by decide +kernel
  obtain ⟨b, k⟩ := b
  simp only [decorate, spinRun, mul_one, zpow_add, Perm.mul_apply, h]

private theorem decorated_step (b : Block) (a : ZMod 2) (i : Site) :
    run [decorate b a] i = run [b] i ∧
    sign [decorate b a] i = (sign [b] i ^^ (decide (a ≠ 0) && spinActive b.1 i)) := by
  have h := full_step b a i
  rw [spin_apply, spin_apply] at h
  simpa only [Prod.mk.injEq, Bool.xor_false] using h

theorem Edited.position {u w : Word} (h : Edited u w) : run u = run w := by
  induction h with
  | nil => rfl
  | @cons u w c a _ ih =>
    funext i
    change run [decorate c a] (run u i) = run [c] (run w i)
    rw [ih, (decorated_step c a _).1]

private theorem vector_step {u w : Word} (h : Edited u w) (b : Block) (a : ZMod 2) :
    vector (difference (decorate b a :: u) (b :: w)) =
      a • column (edge b.1 w) + vector (difference u w) := by
  funext i
  simp only [vector, difference, Finset.mem_filter, Finset.mem_univ, true_and,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, column_edge]
  rw [sign_cons, sign_cons b w, h.position, (decorated_step b a _).2]
  generalize sign [b] (run w i) = p
  generalize spinActive b.1 (run w i) = q
  generalize sign u i = r
  generalize sign w i = s
  revert a p q r s
  decide +kernel

/-- The span of all transported full turns in a fixed word. -/
def space (w : Word) := Submodule.span (ZMod 2) (column '' {e | e ∈ edges w})

private theorem span_iff (w : Word) (v : V) :
    v ∈ space w ↔ ∃ u, Edited u w ∧ vector (difference u w) = v := by
  induction w generalizing v with
  | nil =>
    constructor
    · intro h
      have hv : v = 0 := by simpa [space, edges] using h
      exact ⟨[], .nil, by simp [vector, difference, hv, funext_iff]⟩
    rintro ⟨u, hu, rfl⟩
    cases hu
    simp [space, edges, difference, vector, funext_iff]
  | cons b w ih =>
    obtain ⟨b, k⟩ := b
    have he : {e | e ∈ edges ((b, k) :: w)} = insert (edge b w) {e | e ∈ edges w} := by
      ext
      simp [edges]
    rw [space, he, Set.image_insert_eq, Submodule.mem_span_insert]
    constructor
    · rintro ⟨a, z, hz, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (ih z).mp hz
      exact ⟨_, .cons _ a hu, vector_step hu _ _⟩
    rintro ⟨u, hu, rfl⟩
    cases hu with
    | cons c a h =>
      exact ⟨a, _, (ih _).mpr ⟨_, h, rfl⟩, vector_step h _ a⟩

/-- Exact affine description on actual spin fibres. -/
theorem edited_iff (w : Word) (S : Finset Site) :
    (∃ u, Edited u w ∧ RelativeSpin u w S) ↔ vector S ∈ space w := by
  rw [span_iff]
  constructor
  · rintro ⟨u, h, hr⟩
    exact ⟨u, h, congrArg vector (relative_iff_difference.mp hr).2.symm⟩
  rintro ⟨u, h, he⟩
  refine ⟨u, h, relative_iff_difference.mpr ⟨h.position, ?_⟩⟩
  ext i
  have hi := congrFun he i
  by_cases hS : i ∈ S <;> by_cases hd : i ∈ difference u w <;> simp_all [vector]


/-- An even coloring must agree across each edge. An odd coloring must
give a proper bipartition. The sum is in the field with two elements. -/
def Compatible (w : Word) (c : V) : Prop :=
  ∀ e ∈ edges w, c e.1 + c e.2 = ∑ i, c i

private theorem vector_sum (S : Finset Site) : vector S = ∑ i ∈ S, basis i := by
  funext i
  simp [vector, basis, Pi.single_apply, Finset.sum_apply]

private theorem basis_sum : (1 : V) = ∑ i, basis i := by
  rw [← vector_sum]
  funext i
  simp [vector]

private theorem dual_compatible (w : Word) (f : Module.Dual (ZMod 2) V) :
    f ∈ (space w).dualAnnihilator ↔ Compatible w (fun i ↦ f (basis i)) := by
  have h : (∑ i, f (basis i)) = f 1 := by rw [basis_sum, map_sum]
  have eq (e : Site × Site) : f (column e) = 0 ↔
      f (basis e.1) + f (basis e.2) = ∑ i, f (basis i) := by
    rw [column, map_add, map_add, h]
    exact (by decide +kernel : ∀ x y z : ZMod 2, x + y + z = 0 ↔ y + z = x) _ _ _
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro hf e he
    exact (eq e).mp (hf _ (Submodule.subset_span ⟨e, he, rfl⟩))
  intro hc
  have hle : space w ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    exact (eq e).mpr (hc e he)
  exact fun _ hx ↦ hle hx

/-- A mask is realizable by edits precisely when every compatible coloring
has even weight on the selected input sites. -/
theorem coloring_iff (w : Word) (S : Finset Site) :
    (∃ u, Edited u w ∧ RelativeSpin u w S) ↔
      ∀ c : V, Compatible w c → ∑ i ∈ S, c i = 0 := by
  rw [edited_iff, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff, vector_sum]
  simp only [dual_compatible, map_sum]
  constructor
  · intro h c hc
    let f : Module.Dual (ZMod 2) V := ∑ i : Site, c i • LinearMap.proj i
    have hf : (fun i ↦ f (basis i)) = c := by
      funext i
      simp [f, basis, Pi.single_apply, LinearMap.sum_apply]
    rw [← hf] at hc ⊢
    exact h f hc
  exact fun h f ↦ h (fun i ↦ f (basis i))

/-- A single skeleton covers every possible spin lift iff its only compatible
binary colorings are constant. -/
theorem full_iff (w : Word) :
    (∀ S : Finset Site, Even S.card → ∃ u, Edited u w ∧ RelativeSpin u w S) ↔
      ∀ c : V, Compatible w c → ∀ i j, c i = c j := by
  simp only [coloring_iff]
  constructor
  · intro h c hc i j
    by_cases hij : i = j
    · rw [hij]
    have hp := h {i, j} (by simp [hij]) c hc
    rw [Finset.sum_pair hij] at hp
    exact (by decide +kernel : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ hp
  intro h S he c hc
  have h0 : (S.card : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp he)
  calc
    _ = ∑ _i ∈ S, c 0 := Finset.sum_congr rfl (fun i _ ↦ h c hc i 0)
    _ = 0 := by rw [Finset.sum_const, nsmul_eq_mul, h0, zero_mul]

end TDCSG.Physics.SharedClock.LiftCost

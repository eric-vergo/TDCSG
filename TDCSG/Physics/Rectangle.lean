/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.Holography
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Strong reconstruction on a finite pair of readout labels

The logical basis is the support of the pair of readouts. The two local
operator algebras are mutual commutants exactly for rectangular support.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TDCSG.Physics.Holography.Rectangle

variable {X A B : Type*}

/-- The occupied pairs of readout labels. -/
def support (a : X → A) (b : X → B) (u : A) (v : B) : Prop :=
  ∃ x, a x = u ∧ b x = v

/-- The logical basis indexed by occupied pairs. -/
abbrev Edge (S : A → B → Prop) := {p : A × B // S p.1 p.2}

variable (S : A → B → Prop)

/-- Jointly injective readouts identify the logical alphabet with the support. -/
def equivEdge (a : X → A) (b : X → B) (hi : Function.Injective (fun x ↦ (a x, b x))) :
    X ≃ Edge (support a b) :=
  Equiv.ofBijective (fun x ↦ ⟨(a x, b x), x, rfl, rfl⟩)
    ⟨fun _ _ h ↦ hi (congrArg Subtype.val h),
      fun ⟨⟨u, v⟩, h⟩ ↦ by
        obtain ⟨x, hx, hy⟩ := h
        exact ⟨x, Subtype.ext (Prod.ext hx hy)⟩⟩

/-- Two first-side labels have the same set of second-side neighbours. -/
def Twins (a c : A) : Prop := ∀ b, S a b ↔ S c b

theorem Twins.refl (a : A) : Twins S a a := fun _ ↦ Iff.rfl

theorem Twins.symm {a c : A} (h : Twins S a c) : Twins S c a := fun b ↦ (h b).symm

theorem Twins.trans {a c d : A} (h : Twins S a c) (h' : Twins S c d) :
    Twins S a d := fun b ↦ (h b).trans (h' b)

/-- Three occupied corners imply the fourth. -/
def Rectangular : Prop :=
  ∀ ⦃a c : A⦄ ⦃b d : B⦄, S a b → S a d → S c b → S c d

/-- Any two intersecting, nonempty rows are equal. -/
theorem rectangular_iff_twins :
    Rectangular S ↔ ∀ ⦃a c b⦄, S a b → S c b → Twins S a c := by
  constructor
  · intro h a c b hab hcb d
    exact ⟨fun had ↦ h hab had hcb, fun hcd ↦ h hcb hcd hab⟩
  · intro h a c b d hab had hcb
    exact (h hab hcb d).mp had

theorem rectangular_swap : Rectangular (Function.swap S) ↔ Rectangular S := by
  exact ⟨fun h _ _ _ _ hab had hcb ↦ h hab hcb had,
    fun h _ _ _ _ hab had hcb ↦ h hab hcb had⟩

open Classical in
/-- The isometry takes an occupied pair to its ambient product basis vector. -/
def encode : Matrix (A × B) (Edge S) ℂ :=
  of fun p x ↦ if p = x.val then 1 else 0

open Classical in
/-- The ambient operator `U ⊗ I`. -/
def liftLeft (U : Matrix A A ℂ) : Matrix (A × B) (A × B) ℂ :=
  of fun p q ↦ if p.2 = q.2 then U p.1 q.1 else 0

open Classical in
/-- Restriction of the first-side matrix entries to occupied pairs. -/
def act (U : Matrix A A ℂ) : Matrix (Edge S) (Edge S) ℂ :=
  of fun y x ↦ if y.val.2 = x.val.2 then U y.val.1 x.val.1 else 0

/-- The first-side matrix does not couple rows with different neighbourhoods. -/
def RespectsTwins (U : Matrix A A ℂ) : Prop :=
  ∀ ⦃a c⦄, ¬ Twins S a c → U a c = 0

/-- Candidate logical matrices, with one common matrix per class of twin rows. -/
def Left : Set (Matrix (Edge S) (Edge S) ℂ) :=
  {O | ∃ U, RespectsTwins S U ∧ O = act S U}

/-- Reconstruction requires the operator and its adjoint to work on the code. -/
def StrongLeft [Fintype A] [Fintype B] [Fintype (Edge S)]
    (O : Matrix (Edge S) (Edge S) ℂ) : Prop :=
  ∃ U : Matrix A A ℂ,
    liftLeft U * encode S = encode S * O ∧
      liftLeft U.conjTranspose * encode S = encode S * O.conjTranspose

/-- The readout algebras use the usual commutant in all logical matrices. -/
def commutant {E : Type*} [Fintype E] (T : Set (Matrix E E ℂ)) : Set (Matrix E E ℂ) :=
  {D | ∀ O ∈ T, O * D = D * O}

/-- Exchange the two readout banks. -/
def swapEdge : Edge S ≃ Edge (Function.swap S) where
  toFun x := ⟨x.val.swap, x.property⟩
  invFun x := ⟨x.val.swap, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The second-side version is the same reconstruction problem with the banks exchanged. -/
def Right : Set (Matrix (Edge S) (Edge S) ℂ) :=
  {O | Matrix.reindex (swapEdge S) (swapEdge S) O ∈ Left (Function.swap S)}

open Classical in
private theorem liftLeft_mul_encode [Fintype A] [Fintype B] (U : Matrix A A ℂ)
    (p : A × B) (x : Edge S) :
    (liftLeft U * encode S : Matrix (A × B) (Edge S) ℂ) p x = liftLeft U p x.val := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x.val]
  · simp [encode]
  · intro q _ hq
    simp [encode, hq]
  · simp

open Classical in
private theorem encode_mul [Fintype (Edge S)] (O : Matrix (Edge S) (Edge S) ℂ)
    (p : A × B) (x : Edge S) :
    (encode S * O) p x = if h : S p.1 p.2 then O ⟨p, h⟩ x else 0 := by
  rw [Matrix.mul_apply]
  split
  next hp =>
    rw [Finset.sum_eq_single ⟨p, hp⟩]
    · simp [encode]
    · intro q _ hq
      have hne : p ≠ q.val := fun h ↦ hq (Subtype.ext h.symm)
      simp [encode, hne]
    · simp
  next hp =>
    apply Finset.sum_eq_zero
    intro q _
    have hne : p ≠ q.val := fun h ↦ hp (h.symm ▸ q.property)
    simp [encode, hne]

open Classical in
private theorem act_conjTranspose (U : Matrix A A ℂ) :
    act S U.conjTranspose = (act S U).conjTranspose := by
  ext y x
  by_cases h : y.val.2 = x.val.2 <;> simp [act, h, eq_comm]

open Classical in
private theorem RespectsTwins.conjTranspose {U : Matrix A A ℂ} (h : RespectsTwins S U) :
    RespectsTwins S U.conjTranspose :=
  fun _ _ hn ↦ by simp [h (fun hh ↦ hn (Twins.symm S hh))]

/-- Both intertwiners are equivalent to a matrix within each twin class, repeated at
every neighbour of that class. -/
theorem strongLeft_iff [Fintype A] [Fintype B] [Fintype (Edge S)]
    (O : Matrix (Edge S) (Edge S) ℂ) : StrongLeft S O ↔ O ∈ Left S := by
  classical
  simp only [StrongLeft, Left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, h, hstar⟩
    have eqEntry (W : Matrix A A ℂ) (P : Matrix (Edge S) (Edge S) ℂ)
        (hh : liftLeft W * encode S = encode S * P) (p : A × B) (x : Edge S) :
        liftLeft W p x.val = if hp : S p.1 p.2 then P ⟨p, hp⟩ x else 0 := by
      simpa only [liftLeft_mul_encode S, encode_mul S] using congr_fun₂ hh p x
    refine ⟨U, ?_, ?_⟩
    · intro a c hn
      by_contra hz
      apply hn
      intro b
      constructor
      · intro hab
        by_contra hcb
        have he := eqEntry _ _ hstar (c, b) ⟨(a, b), hab⟩
        simp [liftLeft, hcb, hz] at he
      · intro hcb
        by_contra hab
        have he := eqEntry _ _ h (a, b) ⟨(c, b), hcb⟩
        simp [liftLeft, hab, hz] at he
    · ext y x
      simpa [liftLeft, act, y.property] using (eqEntry _ _ h y.val x).symm
  · rintro ⟨U, ht, rfl⟩
    have intertwine (W : Matrix A A ℂ) (hw : RespectsTwins S W) :
        liftLeft W * encode S = encode S * act S W := by
      ext p x
      rw [liftLeft_mul_encode S, encode_mul S]
      by_cases hp : S p.1 p.2
      · simp [hp, liftLeft, act]
      · rw [dite_eq_right hp]
        by_cases hb : p.2 = x.val.2
        · have hn : ¬ Twins S p.1 x.val.1 :=
            fun hh ↦ hp ((hh p.2).mpr (hb ▸ x.property))
          simp [liftLeft, hb, hw hn]
        · simp [liftLeft, hb]
    exact ⟨U, intertwine U ht, act_conjTranspose S U ▸ intertwine _ (ht.conjTranspose S)⟩

/-- A commutant matrix fixes the first label and acts by one matrix on the
common neighbouring labels of each twin class. -/
structure RowCommutant (D : Matrix (Edge S) (Edge S) ℂ) : Prop where
  fixes : ∀ y x : Edge S, y.val.1 ≠ x.val.1 → D y x = 0
  repeats :
    ∀ ⦃a c : A⦄ ⦃b d : B⦄ (hab : S a b) (had : S a d) (hcb : S c b) (hcd : S c d),
      Twins S a c → D ⟨(a, b), hab⟩ ⟨(a, d), had⟩ = D ⟨(c, b), hcb⟩ ⟨(c, d), hcd⟩

open Classical in
private theorem diagonal_left (f : A → ℂ) : diagonal (fun x : Edge S ↦ f x.val.1) ∈ Left S := by
  refine ⟨diagonal f, fun a c hn ↦ diagonal_apply_ne _ (fun he ↦ hn (he ▸ Twins.refl S a)), ?_⟩
  ext y x
  by_cases hb : y.val.2 = x.val.2
  · have he : y = x ↔ y.val.1 = x.val.1 :=
      ⟨fun h ↦ congrArg (fun p : Edge S ↦ p.val.1) h,
        fun h ↦ Subtype.ext (Prod.ext h hb)⟩
    simp [act, Matrix.diagonal_apply, hb, he]
  · have he : y ≠ x := fun h ↦ hb (congrArg (fun p : Edge S ↦ p.val.2) h)
    simp [act, Matrix.diagonal_apply, hb, he]

open Classical in
private theorem act_single_left {a c : A} (h : Twins S a c) :
    act S (Matrix.single a c (1 : ℂ)) ∈ Left S := by
  refine ⟨_, ?_, rfl⟩
  intro u v huv
  apply Matrix.single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact huv h

private theorem mul_apply_single_of_support {E : Type*} [Fintype E] (M N : Matrix E E ℂ)
    (y x z : E) (h : ∀ t ≠ z, M y t = 0 ∨ N t x = 0) :
    (M * N) y x = M y z * N z x := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · intro t _ ht
    rcases h t ht with hz | hz <;> simp [hz]
  · simp

variable [Fintype (Edge S)]

/-- Exact logical commutant of first-side reconstruction. -/
theorem mem_commutant_left_iff (D : Matrix (Edge S) (Edge S) ℂ) :
    D ∈ commutant (Left S) ↔ RowCommutant S D := by
  classical
  constructor
  · intro h
    constructor
    · intro y x hne
      let f (a : A) : ℂ := if a = y.val.1 then 1 else 0
      have he := congr_fun₂ (h _ (diagonal_left S f)) y x
      simpa [diagonal_mul, mul_diagonal, f, hne.symm] using he
    · intro a c b d hab had hcb hcd ht
      let U := act S (Matrix.single a c (1 : ℂ))
      let y : Edge S := ⟨(a, b), hab⟩
      let x : Edge S := ⟨(c, d), hcd⟩
      let p : Edge S := ⟨(c, b), hcb⟩
      let q : Edge S := ⟨(a, d), had⟩
      have h₁ : (U * D) y x = D p x := by
        rw [mul_apply_single_of_support U D y x p]
        · simp [U, act, y, p]
        · intro z hz
          left
          by_cases ha : c = z.val.1
          · have hb : b ≠ z.val.2 := fun hh ↦ hz (Subtype.ext (Prod.ext ha.symm hh.symm))
            simp [U, act, y, hb]
          · simp [U, act, y, Matrix.single_apply, ha]
      have h₂ : (D * U) y x = D y q := by
        rw [mul_apply_single_of_support D U y x q]
        · simp [U, act, x, q]
        · intro z hz
          right
          by_cases ha : a = z.val.1
          · have hb : z.val.2 ≠ d := fun hh ↦ hz (Subtype.ext (Prod.ext ha.symm hh))
            simp [U, act, x, hb]
          · simp [U, act, x, Matrix.single_apply, ha]
      exact (h₁.symm.trans ((congr_fun₂ (h U (act_single_left S ht)) y x).trans h₂)).symm
  · intro h O hO
    obtain ⟨U, hU, rfl⟩ := hO
    ext y x
    obtain ⟨⟨a, b⟩, hab⟩ := y
    obtain ⟨⟨c, d⟩, hcd⟩ := x
    by_cases ht : Twins S a c
    · have hcb := (ht b).mp hab
      have had := (ht d).mpr hcd
      let p : Edge S := ⟨(c, b), hcb⟩
      let q : Edge S := ⟨(a, d), had⟩
      rw [mul_apply_single_of_support _ _ _ _ p, mul_apply_single_of_support _ _ _ _ q]
      · simp only [act, Matrix.of_apply, ite_true, p, q]
        rw [h.repeats hab had hcb hcd ht, mul_comm]
      · intro z hz
        by_cases ha : a = z.val.1
        · have hb : z.val.2 ≠ d := fun hh ↦ hz (Subtype.ext (Prod.ext ha.symm hh))
          exact Or.inr (by simp [act, hb])
        · exact Or.inl (h.fixes _ _ ha)
      · intro z hz
        by_cases ha : z.val.1 = c
        · have hb : b ≠ z.val.2 := fun hh ↦ hz (Subtype.ext (Prod.ext ha hh.symm))
          exact Or.inl (by simp [act, hb])
        · exact Or.inr (h.fixes _ _ ha)
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      trans 0
      · apply Finset.sum_eq_zero
        intro z _
        by_cases ha : z.val.1 = c
        · simp [act, ha, hU ht]
        · rw [h.fixes _ _ ha, mul_zero]
      · symm
        apply Finset.sum_eq_zero
        intro z _
        by_cases ha : a = z.val.1
        · simp [act, ← ha, hU ht]
        · rw [h.fixes _ _ ha, zero_mul]

omit [Fintype (Edge S)] in
open Classical in
/-- Logical entries of the second-side algebra in the original basis order. -/
theorem mem_right_iff (O : Matrix (Edge S) (Edge S) ℂ) :
    O ∈ Right S ↔ ∃ U : Matrix B B ℂ, RespectsTwins (Function.swap S) U ∧
      ∀ y x : Edge S, O y x = if y.val.1 = x.val.1 then U y.val.2 x.val.2 else 0 := by
  change (∃ U, RespectsTwins (Function.swap S) U ∧
    Matrix.reindex (swapEdge S) (swapEdge S) O = act (Function.swap S) U) ↔ _
  constructor
  · rintro ⟨U, hU, he⟩
    exact ⟨U, hU, fun y x ↦ congr_fun₂ he (swapEdge S y) (swapEdge S x)⟩
  · rintro ⟨U, hU, he⟩
    refine ⟨U, hU, ?_⟩
    ext y x
    exact he ((swapEdge S).symm y) ((swapEdge S).symm x)

/-- The two local reconstructions commute, even when the support has missing corners. -/
theorem right_subset_commutant_left : Right S ⊆ commutant (Left S) := by
  intro O hO
  obtain ⟨U, -, hU⟩ := (mem_right_iff S O).mp hO
  apply (mem_commutant_left_iff S O).mpr
  constructor
  · intro y x hne
    simp [hU y x, hne]
  · intro a c b d hab had hcb hcd _
    rw [hU ⟨(a, b), hab⟩ ⟨(a, d), had⟩, hU ⟨(c, b), hcb⟩ ⟨(c, d), hcd⟩]
    simp

/-- The commutant can mix two columns in a single row class. If the columns
have different neighbours this operation cannot come from the second side. -/
theorem right_eq_commutant_left_iff :
    Right S = commutant (Left S) ↔ Rectangular S := by
  classical
  constructor
  · intro he a c b d hab had hcb
    let D : Matrix (Edge S) (Edge S) ℂ := of fun y x ↦
      if y.val.1 = x.val.1 ∧ Twins S y.val.1 a ∧ y.val.2 = d ∧ x.val.2 = b then 1 else 0
    have hD : D ∈ commutant (Left S) := by
      apply (mem_commutant_left_iff S D).mpr
      constructor
      · intro y x hn
        simp [D, hn]
      · intro u v i j hui huj hvi hvj ht
        have ht' : Twins S u a ↔ Twins S v a :=
          ⟨fun hs ↦ (ht.symm S).trans S hs, fun hs ↦ ht.trans S hs⟩
        simp [D, ht']
    obtain ⟨U, hU, hu⟩ := (mem_right_iff S D).mp (he ▸ hD)
    have hdb : U d b = 1 := by simpa [D, Twins.refl] using (hu ⟨(a, d), had⟩ ⟨(a, b), hab⟩).symm
    have ht : Twins (Function.swap S) d b := by
      by_contra hn
      exact one_ne_zero (hdb.symm.trans (hU hn))
    exact (ht c).mpr hcb
  · intro h
    apply Set.Subset.antisymm (right_subset_commutant_left S)
    intro D hD
    have hd := (mem_commutant_left_iff S D).mp hD
    let U : Matrix B B ℂ := of fun b d ↦
      if hbd : ∃ a, S a b ∧ S a d then
        D ⟨(hbd.choose, b), hbd.choose_spec.1⟩ ⟨(hbd.choose, d), hbd.choose_spec.2⟩ else 0
    apply (mem_right_iff S D).mpr
    refine ⟨U, ?_, ?_⟩
    · intro b d hn
      have hbd : ¬ ∃ a, S a b ∧ S a d := by
        rintro ⟨a, hab, had⟩
        exact hn ((rectangular_iff_twins (Function.swap S)).mp ((rectangular_swap S).mpr h) hab had)
      simp [U, hbd]
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩
      by_cases ha : a = c
      · subst c
        have hbd : ∃ v, S v b ∧ S v d := ⟨a, hab, hcd⟩
        have ht := (rectangular_iff_twins S).mp h hab hbd.choose_spec.1
        simpa [U, hbd] using hd.repeats hab hcd hbd.choose_spec.1 hbd.choose_spec.2 ht
      · simpa [ha] using hd.fixes ⟨(a, b), hab⟩ ⟨(c, d), hcd⟩ ha

/-- Complementary local operator algebras are mutual commutants exactly when
the support is a disjoint union of complete bipartite rectangles. -/
theorem mutual_commutants_iff :
    Right S = commutant (Left S) ∧ Left S = commutant (Right S) ↔ Rectangular S := by
  classical
  refine ⟨fun h ↦ (right_eq_commutant_left_iff S).mp h.1, fun h ↦ ⟨
    (right_eq_commutant_left_iff S).mpr h, ?_⟩⟩
  let e := swapEdge S
  let F := Fintype.ofEquiv (Edge S) e
  let _ : Fintype (Edge (Function.swap S)) := F
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have hswap (O : Matrix (Edge S) (Edge S) ℂ) :
      f O ∈ Right (Function.swap S) ↔ O ∈ Left S := by
    change Matrix.reindex (swapEdge (Function.swap S)) (swapEdge (Function.swap S))
      (Matrix.reindex e e O) ∈ Left S ↔ _
    rfl
  have hc (O : Matrix (Edge S) (Edge S) ℂ) :
      f O ∈ commutant (Left (Function.swap S)) ↔ O ∈ commutant (Right S) := by
    constructor
    · intro hO P hP
      apply f.injective
      simpa only [map_mul] using hO (f P) hP
    · intro hO P hP
      obtain ⟨Q, rfl⟩ := f.surjective P
      simpa only [map_mul] using congrArg f (hO Q hP)
  have he := (right_eq_commutant_left_iff (Function.swap S)).mpr ((rectangular_swap S).mpr h)
  ext O
  rw [← hswap O, he, hc O]

omit [Fintype (Edge S)] in
/-- Two edges are connected if one can walk between them by sharing vertices. -/
def Connected (y x : Edge S) : Prop :=
  Relation.ReflTransGen (fun p q : Edge S ↦ p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) y x

omit [Fintype (Edge S)] in
/-- Every component is a complete bipartite graph exactly when three corners
force the fourth. -/
theorem rectangular_iff_connected :
    Rectangular S ↔ ∀ y x : Edge S, Connected S y x → S y.val.1 x.val.2 := by
  constructor
  · intro h y x hyx
    have ht : Twins S y.val.1 x.val.1 := by
      induction hyx with
      | refl => exact Twins.refl S _
      | @tail u v _ huv hu =>
        apply hu.trans S
        rcases huv with he | he
        · rw [he]
          exact Twins.refl S _
        · exact (rectangular_iff_twins S).mp h u.property (he ▸ v.property)
    exact (ht _).mpr x.property
  · intro h a c b d hab had hcb
    let y : Edge S := ⟨(c, b), hcb⟩
    let z : Edge S := ⟨(a, b), hab⟩
    let x : Edge S := ⟨(a, d), had⟩
    have h₁ : Connected S y z := Relation.ReflTransGen.single (Or.inr rfl)
    have h₂ : Connected S z x := Relation.ReflTransGen.single (Or.inl rfl)
    exact h y x (h₁.trans h₂)

omit [Fintype (Edge S)] in
open Classical in
private theorem factors_of_constant_on_fibers {E F : Type*} (a : E → F) (f : E → ℂ)
    (h : ∀ x y, a x = a y → f x = f y) : ∃ g : F → ℂ, ∀ x, g (a x) = f x := by
  let g (v : F) := if hv : ∃ x, a x = v then f hv.choose else 0
  refine ⟨g, fun x ↦ ?_⟩
  have hx : ∃ y, a y = a x := ⟨x, rfl⟩
  simpa [g, hx] using h hx.choose x hx.choose_spec

omit [Fintype (Edge S)] in
open Classical in
/-- The common observables are precisely the diagonal functions constant on
connected components of the support. -/
theorem mem_both_iff (O : Matrix (Edge S) (Edge S) ℂ) :
    O ∈ Left S ∧ O ∈ Right S ↔
      ∃ f : Edge S → ℂ, O = diagonal f ∧ ∀ y x, Connected S y x → f y = f x := by
  constructor
  · rintro ⟨⟨U, -, hU⟩, hR⟩
    obtain ⟨V, -, hV⟩ := (mem_right_iff S O).mp hR
    refine ⟨O.diag, ?_, fun y x hyx ↦ ?_⟩
    · ext y x
      by_cases he : y = x
      · subst x
        simp
      · rw [diagonal_apply_ne _ he]
        by_cases ha : y.val.1 = x.val.1
        · have hb : y.val.2 ≠ x.val.2 := fun hb ↦ he (Subtype.ext (Prod.ext ha hb))
          simp [hU, act, hb]
        · simp [hV y x, ha]
    · induction hyx with
      | refl => rfl
      | @tail u v _ huv hu =>
        refine hu.trans ?_
        rcases huv with ha | hb
        · simp [Matrix.diag, hU, act, ha]
        · simp [Matrix.diag, hV u u, hV v v, hb]
  · rintro ⟨f, rfl, hf⟩
    obtain ⟨g, hg⟩ := factors_of_constant_on_fibers (fun x : Edge S ↦ x.val.1) f
      (fun _ _ he ↦ hf _ _ (Relation.ReflTransGen.single (Or.inl he)))
    obtain ⟨h, hh⟩ := factors_of_constant_on_fibers (fun x : Edge S ↦ x.val.2) f
      (fun _ _ he ↦ hf _ _ (Relation.ReflTransGen.single (Or.inr he)))
    refine ⟨?_, (mem_right_iff S _).mpr ⟨diagonal h, ?_, ?_⟩⟩
    · simpa only [hg] using diagonal_left S g
    · intro b d hn
      exact diagonal_apply_ne _ (fun he ↦ hn (he ▸ Twins.refl (Function.swap S) b))
    · intro y x
      by_cases ha : y.val.1 = x.val.1
      · have he : y = x ↔ y.val.2 = x.val.2 :=
          ⟨fun e ↦ congrArg (fun p : Edge S ↦ p.val.2) e, fun e ↦ Subtype.ext (Prod.ext ha e)⟩
        simp [diagonal_apply, ha, he, hh]
      · have he : y ≠ x := fun e ↦ ha (congrArg (fun p : Edge S ↦ p.val.1) e)
        simp [ha, he]

/-- The overlap of the algebras equals the intersection of their centers. -/
theorem mem_both_centers_iff (O : Matrix (Edge S) (Edge S) ℂ) :
    (O ∈ Left S ∧ O ∈ commutant (Left S)) ∧ (O ∈ Right S ∧ O ∈ commutant (Right S)) ↔
      O ∈ Left S ∧ O ∈ Right S := by
  refine ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, right_subset_commutant_left S h.2⟩, h.2, ?_⟩⟩
  intro P hP
  exact (right_subset_commutant_left S hP O h.1).symm

omit [Fintype (Edge S)] in
open Classical in
private theorem encode_conjTranspose_mul [Fintype A] [Fintype B]
    (P : Matrix (A × B) (Edge S) ℂ) (y x : Edge S) :
    ((encode S).conjTranspose * P : Matrix (Edge S) (Edge S) ℂ) y x = P y.val x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y.val]
  · simp [encode]
  · intro p _ hp
    simp [encode, hp]
  · simp

omit [Fintype (Edge S)] in
open Classical in
/-- The code record embeds the logical orthonormal basis isometrically. -/
theorem encode_isometry [Fintype A] [Fintype B] :
    (encode S).conjTranspose * encode S = 1 := by
  ext y x
  rw [encode_conjTranspose_mul S]
  simp [encode, Matrix.one_apply, Subtype.ext_iff]

omit [Fintype (Edge S)] in
/-- Compression gives the stated entry formula even if the ambient operator leaks. -/
theorem compress_left [Fintype A] [Fintype B] (U : Matrix A A ℂ) :
    (encode S).conjTranspose * (liftLeft U * encode S) = act S U := by
  ext y x
  rw [encode_conjTranspose_mul S, liftLeft_mul_encode S]
  rfl

omit [Fintype (Edge S)] in
/-- A missing fourth corner allows a compression that is not reconstructible
by any first-side operator. -/
theorem compressed_single_not_left [DecidableEq A] {a c : A} {b d : B}
    (hab : S a b) (hcb : S c b) (hcd : S c d) (had : ¬ S a d) :
    act S (Matrix.single a c (1 : ℂ)) ∉ Left S := by
  rintro ⟨U, hU, he⟩
  have hn : ¬ Twins S a c := fun ht ↦ had ((ht d).mpr hcd)
  have hh := congr_fun₂ he (⟨(a, b), hab⟩ : Edge S) (⟨(c, b), hcb⟩ : Edge S)
  simp [act, hU hn] at hh

omit [Fintype (Edge S)] in
/-- Strong reconstruction on the second bank in the exchanged product ordering. -/
theorem strongRight_iff [Fintype A] [Fintype B] [Fintype (Edge (Function.swap S))]
    (O : Matrix (Edge S) (Edge S) ℂ) :
    StrongLeft (Function.swap S) (Matrix.reindex (swapEdge S) (swapEdge S) O) ↔ O ∈ Right S :=
  strongLeft_iff (Function.swap S) _

end TDCSG.Physics.Holography.Rectangle

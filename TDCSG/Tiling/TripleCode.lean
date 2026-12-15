/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TripleCodeBasic

/-! # Logical information on a known set of erased addresses -/

@[expose] public noncomputable section

open TDCSG.Physics.Code TDCSG.Tiling.Distance
open scoped ComplexConjugate

namespace TDCSG.Tiling.TripleCode

variable {n : ℕ} (s : Finset (Addr n))

/-- The outcome obtained from one copy of each bit. -/
def readBit (r : Fin 3 → s) (e : s → Bool) : Bool := e (r 0) ^^ e (r 1) ^^ e (r 2)

private theorem branch_row (i : Bool) (e : s → Bool) (r : {j : Addr n // j ∉ s} → Bool)
    (h : branch (encode n) s i e r ≠ 0) :
    ∃ z, (table s).lost (i, z) = e ∧ (table s).kept (i, z) = r := by
  obtain ⟨z, hz⟩ := exists_mask i _ h
  rw [Equiv.eq_symm_apply] at hz
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

private theorem branch_read (r : Fin 3 → s) (hr : ∀ k, (r k).val.1 = k)
    (e : s → Bool) (u : {j : Addr n // j ∉ s} → Bool) (i : Bool)
    (h : branch (encode n) s i e u ≠ 0) : readBit s r e = i := by
  obtain ⟨z, rfl, _⟩ := branch_row s _ _ _ h
  have he (k : Fin 3) : (table s).lost (i, z) (r k) = bits (i, z) k :=
    congrArg (bits (i, z)) (hr k)
  rw [readBit, he, he, he]
  exact (by decide : ∀ i z, (bits (i, z) 0 ^^ bits (i, z) 1 ^^ bits (i, z) 2) = i) i z

/-- Any erased transversal supports both computational basis projectors exactly. -/
theorem logicalZ [NeZero n] (r : Fin 3 → s) (hr : ∀ k, (r k).val.1 = k) (b i j : Bool) :
    (∑ e, if readBit s r e = b then unitGram (encode n) s e e i j else 0) =
      if i = b ∧ j = b then 1 else 0 := by
  have he (e : s → Bool) (hne : readBit s r e ≠ i) :
      unitGram (encode n) s e e i j = 0 := by
    have hz : branch (encode n) s i e = 0 :=
      funext fun u ↦ by_contra fun h ↦ hne (branch_read s r hr e u i h)
    simp [unitGram, hz, overlap]
  by_cases hi : i = b
  · subst b
    rw [Finset.sum_congr rfl (g := fun e ↦ unitGram (encode n) s e e i j)
      (fun e _ ↦ by
        split_ifs with h
        · rfl
        · exact (he _ h).symm)]
    rw [sum_unitGram, isCode_encode]
    simp [eq_comm]
  simp only [hi, false_and, ite_false]
  exact Finset.sum_eq_zero fun e _ ↦ by
    split_ifs with h
    · exact he e (h ▸ Ne.symm hi)
    · rfl

/-- Complement the entries carrying bit `k` on an indexed register. -/
def flip {X : Type} (k : Fin 3) (idx : X → Fin 3) (e : X → Bool) : X → Bool :=
  fun x ↦ if idx x = k then !e x else e x

private theorem flip_twice {X : Type} (k : Fin 3) (idx : X → Fin 3) :
    Function.Involutive (flip k idx) := by
  intro e
  funext x
  by_cases h : idx x = k <;> simp [flip, h]

private theorem encode_flip (k : Fin 3) (i : Bool) (y : Addr n → Bool) :
    encode n (!i) (flip k Prod.fst y) = encode n i y := by
  let f := fun p : Bool × Mask ↦ (!p.1, twist k p.2)
  have hf : Function.Involutive f := by
    rintro ⟨b, z⟩
    simp [f, twist_twice]
  symm
  apply Fintype.sum_equiv (Function.Involutive.toPerm f hf)
  rintro ⟨b, z⟩
  have he : word n ((Function.Involutive.toPerm f hf) (b, z)) = flip k Prod.fst (word n (b, z)) :=
    funext fun j ↦ bits_twist k b z j.1
  have hi : ((Function.Involutive.toPerm f hf) (b, z)).1 = !b := rfl
  rw [he, hi]
  simp [(flip_twice k (Prod.fst : Addr n → Fin 3)).injective.eq_iff, ket]

private theorem branch_flip (k : Fin 3) (i : Bool) (e : s → Bool)
    (r : {j : Addr n // j ∉ s} → Bool) :
    branch (encode n) s (!i) (flip k (fun x ↦ x.val.1) e) (flip k (fun x ↦ x.val.1) r) =
      branch (encode n) s i e r := by
  let y := (Distance.split s (A := Bool)).symm (e, r)
  have h : Distance.split s y = (e, r) := Equiv.apply_symm_apply _ _
  have he : Distance.split s (flip k Prod.fst y) =
      (flip k (fun x : s ↦ x.val.1) e,
        flip k (fun x : {j : Addr n // j ∉ s} ↦ x.val.1) r) := by
    have h₁ : (Distance.split s y).1 = e := congrArg Prod.fst h
    have h₂ : (Distance.split s y).2 = r := congrArg Prod.snd h
    rw [← h₁, ← h₂]
    rfl
  unfold branch
  rw [← he, Equiv.symm_apply_apply, encode_flip]

/-- On one entire erased class a simultaneous bit flip acts as logical Pauli X. -/
theorem logicalX [NeZero n] (k : Fin 3) (hk : ∀ l, (k, l) ∈ s) (i j : Bool) :
    (∑ e, unitGram (encode n) s e (flip k (fun x ↦ x.val.1) e) i j) =
      if i = !j then 1 else 0 := by
  have he (e : s → Bool) :
      branch (encode n) s j (flip k (fun x ↦ x.val.1) e) = branch (encode n) s (!j) e := by
    funext r
    have hr : flip k (fun x ↦ x.val.1) r = r := by
      funext x
      have hne : x.val.1 ≠ k := fun h ↦
        x.property (show (x.val.1, x.val.2) ∈ s from h.symm ▸ hk x.val.2)
      simp [flip, hne]
    simpa only [Bool.not_not, hr] using branch_flip s k (!j) e r
  simp only [unitGram, he]
  exact (sum_unitGram (encode n) s i (!j)).trans (isCode_encode i (!j))

/-- Untouched class in the survivors implements a joint logical flip with the
erased register fixed. In particular the two lost basis states agree. -/
theorem lost_symmetry (hm : ∃ k, ∀ l, (k, l) ∉ s) (e f : s → Bool) (i j : Bool) :
    unitGram (encode n) s e f i j = unitGram (encode n) s e f (!i) (!j) := by
  obtain ⟨k, hk⟩ := hm
  have he (a : s → Bool) : flip k (fun x ↦ x.val.1) a = a := by
    funext x
    have hne : x.val.1 ≠ k := fun h ↦ hk x.val.2 (h ▸ x.property)
    simp [flip, hne]
  let t := flip k (fun x : {j : Addr n // j ∉ s} ↦ x.val.1)
  have h (a : s → Bool) (b : Bool) (r : {j : Addr n // j ∉ s} → Bool) :
      branch (encode n) s (!b) a (t r) = branch (encode n) s b a r := by
    simpa only [he] using branch_flip s k b a r
  apply Fintype.sum_equiv (Function.Involutive.toPerm t (flip_twice _ _))
  intro r
  exact congrArg₂ (· * ·) (congrArg conj (h e i r).symm) (h f j r).symm

/-- Basis states coincide on the erasure exactly when some bit class is untouched. -/
theorem lost_equal_iff [NeZero n] :
    (∀ e f, unitGram (encode n) s e f false false = unitGram (encode n) s e f true true) ↔
      ∃ k, ∀ l, (k, l) ∉ s := by
  refine ⟨fun h ↦ ?_, fun hm e f ↦ lost_symmetry s hm e f false false⟩
  by_contra! hn
  choose l hl using hn
  let r : Fin 3 → s := fun k ↦ ⟨(k, l k), hl k⟩
  have hr : ∀ k, (r k).val.1 = k := fun _ ↦ rfl
  have hz := logicalZ s r hr false false false
  simp only [h, logicalZ s r hr false true true] at hz
  simp at hz

/-- With one survivor per bit, opposite parities never share a surviving word. -/
theorem lost_cross (hr : ∀ k, ∃ l, (k, l) ∉ s) (e f : s → Bool) (i j : Bool) (hij : i ≠ j) :
    unitGram (encode n) s e f i j = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  by_cases hi : branch (encode n) s i e r = 0
  · simp [hi]
  by_cases hj : branch (encode n) s j f r = 0
  · simp [hj]
  obtain ⟨z, _, hz⟩ := branch_row s _ _ _ hi
  obtain ⟨w, _, hw⟩ := branch_row s _ _ _ hj
  exfalso
  apply hij
  suffices (i, z) = (j, w) from congrArg Prod.fst this
  apply bits_injective
  funext k
  obtain ⟨l, hl⟩ := hr k
  exact congrFun (hz.trans hw.symm) ⟨(k, l), hl⟩

theorem lost_cross_iff [NeZero n] :
    (∀ e f, unitGram (encode n) s e f false true = 0) ↔ ∀ k, ∃ l, (k, l) ∉ s := by
  refine ⟨fun h ↦ ?_, fun hr e f ↦ lost_cross s hr e f _ _ Bool.false_ne_true⟩
  by_contra! hn
  obtain ⟨k, hk⟩ := hn
  simpa [h] using logicalX s k hk false true

theorem recoverable_encode_iff [NeZero n] :
    Recoverable (encode n) s ↔ (∃ k, ∀ l, (k, l) ∉ s) ∧ ∀ k, ∃ l, (k, l) ∉ s := by
  rw [isCode_encode.recoverable_iff, detects_iff]
  constructor
  · intro h
    refine ⟨(lost_equal_iff s).mp fun e f ↦ ?_, (lost_cross_iff s).mp fun e f ↦ ?_⟩
    · obtain ⟨c, hc⟩ := h e f
      simp [hc]
    · obtain ⟨c, hc⟩ := h e f
      simp [hc]
  rintro ⟨hm, hr⟩ e f
  refine ⟨unitGram (encode n) s e f false false, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst j
    cases i
    · simp
    · simpa using ((lost_equal_iff s).mpr hm e f).symm
  simp [hij, lost_cross s hr e f i j hij]

theorem recoverable_iff (t : Finset Site) :
    Recoverable column t ↔
      (∃ k : Fin 3, ∀ l : Fin 3, (k, l) ∉ t) ∧ ∀ k : Fin 3, ∃ l : Fin 3, (k, l) ∉ t :=
  recoverable_encode_iff t


/-- The erased register itself can decode precisely when it has both a full
class and a transversal. Here the complement is thrown away. -/
theorem recoverable_compl_iff [NeZero n] :
    Recoverable (encode n) sᶜ ↔ (∃ k, ∀ l, (k, l) ∈ s) ∧ ∀ k, ∃ l, (k, l) ∈ s := by
  simp [recoverable_encode_iff]

/-- Every sufficiently small known loss is correctable. -/
theorem recoverable_of_card_lt [NeZero n] (h : s.card < min n 3) :
    Recoverable (encode n) s := by
  rw [recoverable_encode_iff]
  constructor
  · by_contra! hn
    choose l hl using hn
    have hi : Function.Injective (fun k ↦ (k, l k)) :=
      fun _ _ he ↦ congrArg Prod.fst he
    have ht := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s) (fun k ↦ (k, l k))
      (fun k _ ↦ hl k) hi.injOn
    simp only [Finset.card_univ, Fintype.card_fin] at ht
    omega
  intro k
  by_contra! hn
  have ht := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s) (fun l ↦ (k, l))
    (fun l _ ↦ hn l) (fun _ _ _ _ he ↦ congrArg Prod.snd he)
  simp only [Finset.card_univ, Fintype.card_fin] at ht
  omega

/-- The minimum obstruction is a whole class or one copy from each class. -/
theorem distance_encode [NeZero n] : distance (encode n) = min n 3 := by
  apply le_antisymm
  · apply le_min
    · let t : Finset (Addr n) := Finset.univ.image fun l ↦ (0, l)
      have ht : ¬ Detects (encode n) t := by
        rw [← isCode_encode.recoverable_iff, recoverable_encode_iff]
        rintro ⟨_, hr⟩
        obtain ⟨l, hl⟩ := hr 0
        exact hl (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
      exact (distance_le ht).trans (Finset.card_image_le.trans (by simp))
    let t : Finset (Addr n) := Finset.univ.image fun k ↦ (k, 0)
    have ht : ¬ Detects (encode n) t := by
      rw [← isCode_encode.recoverable_iff, recoverable_encode_iff]
      rintro ⟨⟨k, hk⟩, _⟩
      exact hk 0 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    exact (distance_le ht).trans (Finset.card_image_le.trans (by simp))
  obtain ⟨t, ht, hd⟩ := (isCode_encode (n := n)).exists_bad
  rw [← ht]
  exact le_of_not_gt fun h ↦ hd (recoverable_of_card_lt t h).detects

theorem distance_eq : distance column = 3 := distance_encode (n := 3)

theorem distance_le_vcDim : distance column ≤ family.vcDim := by
  apply isCode.distance_le_vcDim
  intro i y hy
  obtain ⟨p, hp⟩ := support i y hy
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, congrArg occupied (funext hp).symm⟩

/-- The eight selected words attain the binary support bound. -/
theorem vcDim : family.vcDim = 3 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    have he : 2 ^ t.card ≤ 8 := calc
      _ = t.powerset.card := by rw [Finset.card_powerset]
      _ ≤ family.card := by
        rw [← Finset.shatters_iff.mp (Finset.mem_shatterer.mp ht)]
        exact Finset.card_image_le
      _ ≤ 8 := Finset.card_image_le.trans (by simp)
    by_contra! hn
    have hlt : 8 < 2 ^ t.card := (by decide : 8 < (2 : ℕ) ^ 4).trans_le
      (Nat.pow_le_pow_right (by decide) hn)
    exact hlt.not_ge he
  exact distance_eq.ge.trans distance_le_vcDim


/-- Even changing all amplitudes cannot improve the distance on this support. -/
theorem distance_le_three {L : Type} [DecidableEq L] [Nontrivial L]
    {V : L → (Site → Bool) → ℂ} (hV : IsCode V)
    (h : ∀ i y, V i y ≠ 0 → ∃ p : Fin 3 → Bool, ∀ j : Site, y j = p j.1) :
    distance V ≤ 3 := by
  refine le_trans ?_ vcDim.le
  apply hV.distance_le_vcDim
  intro i y hy
  obtain ⟨p, hp⟩ := h i y hy
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, congrArg occupied (funext hp).symm⟩

/-- On the eight rows in the support, the logical Hadamard gives Shor's signed
products of three repetition states. Off these rows both columns vanish by `support`. -/
theorem shor_coeff (b : Bool) (p : Fin 3 → Bool) :
    let y := fun j : Site ↦ p j.1
    (column false y + (if b then -1 else 1) * column true y) / (Real.sqrt 2 : ℂ) =
      (∏ k, if b && p k then (-1 : ℂ) else 1) / (2 * (Real.sqrt 2 : ℂ)) := by
  obtain ⟨⟨i, a, c⟩, rfl⟩ := bits_surjective p
  have hs : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hu : uniform Mask = 1 / 2 := by norm_num [uniform, Mask, hs]
  let q := (i, a, c)
  change (encode 3 false (word 3 q) + _ * encode 3 true (word 3 q)) / _ = _
  rw [encode_word, encode_word, hu, Fin.prod_univ_three]
  cases i <;> cases a <;> cases c <;> cases b <;> norm_num [q, ket, bits] <;> ring

end TDCSG.Tiling.TripleCode

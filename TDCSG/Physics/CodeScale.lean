/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Code

/-!
# A family of cyclic memories correcting long bursts

Inflate each bit of the six-letter seeds to a block of length `m` and
repeat the period twice. The target is recovery after erasing any known
cyclic interval of at most `2 * m + 1` bits out of `12 * m`. The phase label
ranges over the `6 * m` shifts of one period. The erasure crosses at most
two boundaries in the shifted partition, so cyclic triple counts suffice.
-/

@[expose] public section

open scoped ComplexConjugate

namespace TDCSG.Physics.Code.Scale

variable {m : ℕ}

/-- A physical position in block order, with the offset varying fastest. -/
abbrev Wire (m : ℕ) := Fin 12 × Fin m

/-- A shift by a fine offset and a whole number of blocks. -/
abbrev Phase (m : ℕ) := Fin m × Fin 6

/-- A subset of the cyclic interval from `(j,t)` through `(j+2,t)` inclusive. -/
def Burst (S : Finset (Wire m)) (j : Fin 12) (t : Fin m) : Prop :=
  ∀ p ∈ S, (p.1 = j ∧ t ≤ p.2) ∨ p.1 = j + 1 ∨ (p.1 = j + 1 + 1 ∧ p.2 ≤ t)

/-- Index within a six-block period. -/
def block (j : Fin 12) : Fin 6 := ⟨j.val % 6, by omega⟩

private theorem block_next : ∀ j, block (j + 1) = block j + 1 := by decide

/-- Block crossed by adding the fine phase to the physical offset. -/
def carry (r k : Fin m) : Fin 6 := if m ≤ r.val + k.val then 1 else 0

/-- The doubled, inflated word in a specified phase. -/
def word (b : Bool) (i : Phase m) (p : Wire m) : Bool :=
  six b (i.2 + (block p.1 + carry i.1 p.2))

/-- Separate erased and surviving coordinates of the physical memory. -/
def table (S : Finset (Wire m)) :
    Patch Bool (Phase m) (S → Bool) ({p // p ∉ S} → Bool) where
  lost x p := word x.1 x.2 p.val
  kept x p := word x.1 x.2 p.val

private theorem visible : ∀ (j : Fin 12) (k : Fin 6),
    ∃ u : Fin 12, u ≠ j ∧ u ≠ j + 1 ∧ u ≠ j + 1 + 1 ∧ block u = k := by decide

private theorem all_blocks {S : Finset (Wire m)} {j t} (h : Burst S j t)
    {b c : Bool} {r s : Fin m} {q v : Fin 6}
    (he : (table S).kept (b, r, q) = (table S).kept (c, s, v)) (k : Fin m) :
    shift (six b) (q + carry r k) = shift (six c) (v + carry s k) := by
  funext l
  obtain ⟨u, hu, hu', hu'', hul⟩ := visible j l
  have hv : (u, k) ∉ S := by
    intro hm
    rcases h _ hm with hz | hz | hz
    · exact hu hz.1
    · exact hu' hz
    · exact hu'' hz.1
  have hh := congrFun he ⟨(u, k), hv⟩
  simp only [table, word, hul] at hh
  simpa only [shift, add_assoc, add_comm l] using hh

private theorem carry_injective [NeZero m] :
    Function.Injective (carry (m := m)) := by
  have step : ∀ a b : Fin m, a < b → carry a ≠ carry b := by
    intro a b hab he
    let k : Fin m := ⟨m - b.val, by omega⟩
    have ha : ¬ m ≤ a.val + k.val := by dsimp [k]; omega
    have hb : m ≤ b.val + k.val := by dsimp [k]; omega
    have ht := congrFun he k
    simp [carry, ha, hb] at ht
  intro a b he
  exact le_antisymm (le_of_not_gt fun h => step b a h he.symm)
    (le_of_not_gt fun h => step a b h he)

theorem Burst.unique [NeZero m] {S : Finset (Wire m)} {j t} (h : Burst S j t) :
    Function.Injective (table S).kept := by
  rintro ⟨b, r, q⟩ ⟨c, s, v⟩ he
  have hp (k : Fin m) : (b, q + carry r k) = (c, v + carry s k) :=
    six_necklace.separated (all_blocks h he k)
  have h0 := hp 0
  simp only [Prod.mk.injEq, carry, Fin.val_zero, add_zero, ite_false,
    not_le.mpr r.isLt, not_le.mpr s.isLt] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have hrs : r = s := carry_injective (funext fun k =>
    add_left_cancel (congrArg Prod.snd (hp k)))
  rw [hrs]

/-- A permutation matching the cyclic triples of 010110 with those of 011010. -/
private def matchTriple (b : Bool) : Equiv.Perm (Fin 6) :=
  if b then ((Equiv.swap 0 3).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2) else Equiv.refl _

private theorem matchTriple_spec : ∀ (b : Bool) (q d : Fin 6), d = 0 ∨ d = 1 ∨ d = 2 →
    six b (matchTriple b q + d) = six false (q + d) := by decide

private def alignTriple (a b : Bool) (u : Fin 6) : Equiv.Perm (Fin 6) :=
  ((Equiv.addRight u).trans ((matchTriple a).symm.trans (matchTriple b))).trans
    (Equiv.addRight u).symm

private theorem alignTriple_spec (a b : Bool) (u q d : Fin 6) (hd : d = 0 ∨ d = 1 ∨ d = 2) :
    six a (q + u + d) = six b (alignTriple a b u q + u + d) := by
  let x := (matchTriple a).symm (q + u)
  have ha : matchTriple a x = q + u := Equiv.apply_symm_apply _ _
  have hb : alignTriple a b u q + u = matchTriple b x :=
    (Equiv.addRight u).apply_symm_apply _
  rw [hb, matchTriple_spec b x d hd, ← matchTriple_spec a x d hd, ha]

private theorem adjacent {S : Finset (Wire m)} {j t} (h : Burst S j t)
    (p : S) (r : Fin m) :
    ∃ d : Fin 6, (d = 0 ∨ d = 1 ∨ d = 2) ∧
      block p.val.1 + carry r p.val.2 = block j + carry r t + d := by
  rcases h _ p.property with ⟨hj, ht⟩ | hj | ⟨hj, ht⟩
  · rw [hj]
    unfold carry
    split <;> split
    · exact ⟨0, .inl rfl, by simp⟩
    · exact ⟨1, .inr (.inl rfl), by simp⟩
    · omega
    · exact ⟨0, .inl rfl, by simp⟩
  · rw [hj, block_next]
    unfold carry
    split <;> split
    · exact ⟨1, .inr (.inl rfl), rfl⟩
    · exact ⟨2, .inr (.inr rfl), by simp [add_assoc]⟩
    · exact ⟨0, .inl rfl, rfl⟩
    · exact ⟨1, .inr (.inl rfl), by simp⟩
  · rw [hj, block_next, block_next]
    unfold carry
    split <;> split
    · exact ⟨2, .inr (.inr rfl), by rw [add_assoc (block j + 1)]; rfl⟩
    · omega
    · exact ⟨1, .inr (.inl rfl), by simp⟩
    · exact ⟨2, .inr (.inr rfl), by simp [add_assoc]⟩

/-- One permutation works simultaneously at every site in the burst. -/
theorem Burst.matching {S : Finset (Wire m)} {j t} (h : Burst S j t)
    (a b : Bool) : ∃ σ : Equiv.Perm (Phase m), ∀ i,
      (table S).lost (a, i) = (table S).lost (b, σ i) := by
  refine ⟨Equiv.prodCongrRight fun r => alignTriple a b (block j + carry r t), ?_⟩
  rintro ⟨r, q⟩
  funext p
  obtain ⟨d, hd, hp⟩ := adjacent h p r
  change six a (q + (block p.val.1 + carry r p.val.2)) =
    six b (alignTriple a b (block j + carry r t) q + (block p.val.1 + carry r p.val.2))
  rw [hp, ← add_assoc _ _ d, ← add_assoc _ _ d, alignTriple_spec a b _ _ d hd]

theorem Burst.correctable [NeZero m] {S : Finset (Wire m)} {j t} (h : Burst S j t) :
    (table S).Correctable where
  unique := h.unique
  counts := by
    intro a b e
    obtain ⟨σ, hσ⟩ := h.matching a b
    exact Fintype.card_congr (σ.subtypeEquiv fun i => by rw [hσ i])

/-- The full arc from `(j,t)` through `(j+2,t)`, allowing cyclic wraparound. -/
def arc (j : Fin 12) (t : Fin m) : Finset (Wire m) :=
  ({j} ×ˢ Finset.Ici t) ∪ ({j + 1} ×ˢ Finset.univ) ∪ ({j + 1 + 1} ×ˢ Finset.Iic t)

theorem arc_burst (j : Fin 12) (t : Fin m) : Burst (arc j t) j t := by
  intro p hp
  simpa only [arc, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_Ici, Finset.mem_Iic, Finset.mem_univ, and_true, or_assoc] using hp

theorem arc_card (j : Fin 12) (t : Fin m) : (arc j t).card = 2 * m + 1 := by
  have hn : j + 1 + 1 ≠ j :=
    (by decide : ∀ i : Fin 12, i + 1 + 1 ≠ i) j
  unfold arc
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp [Fin.card_Ici, Fin.card_Iic]
    omega
  · simp [Finset.disjoint_left]
  · simp [Finset.disjoint_left, hn]
noncomputable section

/-- The encoder on full bit strings, independent of the set of lost wires. -/
def encode (m : ℕ) (x : Bool → ℂ) (v : Wire m → Bool) : ℂ :=
  ∑ p : Bool × Phase m, if word p.1 p.2 = v then x p.1 * uniform (Phase m) else 0

theorem table_encode (S : Finset (Wire m)) (x : Bool → ℂ)
    (e : S → Bool) (r : {p // p ∉ S} → Bool) :
    (table S).encode x e r =
      encode m x ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)).symm (e, r)) := by
  apply Finset.sum_congr rfl
  intro p _
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)).apply_eq_iff_eq
    (x := word p.1 p.2), Equiv.apply_symm_apply]
  simp [table, and_comm]

/-- Recover all complex matrix entries after a known burst, including a burst
wrapping across the last and first blocks. -/
theorem Burst.recover [NeZero m] {S : Finset (Wire m)} {j t} (h : Burst S j t)
    (x y : Bool → ℂ) (b c : Bool) :
    h.correctable.decode false
      (Patch.Correctable.erase ((table S).encode x) ((table S).encode y)) b c =
      x b * conj (y c) :=
  h.correctable.recover false x y b c

end
end TDCSG.Physics.Code.Scale

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SingleExcitation
public import TDCSG.Walls.SyndromeBall

/-!
# One excitation under independent disk permutations

Place the vacuum and logical labels in one syndrome set. A different unknown
disk word can act in each position. The coherent decoder identifies each
surviving symbol and stores the images of the vacuum in the ancillary label.
-/

@[expose] public noncomputable section

open scoped lp InnerProductSpace
open TDCSG.Supercritical TDCSG.InfiniteErasure.SingleExcitation

namespace TDCSG.InfiniteErasure.DiskExcitation

variable {m n N : ℕ} {r : ℝ} {A : Set ℂ}

/-- Exact physical site labels. The decoder has access to the placement
but does not know the disk words applied to individual positions. -/
structure Placement (m n : ℕ) (r : ℝ) where
  site : Label ↪ ℂ
  collision : ∀ (g h : GG m n r r) (a b : Label),
    g.val (site a) = h.val (site b) ↔ a = b ∧ g.val (site none) = h.val (site none)

/-- Any injective placement into a syndrome set has the required collision rule. -/
def ofSyndromeSet (hs : SyndromeSet m n r A) (s : Label ↪ ℂ) (h : ∀ a, s a ∈ A) :
    Placement m n r where
  site := s
  collision g k a b := by
    rw [hs g k (s a) (h a) (s b) (h b) (s none) (h none), s.injective.eq_iff]

theorem exists_placement (h : Admissible m n) (hr : 0 < r) (ht : r < superRadius m n) :
    ∃ P : Placement m n r, ∀ a, P.site a ∈ openUnion r := by
  obtain ⟨x, δ, hδ, hb, hs⟩ := (exists_syndrome_ball_iff h hr).mpr ht
  have hi := infinite_of_mem_nhds x (Metric.ball_mem_nhds x hδ)
  let s : Label ↪ ℕ := ⟨fun a ↦ a.elim 0 Nat.succ, by
    intro a b
    cases a <;> cases b <;> simp⟩
  let f := s.trans hi.natEmbedding
  refine ⟨ofSyndromeSet hs (f.trans (Function.Embedding.subtype _)) (fun a ↦ (f a).property),
    fun a ↦ hb (f a).property⟩

section Encoding

variable {I J : Type*} [DecidableEq J]

theorem ket_orthonormal (f : I → J) (hf : Function.Injective f) :
    Orthonormal ℂ (fun i ↦ ket (f i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [inner_ket, hf.eq_iff]

/-- Extend an injection on labels to an isometry on all amplitudes. -/
def relabel (f : I → J) (hf : Function.Injective f) : ℓ²(I, ℂ) →ₗᵢ[ℂ] ℓ²(J, ℂ) :=
  (ket_orthonormal f hf).orthogonalFamily.linearIsometry

variable [DecidableEq I] in
theorem relabel_ket (f : I → J) (hf : Function.Injective f) (i : I) :
    relabel f hf (ket i) = ket (f i) := by
  rw [relabel, ket, OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply, one_smul]

/-- Physical tuple before any errors. -/
def physical (P : Placement m n r) (x : Fin N → Label) (k : Fin N) : ℂ := P.site (x k)

theorem physical_injective (P : Placement m n r) :
    Function.Injective (physical P (N := N)) :=
  fun _ _ he ↦ funext fun k ↦ P.site.injective (congrFun he k)

/-- Ideal physical encoder, independent of the error and loss position. -/
def encoder (P : Placement m n r) (hN : 0 < N) :
    ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(Fin N → ℂ, ℂ) :=
  (relabel (physical P) (physical_injective P)).comp (SingleExcitation.encoder hN)

/-- Each register may undergo its own disk permutation. -/
def permute (g : Fin N → GG m n r r) (x : Fin N → ℂ) (k : Fin N) : ℂ :=
  (g k).val (x k)

theorem permute_injective (g : Fin N → GG m n r r) : Function.Injective (permute g) :=
  fun _ _ he ↦ funext fun k ↦ (g k).val.injective (congrFun he k)

/-- The induced action on the full physical Hilbert space. -/
def error (g : Fin N → GG m n r r) : ℓ²(Fin N → ℂ, ℂ) →ₗᵢ[ℂ] ℓ²(Fin N → ℂ, ℂ) :=
  relabel (permute g) (permute_injective g)

theorem error_ket (g : Fin N → GG m n r r) (x : Fin N → ℂ) :
    error g (ket x) = ket (fun k ↦ (g k).val (x k)) :=
  relabel_ket _ _ _

/-- An excited basis tuple with the independently corrupted physical sites. -/
def excited (P : Placement m n r) (g : Fin N → GG m n r r) (k : Fin N) (j : ℕ) :
    Fin N → ℂ := permute g (physical P (spot k j))

theorem columns_error (P : Placement m n r) (hN : 0 < N) (g : Fin N → GG m n r r)
    (j : ℕ) : columns ((error g).comp (encoder P hN)) j =
      scale N • ∑ k : Fin N, ket (excited P g k j) := by
  change error g (relabel (physical P) (physical_injective P)
    (columns (SingleExcitation.encoder hN) j)) = _
  rw [columns_encoder, encode, map_smul, map_sum, map_smul, map_sum]
  simp only [relabel_ket, error_ket]
  rfl

end Encoding

/-- A success tag holds the position and the vector of vacuum images.
Failure retains the entire survivor tuple. -/
abbrev Tag (N : ℕ) := (Fin N × (Fin N → ℂ)) ⊕ (Fin N → ℂ)

abbrev Ancilla (N : ℕ) := ℓ²(Tag N, ℂ)

variable (P : Placement m n r) (g : Fin N → GG m n r r)

/-- The ancilla contains no information about the erased position's disk word.
Its entry there is padded by zero. -/
def syndrome (i : Fin N) : Fin N → ℂ :=
  Decoder.insert i 0 fun l ↦ (g l).val (P.site none)

/-- Survivor tuple for an excitation initially at `k`. -/
def surviving (i k : Fin N) (j : ℕ) : Survivors i ℂ :=
  fun l ↦ excited P g k j l.val

/-- A candidate explanation for an observed one-excitation tuple. -/
abbrev Explanation (m n : ℕ) (r : ℝ) (i : Fin N) :=
  (Fin N → GG m n r r) × {k : Fin N // k ≠ i} × ℕ

def explains (i : Fin N) (y : Survivors i ℂ) (e : Explanation m n r i) : Prop :=
  y = surviving P e.1 i e.2.1.val e.2.2

/-- All possible explanations agree on the excitation location, logical
label and each surviving vacuum image. -/
theorem unique_readout {i : Fin N} {y : Survivors i ℂ} {e f : Explanation m n r i}
    (he : explains P i y e) (hf : explains P i y f) :
    e.2 = f.2 ∧ syndrome P e.1 i = syndrome P f.1 i := by
  have ht (l : {k : Fin N // k ≠ i}) :
      spot e.2.1.val e.2.2 l.val = spot f.2.1.val f.2.2 l.val ∧
      (e.1 l).val (P.site none) = (f.1 l).val (P.site none) := by
    apply (P.collision _ _ _ _).mp
    exact congrFun (Eq.trans (Eq.symm he) hf) l
  refine ⟨?_, congrArg (Decoder.insert i 0) (funext fun l ↦ (ht l).2)⟩
  have h := (ht e.2.1).1
  rw [spot_self, spot] at h
  split at h
  · rename_i hk
    exact Prod.ext (Subtype.ext hk) (Option.some.inj h)
  · contradiction

open Classical in
/-- Classify a survivor tuple without knowing which words were applied. -/
def readout (i : Fin N) (y : Survivors i ℂ) : Option ℕ × Tag N :=
  if h : ∃ e, explains P i y e then
    (some h.choose.2.2, .inl (h.choose.2.1.val, syndrome P h.choose.1 i))
  else (none, .inr (Decoder.insert i 0 y))

theorem readout_survives (i k : Fin N) (hk : k ≠ i) (j : ℕ) :
    readout P i (surviving P g i k j) = (some j, .inl (k, syndrome P g i)) := by
  let e : Explanation m n r i := (g, ⟨k, hk⟩, j)
  have he : explains P i (surviving P g i k j) e := rfl
  have h := Exists.intro e he
  obtain ⟨h₁, h₂⟩ := unique_readout P h.choose_spec he
  rw [readout, dite_eq_left h, h₁, h₂]

theorem readout_lost (i : Fin N) (j : ℕ) :
    readout P i (surviving P g i i j) = (none, .inr (syndrome P g i)) := by
  have he (l : {k : Fin N // k ≠ i}) : spot i j l.val = none := by simp [spot, l.property]
  have hn : ¬ ∃ e, explains P i (surviving P g i i j) e := by
    rintro ⟨e, h⟩
    have h' := (P.collision (g e.2.1) (e.1 e.2.1) (spot i j e.2.1.val)
      (spot e.2.1.val e.2.2 e.2.1.val)).mp (congrFun h e.2.1)
    simp [he] at h'
  rw [readout, dite_eq_right hn]
  have h : surviving P g i i j =
      fun l : {k : Fin N // k ≠ i} ↦ (g l).val (P.site none) := by
    funext l
    simp only [surviving, excited, permute, physical, he]
  rw [h, syndrome]

theorem readout_injective (i : Fin N) : Function.Injective (readout P i) := by
  intro x y he
  unfold readout at he
  split at he <;> rename_i hx <;> split at he <;> rename_i hy
  · simp only [Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq] at he
    have hs := Decoder.insert_injective i 0 he.2.2
    have ha := hx.choose_spec
    have hb := hy.choose_spec
    unfold explains at ha hb
    rw [ha, hb]
    funext l
    apply (P.collision _ _ _ _).mpr
    exact ⟨congrFun (spot_eq_iff.mpr ⟨he.2.1, he.1⟩) l.val, congrFun hs l⟩
  · simp at he
  · simp at he
  · exact Decoder.insert_injective i 0 (by simpa using he)

def tagged (z : Option ℕ × Tag N) : ℓ²(Option ℕ, Ancilla N) :=
  lp.single 2 z.1 (ket z.2)

theorem tagged_orthonormal (N : ℕ) : Orthonormal ℂ (tagged (N := N)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨j, a⟩ ⟨t, b⟩
  by_cases h : j = t
  · subst t
    simp [tagged, lp.inner_single_left, inner_ket]
  · simp [tagged, lp.inner_single_left, h]

/-- A coherent decoder on the full survivor space. Its only parameters are
the placement, total number of registers and known lost position. -/
def decoder (N : ℕ) : Decoder N ℂ (Ancilla N) := fun i ↦
  ((tagged_orthonormal N).comp (readout P i)
    (readout_injective P i)).orthogonalFamily.linearIsometry

theorem decoder_ket (i : Fin N) (y : Survivors i ℂ) :
    decoder P N i (ket y) = tagged (readout P i y) := by
  rw [ket, decoder, OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply, one_smul]
  rfl

theorem decoder_ket_survives (i k : Fin N) (hk : k ≠ i) (j : ℕ) :
    decoder P N i (ket (surviving P g i k j)) =
      tagged (some j, .inl (k, syndrome P g i)) := by
  rw [decoder_ket, readout_survives P g i k hk]

theorem decoder_ket_lost (i : Fin N) (j : ℕ) :
    decoder P N i (ket (surviving P g i i j)) = tagged (none, .inr (syndrome P g i)) := by
  rw [decoder_ket, readout_lost]

end TDCSG.InfiniteErasure.DiskExcitation

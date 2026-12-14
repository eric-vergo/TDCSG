/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinKLSign
public import TDCSG.Walls.SpinSites
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The one-register spin threshold

In the first moving-frame line, allow all lifted errors and arbitrary
square-summable codewords supported on the union of the closed disks.
Any alphabet that embeds into the plane works below the universal
infinitude radius. Above it no qubit works. At orders five, seven and ten
the obstruction includes equality.
-/

@[expose] public noncomputable section

open Set Metric TDCSG.Family TDCSG.Supercritical TDCSG.InfiniteErasure.SingleExcitation

namespace TDCSG.SpinKL

variable {n : ℕ} {r : ℝ} {ι : Type*} {C : ι → Site} {p : ℂ}

/-- A family of logical basis vectors in one register obeying the exact
spin Knill–Laflamme equations on the closed union. -/
def ExistsCode (ι : Type*) (hn : n ≠ 0) (hr : 0 < r) : Prop :=
  ∃ C : ι → Site, Supported (closedUnion r) C ∧ KL hn hr C

/-- Below the threshold one may even take one distinct point ket for each
complex number. The support restriction uses the ordinary closed disks. -/
theorem existsCode_of_lt_superRadius (hn : Admissible n n) (hr : 0 < r)
    (hlt : r < superRadius n n) (e : ι ↪ ℂ) :
    ExistsCode ι (by linarith [hn.left_le] : n ≠ 0) hr := by
  obtain ⟨z, δ, hδ, hb, hs, he⟩ := (exists_spinSites_ball_iff hn hr).mpr hlt
  let b : ℂ ≃ₜ ball z δ :=
    Homeomorph.unitBall.trans (OpenPartialHomeomorph.unitBallBall z δ hδ).toHomeomorphSourceTarget
  let f := (e.trans b.toEquiv.toEmbedding).trans (Function.Embedding.subtype _)
  have hf : range f ⊆ ball z δ := by
    rintro _ ⟨i, rfl⟩
    exact (b (e i)).property
  refine ⟨fun i ↦ ket (f i), supported_ket ((hf.trans hb).trans (openUnion_subset_closedUnion r)),
    kl_ket _ _ (f := f) ?_ ?_⟩
  · exact fun g h x hx y hy w hw ↦ hs g h x (hf hx) y (hf hy) w (hf hw)
  · exact fun i j ↦ he _ (b (e i)).property _ (b (e j)).property

variable [Nontrivial ι]

/-- At the first critical radius every site of infinite orbit must have
zero amplitude, even if other occupied sites have finite orbits. -/
theorem KL.zero_of_critical_infinite {hn : n ≠ 0} {hr : 0 < criticalRadius n}
    (h : KL hn hr C) (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (i : ι) : C i p = 0 :=
  h.zero_of_unique (fun _ hne he ↦ hne (eq_of_diskTestSignature_eq_of_infinite_orbit hp he)) i

/-- Tenfold spin codes cannot occupy any site in the active core from
the overlap threshold onward, including when other sites are available. -/
theorem KL.zero_ten_active {hr : 0 < r} (h : KL (by decide : 10 ≠ 0) hr C)
    (hu : overlapSuperRadius 10 10 ≤ r) (hp : p ∈ activeCore 10 10 r) (i : ι) :
    C i p = 0 :=
  h.zero_of_unique (fun _ ↦ diskTestSignature_ne_ten_active hu hp) i

private theorem not_existsCode_of_separated {hn : n ≠ 0} {hr : 0 < r}
    (he : ∀ ⦃p q : ℂ⦄, p ∈ closedUnion r → p ≠ q →
      diskTestSignature n r p ≠ diskTestSignature n r q) : ¬ ExistsCode ι hn hr := by
  rintro ⟨D, hs, h⟩
  exact not_kl_of_injOn hs (fun _ hp _ _ heq ↦ by_contra fun hne ↦ he hp hne heq) h

/-- Above the threshold even two logical columns are impossible, with no
restriction on the cardinality of their union of supports. -/
theorem not_existsCode_of_superRadius_lt (ι : Type*) [Nontrivial ι]
    (hn : Admissible n n) (hr : 0 < r) (hlt : superRadius n n < r) :
    ¬ ExistsCode ι (by linarith [hn.left_le] : n ≠ 0) hr :=
  not_existsCode_of_separated (fun _ _ ↦ diskTestSignature_ne_of_superRadius_lt hn hlt)

/-- At all admissible equal orders the two strict ranges are exact. -/
theorem existsCode_iff_of_ne (hn : Admissible n n) (hr : 0 < r) (hne : r ≠ superRadius n n)
    (e : ι ↪ ℂ) : ExistsCode ι (by linarith [hn.left_le] : n ≠ 0) hr ↔ r < superRadius n n := by
  refine ⟨fun h ↦ ?_, fun h ↦ existsCode_of_lt_superRadius hn hr h e⟩
  exact lt_of_not_ge fun hle ↦ not_existsCode_of_superRadius_lt ι hn hr (hle.lt_of_ne hne.symm) h

private theorem existsCode_iff_of_separated (hn : Admissible n n) (hr : 0 < r) (e : ι ↪ ℂ)
    (he : superRadius n n ≤ r → ∀ ⦃p q : ℂ⦄, p ∈ closedUnion r → p ≠ q →
      diskTestSignature n r p ≠ diskTestSignature n r q) :
    ExistsCode ι (by linarith [hn.left_le] : n ≠ 0) hr ↔ r < superRadius n n :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦ not_existsCode_of_separated (he hle) h,
    fun h ↦ existsCode_of_lt_superRadius hn hr h e⟩

theorem existsCode_iff_five (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by decide : 5 ≠ 0) hr ↔ r < superRadius 5 5 :=
  existsCode_iff_of_separated (by unfold Admissible; decide) hr e
    (fun h _ _ ↦ diskTestSignature_ne_five h)

theorem existsCode_iff_seven (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by decide : 7 ≠ 0) hr ↔ r < superRadius 7 7 :=
  existsCode_iff_of_separated (by unfold Admissible; decide) hr e
    (fun h _ _ ↦ diskTestSignature_ne_seven h)

theorem existsCode_iff_ten (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by decide : 10 ≠ 0) hr ↔ r < superRadius 10 10 :=
  existsCode_iff_of_separated (by unfold Admissible; decide) hr e
    (fun h _ _ ↦ diskTestSignature_ne_ten h)

end TDCSG.SpinKL

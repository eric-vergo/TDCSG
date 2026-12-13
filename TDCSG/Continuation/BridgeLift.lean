/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticSection

/-!
# The graph of analytic continuation

The graph on germs induced by analytic paths is single-valued in both directions.
It is closed under pointwise addition and multiplication. The proofs use only
the local sheet description of the topology and uniqueness of lifts.
-/

@[expose] public section

open Filter Set Topology TDCSG.Continuation.Element

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

variable {x y z : ℂ} {γ : Path x y} {δ : Path y z} {a a' : Germ (𝓝 x) ℂ}
  {b b' : Germ (𝓝 y) ℂ} {c : Germ (𝓝 z) ℂ}

/-- A single analytic path witnesses the relationship between the two endpoint germs. -/
def Lift (γ : Path x y) (a : Germ (𝓝 x) ℂ) (b : Germ (𝓝 y) ℂ) : Prop :=
  ∃ (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y),
    (f : Germ (𝓝 x) ℂ) = a ∧ (g : Germ (𝓝 y) ℂ) = b ∧
    ∃ s : Path (of hf) (of hg), ∀ t, (s t).base = γ t

theorem Lift.unique (h : Lift γ a b) (h' : Lift γ a b') : b = b' := by
  obtain ⟨f, g, hf, hg, rfl, rfl, s, hs⟩ := h
  obtain ⟨u, v, hu, hv, he, rfl, t, ht⟩ := h'
  have h₀ : s 0 = t 0 := s.source.trans
    (((of_eq_iff (hf := hu) (hg := hf)).mpr (Germ.coe_eq.mp he)).symm.trans t.source.symm)
  have he' := lift_unique s.continuous t.continuous
    (funext fun w ↦ (hs w).trans (ht w).symm) h₀
  exact Germ.coe_eq.mpr (of_eq_iff.mp (s.target.symm.trans ((congrFun he' 1).trans t.target)))

theorem Lift.symm (h : Lift γ a b) : Lift γ.symm b a := by
  obtain ⟨f, g, hf, hg, rfl, rfl, s, hs⟩ := h
  exact ⟨g, f, hg, hf, rfl, rfl, s.symm, fun t ↦ hs _⟩

theorem Lift.trans (h : Lift γ a b) (h' : Lift δ b c) : Lift (γ.trans δ) a c := by
  obtain ⟨f, g, hf, hg, rfl, rfl, s, hs⟩ := h
  obtain ⟨u, v, hu, hv, he, rfl, t, ht⟩ := h'
  have he' : of hg = of hu := (of_eq_iff.mpr (Germ.coe_eq.mp he)).symm
  refine ⟨f, v, hf, hv, rfl, rfl, s.trans (t.cast he' rfl), fun w ↦ ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hs _
  · exact ht _

private theorem of_congr {f : ℂ → ℂ} (h : x = y) (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ f y) : of hf = of hg := by subst y; rfl

theorem entire (γ : Path x y) {f : ℂ → ℂ} (hf : ∀ w, AnalyticAt ℂ f w) :
    Lift γ f f := by
  have ha : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf z
  refine ⟨f, f, hf _, hf _, rfl, rfl, ?_, ?_⟩
  · exact ⟨⟨fun t ↦ of (hf (γ t)), (continuous_sectionOf ha).comp
      (γ.continuous.subtype_mk (fun _ ↦ mem_univ _))⟩,
      of_congr γ.source _ _, of_congr γ.target _ _⟩
  · exact fun _ ↦ rfl

private theorem rep {e : Element} (h : e.base = x) :
    ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f x), e = of hf := by
  subst x
  exact e.exists_rep

private theorem rep_near {e d : Element} (s : Path e d) {f : ℂ → ℂ} {t : unitInterval}
    (hf : AnalyticAt ℂ f (γ t)) (hs : s t = of hf) (hb : ∀ u, (s u).base = γ u) :
    ∀ᶠ u in 𝓝 t, ∃ h : AnalyticAt ℂ f (γ u), s u = of h := by
  have hm : s t ∈ sheet f univ := hs.symm ▸ (show of hf ∈ sheet f univ from
    ⟨mem_univ _, hf, rfl⟩)
  filter_upwards [s.continuous.continuousAt.eventually
    ((isOpen_sheet _ isOpen_univ).eventually_mem hm)] with u hu
  obtain ⟨h, he⟩ := hu.2
  have h' : AnalyticAt ℂ f (γ u) := hb u ▸ h
  exact ⟨h', (congrArg (Element.mk (s u).base) he).trans (of_congr (hb u) h h')⟩

/-- A pointwise binary operation preserving analyticity acts on simultaneous lifts. -/
theorem Lift.map₂ (h : Lift γ a b) (h' : Lift γ a' b') (op : ℂ → ℂ → ℂ)
    (hop : ∀ {w : ℂ} {f g : ℂ → ℂ}, AnalyticAt ℂ f w → AnalyticAt ℂ g w →
      AnalyticAt ℂ (fun z ↦ op (f z) (g z)) w) :
    Lift γ (Germ.map₂ op a a') (Germ.map₂ op b b') := by
  obtain ⟨f, g, hf, hg, rfl, rfl, s, hs⟩ := h
  obtain ⟨u, v, hu, hv, rfl, rfl, t, ht⟩ := h'
  choose F hF hs' using fun w ↦ rep (hs w)
  choose G hG ht' using fun w ↦ rep (ht w)
  let p := fun w ↦ of (hop (hF w) (hG w))
  have hp (w) {j : ℂ} (hj : γ w = j) {l m : ℂ → ℂ}
      (hl : AnalyticAt ℂ l j) (hm : AnalyticAt ℂ m j) (h₁ : s w = of hl) (h₂ : t w = of hm) :
      p w = of (hop hl hm) := by
    subst j
    have h₃ := of_eq_iff.mp ((hs' w).symm.trans h₁)
    have h₄ := of_eq_iff.mp ((ht' w).symm.trans h₂)
    apply of_eq_iff.mpr
    filter_upwards [h₃, h₄] with z hz hz' using congrArg₂ op hz hz'
  have hc : Continuous p := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff_mem_nhds]
    intro w hw
    filter_upwards [rep_near s (hF w) (hs' w) hs, rep_near t (hG w) (ht' w) ht,
      γ.continuous.continuousAt.eventually (hU _ _ (hop (hF w) (hG w)) hw)]
      with z hz hz' hmem
    obtain ⟨hl, h₁⟩ := hz
    obtain ⟨hm, h₂⟩ := hz'
    change p z ∈ U
    rw [hp z rfl hl hm h₁ h₂]
    exact hmem _
  exact ⟨_, _, hop hf hu, hop hg hv, rfl, rfl, ⟨⟨p, hc⟩, hp _ γ.source hf hu s.source t.source,
    hp _ γ.target hg hv s.target t.target⟩, fun _ ↦ rfl⟩

theorem Lift.add (h : Lift γ a b) (h' : Lift γ a' b') : Lift γ (a + a') (b + b') :=
  h.map₂ h' (· + ·) (fun hf hg ↦ hf.add hg)

theorem Lift.mul (h : Lift γ a b) (h' : Lift γ a' b') : Lift γ (a * a') (b * b') :=
  h.map₂ h' (· * ·) (fun hf hg ↦ hf.mul hg)

end

end TDCSG.Continuation.AnalyticPath

# Independent review of disk word atlases and nonorthogonal detectors

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

I checked both criteria through `import TDCSG`. The first describes
analytic continuation by patch readings and physical changes of frame.
The second characterizes mutual commutants on the span of the occupied
product states. A frame returning to its starting position can miss a
change of germ. Likewise, orthogonal products can conceal a local
overlap that prevents complementary recovery.
[Word atlas guide](holonomy-word-atlas.md) · [Detector guide](physics-oblique.md)

## Order of choices in the atlas

The proof of [`exists_universalWordChart`](../../TDCSG/Continuation/WordAtlas.lean)
chooses the [closed unit disk realization](../../TDCSG/Continuation/ResidueChart.lean)
before the path. Its algebra consists of restrictions of functions
analytic near the closed disk. The coordinate has exactly the closed
disk as its set of nonunit translates. Every patch has a field
`a : D.A` in this same algebra. For a given path, choose any positive
integer $N$ carrying the scaled path into $B(0,1/2)$. The proof works
for every such $N$. The public universal property promises one $N$
before either endpoint germ. For each lift there is then an $\varepsilon>0$
such that every $0<\delta\le\varepsilon$ works. All patches use this
same $\delta$. The theorem gives no uniform choice of $\varepsilon$ over all germs.

The compact set in the margin argument is the graph of
$t\mapsto\gamma(t)/N$ in the product of the time interval and the plane. Each old representative
covers a product of a time set and a scaled open disk. A Lebesgue number
$\rho$ allows a common $\delta\le\min(1/8,\rho/2)$. By [tenfold
translation density](../../TDCSG/Walls/PhaseSeparationTen.lean), a
word centre $c_i$ can be chosen within $\delta/2$ of the scaled path
point. For $|v|\le1$, $c_i+\delta v$ is within $3\delta/2<\rho$ of
that point. The representative composed with $v\mapsto N(c_i+\delta v)$
therefore extends past the closed unit disk. Restrict its time set and
take a finite subcover. Simultaneous patches inherit equality throughout
the lens and every active endpoint patch inherits the prescribed germ.

In the reverse direction `WordAtlas.lift` only needs the chart axioms
and the open unit disk equality. The [residue calculation](holonomy-residue.md)
gives analytic readings on the patch disks. Equality on simultaneous
overlaps makes the germ independent of the choice of active patch and
locally representable by a single analytic function. The endpoint tests
are whole-germ equalities. This recovers the graph and the domain even
for endpoint data presented as arbitrary germs. Finite covers still
require tests throughout overlaps.

## Where the turns are legal

[Words](../../TDCSG/Continuation/WordAtlasBasic.lean) act in list order.
The transition applies $W_i$, then undoes $W_j$ in reverse order with
nine clockwise turns per inverse. Its input is $u=z/N-c_i$. Only the
residue coordinate is divided by $\delta$. Under the unrestricted
rotations each prefix preserves distances, so the $7/4$ bound at zero
becomes $15/8$ throughout $|u|\le1/8$. The backwards word has the same
bound from the common endpoint whenever $|u+c_i-c_j|\le1/8$. All those
tests are strict at radius two, including on the closed lens boundary.

The actual permutations telescope everywhere because each disk turn
has tenth power the identity, including outside the disk. I checked
a counterexample to inferring validity from this identity. Approximate
$1/4$ within $1/16$. The word must be nonempty. Changing from its frame
to itself acts identically on the whole plane, yet its first letter
already fails the closed radius-two test at $100$.

The [branch witnesses](../../TDCSG/Continuation/WordAtlasExamples.lean)
connect endpoint patches by a chain in the graph of intersecting time
sets. Connectedness supplies this chain without a chronological ordering.
Distinct endpoint germs force disagreement on the closing lens because
it contains a neighbourhood of the base. The square root returns with
opposite sign, and multiplying by $z-1$ gives derivatives $1,-1$ at
one. The exported collision statement asserts equality of the two
values. The downstream check below verifies that both are zero and
rules out a lift to the initial germ on the same loop. The reciprocal
test also excludes a pole at the final time.

## Product coordinates and adjoints

For [independent readouts](../../TDCSG/Physics/Oblique.lean) the occupied
products are independent by applying the two coordinate functionals.
With opposite-bank independence one can extract each column of the
tensor equation separately. `restricts_iff_tensor` verifies this for
an arbitrary local linear map, so it applies to the adjoint as well.
The two restrictions $O,P$ obey $GP=O^*G$ by pairing the two sides
with every product. A downstream example checks this identity directly.
The product Gram matrix $G$ is positive definite on the occupied basis.
It equals the identity precisely when preparing those products from
orthonormal inputs is an isometry.

A diagonal test of a first label commutes with every right restriction
since the latter preserves first labels. Under the commutant equality
it has a left realization $T$. Each column span is invariant under
both $T$ and $T^*$, hence its orthogonal projection commutes with $T$.
For a used label missing from a column, $T$ fixes the corresponding
vector but kills the column. Its projection is zero. This proves the
local Gram test without assuming that the diagonal test in product
coordinates is physically self-adjoint.

Once the test holds, column projections act by membership bits on used
vectors. A restriction can mix only labels having identical neighbours.
Conversely a matrix within those classes extends by zero on the
orthogonal complement of the used span and commutes with all the
projections. The adjoint preserves each column too. Applying this
on both banks gives the [rectangle criterion](physics-rectangle.md)
together with orthogonality of distinct rectangles on each side.
Unused labels add no separation tests. The empty support satisfies
the criterion, as does a full rectangle with internal overlaps.

The [detector applications](../../TDCSG/Physics/ObliqueApplications.lean)
at $r>1$ fail for the three inputs because a corner is missing. For
the endpoints, the family $e_0,t e_0+e_1$ is independent for every
complex $t$. With orthogonal opposite labels the two products are
orthogonal for every $t$, while complementary recovery requires $t=0$.
Normalizing the second vector changes the overlap magnitude to
$|t|/\sqrt{1+|t|^2}$ and preserves the span.

Independence really matters. As a written control, give two isolated
edges the same unit left vector $p$ and orthonormal right vectors
$e,f$. The code is $\mathbb Cp\otimes\operatorname{span}\{e,f\}$.
Its local algebras are scalars and all two-by-two matrices, mutual
commutants despite total left overlap. This rules out simply dropping
local independence in the geometric claim.

## Error for a single projector

I checked the [written optimum](physics-oblique.md#a-sharp-two-edge-error-bound-written-proof)
separately. Let $p,q$ be unit left vectors and let the opposite labels
be orthonormal. Simultaneous operator and adjoint error at most $\eta$
for the first product projector implies
$\|p-Tp\|\le\eta$ and $\|T^*q\|\le\eta$. Splitting the inner product
at $Tp$ gives $|\langle p,q\rangle|\le2\eta$. The self-adjoint effect
$(I+P_p-P_q)/2$ attains equality. Its errors on the two products have
orthogonal right factors and norm $|\langle p,q\rangle|/2$ each, so
the operator norm including leakage has that value on every unit
superposition. The proof covers zero and unit overlap. A simultaneous
optimum for a family of projectors is a separate question. One test is
a three-edge matching with orthogonal right labels and equal real
left overlaps, requiring the approximations to sum to the identity.

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,824 jobs with 20 existing unused-tactic warnings in the
order-eight and order-twelve critical-radius files. I also checked the
five source files individually with `lake env lean` in the same environment.
Running `lake test` passed 4,654 engine checks. PILean
checked 16 animations with zero errors and no labels closer than three pixels.

All 114 public declarations, including generated ones and all 42
explicitly stated theorems, passed `#check` and `#print axioms` through
`import TDCSG`. The only axioms were `propext`, `Classical.choice` and
`Quot.sound`. I found no proof placeholders, `native_decide` or added
axioms in these files. Each root was present with the correct kind in
the 397,475,803-byte export. It contains 41,980 theorems, 10,804
definitions, 992 inductive types, 1,096 constructors and 994 recursors.
Lean 4.36.0 accepted the export in the empty default kernel.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TDCSG.Continuation.WordAtlasBasic` | 29 | 30 | 2 | 2 | 2 |
| `TDCSG.Continuation.WordAtlas` | 14 | 0 | 0 | 0 | 0 |
| `TDCSG.Continuation.WordAtlasExamples` | 5 | 1 | 0 | 0 | 0 |
| `TDCSG.Physics.Oblique` | 9 | 9 | 0 | 0 | 0 |
| `TDCSG.Physics.ObliqueApplications` | 9 | 2 | 0 | 0 | 0 |

## Reproducing the replay

Follow the [residue replay instructions](referee-report-holonomy-residue.md#reproducing-the-replay)
including the declaration-kind check. Use the following selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.WordAtlasBasic, `TDCSG.Continuation.WordAtlas,
    `TDCSG.Continuation.WordAtlasExamples, `TDCSG.Physics.Oblique,
    `TDCSG.Physics.ObliqueApplications].contains m
```

The 18 downstream checks below use the same public import. Save them
in a fresh scratch file and run
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`
with that file's path.

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open Filter Topology TDCSG TDCSG.Continuation.AnalyticPath
open TDCSG.Physics.Holography TDCSG.Physics.Holography.Rectangle
open TDCSG.Physics.Holography.Oblique
open scoped Classical InnerProductSpace

example {x y : ℂ} (γ : Path x y) :
    ∃ (D : ResidueChart) (N : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ ε →
        WordAtlas D γ Complex.exp Complex.exp N δ ∧
        WordAtlas D γ (fun z : ℂ ↦ z) (fun z : ℂ ↦ z) N δ := by
  obtain ⟨D, hD⟩ := exists_universalWordChart
  obtain ⟨N, _, _, h⟩ := hD.2.2 γ
  obtain ⟨s, hs, h₁⟩ := (h _ _).2 (entire γ (f := Complex.exp) (fun _ ↦ analyticAt_cexp))
  obtain ⟨t, ht, h₂⟩ := (h _ _).2 (entire γ (f := fun z ↦ z) (fun _ ↦ analyticAt_id))
  refine ⟨D, N, min s t, lt_min hs ht, fun δ hd hm ↦ ?_⟩
  exact ⟨h₁ _ hd (le_min_iff.mp hm).1, h₂ _ hd (le_min_iff.mp hm).2⟩

example {D : ResidueChart} (hD : UniversalWordChart D) :
    ¬ ((fun z : ℂ ↦ z⁻¹) : Germ (𝓝 (1 : ℂ)) ℂ) ∈ domain (Path.segment (1 : ℂ) 0) := by
  rw [mem_domain_iff_wordTransport hD]
  rintro ⟨b, hb⟩
  exact no_wordTransport_inv hD one_ne_zero ⟨1, (Path.segment (1 : ℂ) 0).target⟩ b hb

example {D : ResidueChart} (hD : UniversalWordChart D) :
    ∃ (γ : Path (1 : ℂ) 1) (f : ℂ → ℂ),
      WordTransport D γ f (-f) ∧ WordTransport D γ.symm (-f) f ∧
      WordTransport D (γ.trans γ.symm) f f ∧ ¬ WordTransport D γ f f := by
  obtain ⟨γ, f, _, _, _, _, h, _, hn⟩ := squareRoot_wordTransport hD
  have h' := (lift_iff_wordTransport hD).mpr h
  exact ⟨γ, f, h, (lift_iff_wordTransport hD).mp h'.symm,
    (lift_iff_wordTransport hD).mp (h'.trans h'.symm), hn⟩

example {D : ResidueChart} (hD : UniversalWordChart D) :
    ∃ (γ : Path (1 : ℂ) 1) (f g : ℂ → ℂ), f 1 = 0 ∧ g 1 = 0 ∧
      WordBranchChange D γ f g ∧ ¬ WordTransport D γ f f := by
  obtain ⟨γ, f, _, hf, hf₁, _, h, _, _⟩ := squareRoot_wordTransport hD
  let z := fun w : ℂ ↦ w - 1
  have h₀ := (entire γ (f := z) (fun _ ↦ analyticAt_id.sub analyticAt_const)).mul
    ((lift_iff_wordTransport hD).mpr h)
  rw [← Germ.coe_mul, ← Germ.coe_neg, ← Germ.coe_mul] at h₀
  have hn : (z * f : Germ (𝓝 (1 : ℂ)) ℂ) ≠ z * (-f) := by
    intro he
    have hd : HasDerivAt z 1 1 := (hasDerivAt_id' (1 : ℂ)).sub_const 1
    have eq := ((hd.mul hf.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (Germ.coe_eq.mp he).symm).unique (hd.mul hf.neg.differentiableAt.hasDerivAt)
    norm_num [z, hf₁] at eq
  exact ⟨γ, z * f, z * (-f), by simp [z], by simp [z],
    ((lift_iff_wordTransport hD).mp h₀).branchChange hn,
    fun h' ↦ hn (((lift_iff_wordTransport hD).mpr h').unique h₀)⟩

example (p : WordTranslation) :
    WordValid 10 (15 / 8) (p.change p) (1 / 8) (1 / 8) ∧
    applyWord 10 2 (p.change p) (1 / 8) = 1 / 8 := by
  have h : ‖(1 / 8 : ℂ)‖ ≤ 1 / 8 := by norm_num
  simpa using p.strict_change p h (by simp)

example (p q r : WordTranslation) : applyWord 10 2 (p.chain [q, r, p]) 100 = 100 :=
  p.apply_cycle [q, r] _

example : ∃ p : WordTranslation, p.center ≠ 0 := by
  obtain ⟨p, h⟩ := WordTranslation.approx (z := 1 / 4) (δ := 1 / 16) (by norm_num) (by norm_num)
  exact ⟨p, fun hp ↦ by norm_num [hp] at h⟩

example : ¬ Complementary (pairSupport (pair 10 2 ∘ probes 2))
    (tilted Complex.I) (tilted 7) :=
  detectors_not_complementary _ _ (independent_tilted _) (independent_tilted _) _ (by norm_num)

example : ¬ Complementary (pairSupport ((pair 10 2 ∘ probes 2) ∘ ![0, 2]))
    (tilted Complex.I) (tilted 0) :=
  mt (endpoints_iff _ (by norm_num : (1 : ℝ) < 2) _).mp Complex.I_ne_zero

example : Complementary (pairSupport ((pair 10 2 ∘ probes 2) ∘ ![0, 2]))
    (tilted 0) (tilted 0) :=
  (endpoints_iff _ (by norm_num : (1 : ℝ) < 2) _).mpr rfl

example : Complementary (fun _ _ ↦ True) (tilted Complex.I) (tilted 7) :=
  full_complementary _ _ (independent_tilted _) (independent_tilted _)

example : LinearIndependent ℂ (record (fun a b : Bool ↦ a ≠ b) (tilted 5) (tilted 3)) :=
  independent_record _ _ _ (independent_tilted _) (independent_tilted _)

example : ¬ Complementary (fun a b : Bool ↦ a ≠ b) (tilted 0) (tilted 5) := by
  intro h
  have hs := ((complementary_iff _ _ _ (independent_tilted _) (independent_tilted _)).mp h).2.2
  rw [separated_iff_inner] at hs
  have he := hs (a := false) (c := true) (b := true) (d := false)
    (by decide) (by decide) (by decide)
  norm_num [inner_tilted] at he

example : Complementary (fun _ _ : Bool ↦ False) (tilted 4) (tilted 2) := by
  rw [complementary_iff _ _ _ (independent_tilted _) (independent_tilted _)]
  exact ⟨fun _ _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ False.elim h⟩

example : ∃ p : WordTranslation, (∀ z, applyWord 10 2 (p.change p) z = z) ∧
    ¬ WordValid 10 2 (p.change p) 100 100 := by
  obtain ⟨p, h⟩ := WordTranslation.approx (z := 1 / 4) (δ := 1 / 16) (by norm_num) (by norm_num)
  refine ⟨p, fun z ↦ by simpa [WordTranslation.chain] using p.apply_cycle [] z, ?_⟩
  intro hw
  unfold WordTranslation.change at hw
  cases e : p.word with
  | nil =>
    have hp := p.shift 0
    simp [e, globalWord] at hp
    norm_num [hp.symm] at h
  | cons l w =>
    rw [e, List.cons_append] at hw
    have hd := Metric.mem_closedBall.mp hw.1
    cases l <;> norm_num [dist_eq_norm, Letter.center, leftCenter, rightCenter] at hd

open scoped TensorProduct

example (t : ℂ) (S : Bool → Bool → Prop) (x y : Edge S) :
    ⟪record S (tilted t) (tilted 0) x, record S (tilted t) (tilted 0) y⟫_ℂ =
      ⟪tilted t x.val.1, tilted t y.val.1⟫_ℂ *
      ⟪tilted 0 x.val.2, tilted 0 y.val.2⟫_ℂ := by
  simp [Oblique.record, TensorProduct.inner_tmul]

example (t : ℂ) (S : Bool → Bool → Prop) [Fintype (Edge S)]
    (O : Matrix (Edge S) (Edge S) ℂ) (h : O ∈ left S (tilted t)) :
    ∃ (T : EuclideanSpace ℂ Bool →ₗ[ℂ] EuclideanSpace ℂ Bool)
      (P : Matrix (Edge S) (Edge S) ℂ),
      (∀ x, TensorProduct.map T LinearMap.id (record S (tilted t) (tilted 7) x) =
        ∑ y, O y x • record S (tilted t) (tilted 7) y) ∧
      (∀ x, TensorProduct.map (LinearMap.adjoint T) LinearMap.id
        (record S (tilted t) (tilted 7) x) = ∑ y, P y x • record S (tilted t) (tilted 7) y) := by
  obtain ⟨T, P, hT, hP⟩ := h
  exact ⟨T, P, (restricts_iff_tensor _ _ _ (independent_tilted _) _ _).mp hT,
    (restricts_iff_tensor _ _ _ (independent_tilted _) _ _).mp hP⟩

open Matrix in
example {E H : Type*} [Fintype E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (w : E → H) (T : H →ₗ[ℂ] H) (O P : Matrix E E ℂ)
    (h : ∀ x, T (w x) = ∑ y, O y x • w y)
    (h' : ∀ x, LinearMap.adjoint T (w x) = ∑ y, P y x • w y) :
    let G := Matrix.of fun x y ↦ ⟪w x, w y⟫_ℂ
    G * P = Oᴴ * G := by
  intro G
  ext x y
  have he := LinearMap.adjoint_inner_right T (w x) (w y)
  rw [h', h, inner_sum, sum_inner] at he
  simpa [G, Matrix.mul_apply, inner_smul_left, inner_smul_right, mul_comm] using he
```

</details>

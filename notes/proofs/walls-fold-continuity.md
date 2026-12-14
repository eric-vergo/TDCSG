# A local continuity obstruction for one-site plane folds

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $F\colon\mathbb C\to\mathbb C$ be continuous and injective on
$\overline B(c,r)$ with $r>0$. Write
$$
 d=\min_{|z-c|=r}|F(z)-F(c)|.
$$
The rim image is compact and excludes $F(c)$, so $d>0$. The open ball
$B(F(c),d)$ lies in $F(B(c,r))$. This is the largest such radius. Any
larger ball contains a closest rim image, whose unique preimage in the
closed disk lies on the rim. Both assertions are formalized in
[FoldContinuity.lean](../../TDCSG/Walls/FoldContinuity.lean).

An injective plane encoding with zero area image therefore has no
nonempty open patch on which its restriction is continuous. The
local form uses only injectivity on the patch and zero area of its
image. Every nonempty open patch contains a positive-radius closed
disk, and its image would contain an open ball of positive area.

## The disk argument

Normalize the closed disk to $\overline B(0,1)$ by translation and
positive scaling. Suppose $y$ is closer to $F(0)$ than all rim images
and has no preimage in the open disk. By the strict distance inequality
it has no preimage on the rim either. For $x\in\mathbb C$, put
$$
 t=|x|,\qquad u=\frac{x}{\max(1/2,t)},\qquad
 b=\min(1,\max(0,t-1)),\qquad
 w=\min(1,\max(0,2-2t)).
$$
The auxiliary map $G(x)=F(u)-F(-bu)-w(y-F(0))$ is continuous on the plane
because both arguments of $F$ stay in the closed unit disk. For
$t\le 1/2$ it is $F(2x)-y$. For $1/2<t\le 1$ the sample $u$ runs on
the unit rim and $b=0$. The correction has magnitude at most $|y-F(0)|$
and is strictly smaller than $|F(u)-F(0)|$. For $t>1$ the correction
vanishes, and the points $u$ and $-bu$ differ because $|u|=1$ and $b\ge0$.
Injectivity shows that $G$ again avoids zero.

At $t=2$ the two samples exchange under $x\mapsto-x$, so $G(-x)=-G(x)$.
Use Mathlib's exponential covering lift on the simply connected plane
to get a continuous square root $H$ of $G$. On the radius-two circle
the ratio $q(x)=H(-x)/H(x)$ satisfies $q(x)^2=-1$. It takes values in
$\{i,-i\}$ and the circle is connected, so $q$ is constant. But
$q(x)q(-x)=1$. This contradiction proves that $y$ has a preimage.

The square-root argument uses the same two branches as the
[analytic continuation example](../holonomy.md#1-six-meanings-of-algebraic-continuation).
Along a half-turn the endpoint roots differ by a factor in $\{i,-i\}$,
and continuing around the whole rim would exchange the two roots.
Here the lift is topological, so the disk map needs only continuity.
The formal proof works directly with the ratio on antipodes.

## Disk encodings and limits

For the [explicit one-site fold](walls-plane-fold.md), the selected
image has zero area by disjoint translates. The construction exists
for $r>\sqrt{3+\varphi}$. The seed map itself also has zero area image
and no nonempty open patch of continuity. The obstruction thus applies
inside a single nearest-vertex cell as well as across address ties.

For a [general one-site displacement encoding](walls-transversal-area.md),
the nullity criterion permits unequal orders and radii and any
countably valued measurable address. It uses only the implication from
orbit membership to equal displacements, together with infinite orbits
on the encoded image. The fivefold closed union supplies this condition
from the necklace radius, including at equality. The local continuity
test itself uses only injectivity and area, so it also applies to
null images certified by other arguments.
[Disk applications in Lean](../../TDCSG/Walls/FoldContinuityDisk.lean)

Below the necklace radius for general encodings, finite encoded orbits
are the remaining obstacle to the area argument. Check the number of
inputs in each displacement fibre against the sizes of available finite
orbits, especially for residuals attained only at ties. The patch
result concerns continuity on an open set. It leaves the individual
continuity points of a particular Borel fold to a separate test.
The [paired fold](walls-paired-plane-fold.md) takes values in
$\mathbb C^2$, where the planar ball inclusion does not apply.

The rim distance also gives a test at finite precision when continuity
and injectivity on a disk are certified. If an output tolerance is
strictly smaller than the minimum separation between the rim images
and the centre image, all outputs within tolerance occur in the open
disk. A next test for noisy boundary data is to ask how much of this
conclusion survives when only the rim map is controlled and injectivity
of the perturbed map is unknown.

## Lean checks

The targeted build is
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Walls.FoldContinuityDisk`.
Both modules can be checked through the import below. The eight public
theorems use only `propext`, `Classical.choice` and `Quot.sound`.

```lean
import TDCSG.Walls.FoldContinuityDisk

open Function MeasureTheory Metric Set
open TDCSG TDCSG.CriticalRadius TDCSG.Five.Label TDCSG.Supercritical TDCSG.Supercritical.Necklace

example (c : ℂ) (r R : ℝ) (hr : 0 < r) (F : ℂ → ℂ)
    (hF : EqOn F id (closedBall c r)) :
    ball (F c) R ⊆ F '' ball c r ↔ R ≤ r := by
  have hcont : ContinuousOn F (closedBall c r) := continuous_id.continuousOn.congr hF
  have hinj : InjOn F (closedBall c r) := injective_id.injOn.congr hF.symm
  have hrim : F '' sphere c r = sphere c r := by
    rw [image_congr (hF.mono sphere_subset_closedBall), image_id]
  have hdist : infDist c (sphere c r) = r := by
    obtain ⟨y, hy, he⟩ := (isCompact_sphere c r).exists_infDist_eq_dist
      (NormedSpace.sphere_nonempty.mpr hr.le) c
    exact he.trans ((dist_comm _ _).trans (mem_sphere.mp hy))
  rw [ball_subset_image_ball_iff_le_infDist_image_sphere hr hcont hinj, hrim,
    hF (mem_closedBall_self hr.le), id_eq, hdist]

example {s ρ : ℝ} {n k : ℕ} {η : ℂ → ℂ} (h : PlaneChartData s ρ n η)
    {p : ℂ} (hp : p ∈ penroseSide k) :
    ∃ ε > 0, (∀ x ∈ ball p ε, planeAddress k x = p) ∧
      ¬ ContinuousOn (planeFold k n η) (ball p ε) := by
  obtain ⟨δ, hδ, hsel⟩ := exists_planeAddress_radius k
  refine ⟨δ, hδ, ?_, h.fold_not_continuousOn k isOpen_ball ⟨p, mem_ball_self hδ⟩⟩
  intro x hx
  have hdist : ‖x - p‖ < δ := by simpa [mem_ball, dist_eq_norm] using hx
  simpa only [add_sub_cancel] using (hsel p hp (x - p) hdist).1

example {F : ℂ → ℂ} (hF : MeasurableEmbedding F)
    (hsub : range F ⊆ closedUnion (necklaceRadius 5))
    (hsep : ∀ x y, F y ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) (F x) →
      planeResidual 0 x = planeResidual 0 y) :
    ¬ ContinuousOn F (ball (0 : ℂ) 1) :=
  not_continuousOn_of_orbit_planeResidual isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
    le_rfl hF hsub hsep
```

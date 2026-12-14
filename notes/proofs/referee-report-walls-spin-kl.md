# Independent review of one-register spin codes and return phases

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

This review checks the five spin modules and two proof notes introduced
in `4d958e4`. All five modules are available through `import TDCSG`.
The results use the closed disk action on one register with one complex
amplitude per site in the first moving-frame line. They establish the
continuum lower bound and the upper bound for arbitrary square-summable
columns at the stated radii.
[Spin threshold](walls-spin-kl.md) · [Transported tests and returns](walls-spin-sites.md)

## Lift and relative errors

The generator rotates clockwise, with phase $s=\exp(-\pi i/n)$ inside
its closed disk and phase one outside. At $x$ the active matrix acts
between the moving frames at $x$ and $gx$, where it has diagonal entries
$s,\bar s$. The first frame vector is $(1,0)$ at every site. Inverse
letters use the reciprocal phase at the inverse planar image. The
product of two lifts evaluates the left factor's phase at the right
factor's image, in agreement with the actual permutation product.
[Generator and full turn](../../TDCSG/Family/SpinLift.lean) ·
[Moving coordinates and phase cocycle](../../TDCSG/Family/SpinKernel.lean)

Reindexing the counting-measure norm by the planar permutation gives
an isometry with inverse the backwards lift. Thus the error family is
unitary on the line and $\langle U_Gv,U_Hw\rangle$ equals
$\langle v,U_{G^{-1}H}w\rangle$. Every element also occurs as a
relative error by taking the first lift to be the identity. This checks
both directions of the Knill–Laflamme equivalence, including all
logical off-diagonal entries. Phases on the ball are constant for
each fixed lift, so each diagonal has the same scalar whenever the
syndrome test reports a collision.
[Unitary and pairwise equations](../../TDCSG/Walls/SpinKLBasic.lean)

## Sign projections and the threshold

A test for membership in a disk after a planar permutation $g$ is
implemented by conjugating the generator's full turn by a lift of $g$.
The plane stays fixed and the sign is minus on the closed preimage.
For a fixed probe $t$, the factor
$(1+\chi_t(p)\chi_t(x))/2$ keeps exactly the sites agreeing with $p$ on
that probe. The induction uses the equations for $G$ and $G H_t$,
where both lifts fix the plane. Hence every finite filter preserves
vanishing of the difference between a code matrix coefficient and
its proposed scalar multiple. The finite families form a directed
set under inclusion. Each disagreeing site is eventually removed,
with the original absolutely summable matrix coefficient difference as
a dominator. This gives the full signature projection on arbitrary
square-summable columns, with a separate summability bound for the
cross term. There is no finite support or finite alphabet hypothesis
in the exclusion.
[Transported lift](../../TDCSG/Physics/HolographyDisk.lean) ·
[Finite filters and limiting compression](../../TDCSG/Walls/SpinKLSign.lean)

If a signature class meets the permitted support only at $p$, two
orthonormal columns have zero product and equal mass at $p$. Both
vanish. Separation on the whole region contradicts the unit norm of
either column. At the first critical radius this applies to every
infinite-orbit site. At ten it applies to every active site from
$U_{10}$ onward. The lower bound below $T_n$ starts from a syndrome ball
and removes at most one seed per centre orbit. The smaller open ball
avoids all centre returns, so equality or inequality of the two
endpoints before and after a turn detects each disk test. A
homeomorphism from $\mathbb C$ onto that ball gives the full cardinality.
[Site construction and separation](../../TDCSG/Walls/SpinSites.lean) ·
[Exact code bounds](../../TDCSG/Walls/SpinKL.lean)

## Endpoints and return phases

- Above $T_n$, and at the order-five and order-seven endpoints, dense
  translation endpoints transfer disk membership to a same-signature
  site. The compact closed union cannot contain a nonzero translate
  of itself. At ten the argument uses translations into the overlap
  from a seed anywhere in the active core. The final closed tests work
  at the centres and on the rims. At two both centres pass the two
  direct disk tests. Transported tests distinguish them. For example,
  turn about the right centre twice in one direction. The right centre
  stays in the left disk while the image of the left centre has distance
  $4\sin(\pi/5)>2$ from the left centre. The left-centre seed starts on
  the rim of the turning disk, so the difference uses the closed test.
- The prescribed-phase equivalence uses $s^2$ as the reachable affine
  slope. If the initial lift realizes $-s$, apply an in-disk full turn
  before the chosen lift. The first planar factor of that turn is the
  identity and its phase at the seed is $-1$, including at a centre or
  on a rim. The phase is evaluated at the correct point in the product.
- At the closed overlap endpoint the six orbits have all roots of
  unity of orders $20,4,4,4,10,10$. Other active points have the two
  signs. The phase theorem requires the seed to be in the closed union
  for the sign adjustment. Outside both disks every generator acts
  trivially on the planar and spin coordinates.

[Signature and threshold proof](../../TDCSG/Walls/SpinSites.lean) ·
[Return phase equivalence](../../TDCSG/Walls/SpinSitesReturn.lean) ·
[Affine endpoint classification](walls-golden-isotropy.md)

The general one-line endpoint outside orders five, seven and ten
remains open in these modules. The scalar-compression result leaves
phase-free permutation codes, two moving-frame polarizations and
approximate recovery as separate questions. For the doublet, the same
filters suggest an evaluation rank bound of two at a separated site.
The next test is to compress a return with nonscalar diagonal action
through the filters and determine which sites can carry a qubit.
The proof provides exact equations for all logical columns, while a
recovery channel for an operator model with an explicit reference would
be an additional construction.

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed 9,674 jobs with the 20 existing order-eight and order-twelve
unused-tactic warnings.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed all 4,654 orbit-engine checks. PILean checked 16 animations with
zero engine errors and zero label gaps below three pixels.

Twenty-one independent `import TDCSG` examples exercise the continuum
alphabet, upper bound for square-summable codes, the order-five,
order-seven and order-ten endpoints, relative errors and action on a
ket. They check transported signature separation of both centres with
identical direct tests, an exterior site with inactive inverse phase,
a full-turn sign at a centre and on a rim, and the negative lift of the
identity frame. The return examples check all six cardinalities, the
generic two signs and a forbidden phase. The code examples also check
that scalar compression kills the off-diagonal term on a signature
class, that continuum codes at $r=9/5$ have zero amplitude at the active
site $0$, and that one logical column still works at tenfold $T$.

```lean
import TDCSG

open TDCSG TDCSG.Supercritical TDCSG.SpinKL

example : ExistsCode ℂ (by decide : 10 ≠ 0) (by norm_num : (0 : ℝ) < 1) := by
  apply (existsCode_iff_ten _ (Function.Embedding.refl ℂ)).mpr
  rw [superRadius_ten]
  norm_num

example : ¬ ExistsCode ℂ (by decide : 10 ≠ 0) (by norm_num : (0 : ℝ) < 2) := by
  rw [existsCode_iff_ten _ (Function.Embedding.refl ℂ), superRadius_ten]
  exact lt_irrefl _
```

All 44 public declarations appeared by name in `#print axioms` and by
name and kind in the leanexport 3.1.0 stream. Both reported only
`propext`, `Classical.choice` and `Quot.sound` as axioms. Lean 4.36.0
accepted the export with `leanchecker --from-export` in the empty
default kernel. The 348,637,015-byte stream contained 37,788 theorems,
10,212 definitions, 976 inductive types, 1,083 constructors and 978
recursors. The five reviewed modules contain no proof placeholders or
`native_decide`.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| `SpinKL` | 8 | 1 |
| `SpinKLBasic` | 12 | 4 |
| `SpinKLSign` | 5 | 0 |
| `SpinSites` | 9 | 0 |
| `SpinSitesReturn` | 5 | 0 |

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and the selector below. Count generated public declarations as well as
explicit declarations. Match both kinds against the export.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.SpinKL, `TDCSG.Walls.SpinKLBasic, `TDCSG.Walls.SpinKLSign,
    `TDCSG.Walls.SpinSites, `TDCSG.Walls.SpinSitesReturn].contains m
```

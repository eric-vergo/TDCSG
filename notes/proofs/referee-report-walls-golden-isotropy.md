# Referee report on tenfold affine returns and conjugated turns

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The closed order-ten action has six pairwise disjoint dense orbits with
nonidentity affine returns in its active core for every
$r\ge U_{10}=\sqrt{34-14\sqrt5}$. The return slope orders are
$10,2,2,2,5,5$. At the same radii a single conjugated disk turn can fix
any $q$ and cycle any distinct active $p$ through ten sites. At $r=2$
this includes every moving site in the closed union. The strict motion
and germ classification applies to points in earlier cores, with a
separate calculation for both centres at radius two.
[Affine returns](walls-golden-isotropy.md) · [Conjugated turns](walls-phase-ten.md)

## Arithmetic and geometry

I used integer coefficient vectors for
$O=\mathbb Z[X]/(1+X+X^2+X^3+X^4)$ with $X=\exp(2\pi i/5)$.
Represent a vector by five coefficients, and subtract the final
coefficient from all five entries to normalize it. This identifies
exactly the constant-vector relation. Multiplication by
$\eta=\exp(i\pi/5)=-X^3$ sends $a_j$ to $-a_{j+2}$ in coordinate $j$.
The closed affine frame $z\mapsto uz+b$ passes the residue test
$b+u-1\in2O$. At a return $b=p-up$, so the residue is $(1-u)(p-1)$.
Powers of an allowed slope are allowed because $2O$ is stable under
multiplication by $\eta$ and $1-uw=(1-u)+u(1-w)$.
The factorization $u=(u^2)^3u^5$ distinguishes the two return tests.
The inverse of $1-\eta$ is $\eta^3+\eta$, so the fifth-root test
reduces to $(1+\eta)(p-1)\in2O$.
[Frame criterion](supercritical-golden-frame.md) · [Return arithmetic](../../TDCSG/Walls/GoldenIsotropyBasic.lean)

For the half-turn test I enumerated each five-bit vector and took the
lexicographic minimum over five cyclic shifts and both choices of common
bit flip. The four minima had respectively 2, 10, 10 and 10 preimages.
For the fifth-root test I evaluated at $X=1$ modulo five, so multiplying
by $\eta$ negates the weight. The offsets for the two imaginary seeds
have scaled label weights $-1$ and $-3$, with residues 4 and 2. These
lie in different sign classes. If both tests pass, the weight doubled is
zero modulo five, hence the weight is zero. This is precisely the
translation coset. I independently checked the four real offset labels
using $\varphi=1+X+X^4$ and the two imaginary labels by clearing the
factor $1+\eta$.

| Seed $p$ | Canonical half-turn pattern or fifth-root weight | Slope order |
| --- | --- | ---: |
| $\sqrt5-2$ | `00000` | 10 |
| $0$ | `00001` | 2 |
| $2-\varphi$ | `00101` | 2 |
| $\varphi-1$ | `00011` | 2 |
| $t=(\eta-1)/(\eta+1)$ | $-1$ | 5 |
| $3t$ | $-3$ | 5 |

For the real seeds the maximum distance from either centre is at most
$\varphi$. For $t$ and $3t$, the squared distances to either centre are
$4/(2+\varphi)$ and $(20-8\varphi)/(2+\varphi)$ respectively. Each is
less than $\varphi^2$, and $\varphi<U_{10}$. Thus all six seeds lie
strictly inside the geometric overlap at the closed endpoint. Legal
returns there still use the closed frame theorem. A strict return has
its frame realized at some radius strictly smaller than $r$.
[Representative labels](walls-golden-isotropy-seeds.md) · [Strict motion definition](../../TDCSG/Continuation/GermMotion.lean)

## Threshold and cycle checks

- At $U_{10}$ all six closed orbits are dense in the active core. The
  earlier-core set at that radius is empty by definition. The strict
  classification on earlier cores uses $r>U_{10}$. Strict density and a
  complete classification of strict return slopes at $U_{10}$ remain
  outside the results reviewed here.
- With $U_{10}\le r<2$, active points avoid both centres. For example
  zero can be cycled at $U_{10}$ while 19 is fixed. The moving-site
  condition is necessary in this range for a statement about all pairs
  in the closed union, since the two centres are both fixed by the closed
  action when $r<2$.
- At two the right turn gives a direct closed-cycle witness for both
  $p=-1$ and $p=3$. Each starts on its rim and remains at distance two
  from the right centre. This turn fixes $q=1$ and $q=19$. In each case,
  normalizing the eleven successive cyclotomic vectors gives ten distinct
  vectors followed by the starting point. The point $3$ is outside both
  open disks and its strict orbit is a singleton. Among seeds inside the
  open union only the two centres have nondense strict point orbits.
  A turn about either centre fixes that centre at radius zero and can
  give a primitive tenth-root slope as a strict loop at any positive radius.
- For a moved site, a conjugated turn $g=h^{-1}s_ch$ has powers conjugate
  to the powers of $s_c$ and $g^{10}=1$ at order ten. The proof uses
  injectivity of $h$ and the fact that $hp$ lies in the closed disk and
  differs from $c$. A fixed site has constant images under all powers.
  The compactness argument uses continuity of the translation by $q-p$
  when passing to the closure. The generators can be discontinuous there.

The sparse point-code obstruction applies to one fixed alphabet with at
least two symbols and one active site at order ten. The identity and
one other permutation suffice even if another label is outside the disk
union. A finite lower bound on the size of each stabilizer suborbit
provides input for averaging on finite-support superpositions. It leaves
open whether the suborbits are infinite. One test is whether a second
conjugated turn fixing $q$ can always move $p$ outside the first cycle.
[Point-code consequence](../../TDCSG/Walls/PhaseSeparationTen.lean) · [Suborbit question](walls-next.md#8-can-a-stabilizer-move-every-other-point-infinitely-often)

## Public checks

With Lean 4.36.0, `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed all 9,652 jobs and reported the 20 existing unused-tactic warnings
from the order-eight and order-twelve critical-radius files.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed all 4,654 orbit-engine checks. PILean checked 16 animations with
zero engine errors and zero label gaps below three pixels.

Thirty-one examples importing only `TDCSG` passed. These checked the
explicit seed vector, multiplicities, finite residue coverage, the
nonintersection of the two pair patterns, the fifth weights, disjointness
and density at $U_{10}$, and allowed and forbidden slopes for all three
nontrivial orders. They also checked the strict closure of the six orbits
at two, singleton strict orbits and primitive slopes at both centres,
the path independence of the degree-ten monomial and failure of the
degree-five monomial at a centre, and the singleton strict orbit at $3$.
The cycle examples cover the fivefold and sevenfold endpoints, the
admissible case above threshold, $U_{10}$ with a fixed exterior site,
and radius two with a moving centre or a rim point. They check the
tenth power, failure for the identity, failure to move a centre below
two, and the code obstruction with a label outside the disks.

```lean
import TDCSG

open TDCSG TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Supercritical.GoldenIsotropy
open Set

example : earlierCore (overlapSuperRadius 10 10) = ∅ := by
  ext p
  exact iff_false_intro (fun ⟨_, h, h', _⟩ ↦ h'.not_ge h)

example : strictOrbit 10 2 leftCenter = {leftCenter} :=
  strictOrbit_centre (by simp)

example : ∃ g : GG 10 10 2 2, IsConjugateTurn g ∧
    g.val rightCenter = rightCenter ∧ g.val leftCenter ≠ leftCenter ∧
    Function.Injective (fun i : Fin 10 ↦ (g ^ i.val).val leftCenter) :=
  exists_conjugate_cycle_ten_of_two_le le_rfl
    (.inl (Metric.mem_closedBall_self (by norm_num)))
    (by norm_num [leftCenter, rightCenter])
```

All 75 public declarations in the nine modules were present by name in
`#print axioms` and by name and kind in the leanexport 3.1.0 stream.
Both report only `propext`, `Classical.choice` and `Quot.sound` as axioms.
`leanchecker --from-export` accepted the stream of 305,076,561 bytes in
the empty default kernel. The stream contained 32,746 theorem records,
9,413 definitions, 886 inductive types, 987 constructors and 888
recursors. I found no proof placeholders or `native_decide` in the
reviewed modules.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| `GoldenIsotropy` | 2 | 1 |
| `GoldenIsotropyBasic` | 8 | 1 |
| `GoldenIsotropyGerm` | 7 | 1 |
| `GoldenIsotropyResidues` | 6 | 0 |
| `GoldenIsotropySeeds` | 8 | 3 |
| `GoldenIsotropyTwo` | 9 | 0 |
| `PhaseSeparation` | 7 | 1 |
| `PhaseSeparationTen` | 6 | 0 |
| `PhaseSeparationThreshold` | 15 | 0 |

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and the selector below. Match declarations of both kinds against the
export, including generated declarations. Use `LEAN_NUM_THREADS=2`
for the build and test commands.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.GoldenIsotropy, `TDCSG.Walls.GoldenIsotropyBasic,
    `TDCSG.Walls.GoldenIsotropyGerm, `TDCSG.Walls.GoldenIsotropyResidues,
    `TDCSG.Walls.GoldenIsotropySeeds, `TDCSG.Walls.GoldenIsotropyTwo,
    `TDCSG.Walls.PhaseSeparation, `TDCSG.Walls.PhaseSeparationTen,
    `TDCSG.Walls.PhaseSeparationThreshold].contains m
```

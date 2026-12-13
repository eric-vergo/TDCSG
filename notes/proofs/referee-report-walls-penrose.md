# Referee report on observer periods and Penrose windows

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At a positive rational scale, the full uncolored pattern repeats
eventually on all bounded disks with one positive stage shift exactly
at observers in the fifth cyclotomic field. At observer $9$ and unit
scale, four consecutive uncolored observations give a Penrose
four-window patch with a one-sided convention selected by stage parity.
Each bounded extracted patch has a nonsingular realization in that
four-window model.

## Mathematical review

The review covers the eleven modules below after the
[four-phase review](referee-report-walls-cycle.md). The hypotheses
retain positive physical disk radii, order five, and at stage $k$
a switch budget of $2\lfloor pF_{k+2}/q\rfloor$. The normalization
of a center $x$ at observer $c$ is $(x-c)/(2\tau^k)$.

1. **The field criterion and nonempty patches.** A point seen at
   different stages determines the observer by eliminating the
   normalized point from two center equations. Both centers and
   $\tau$ belong to $\mathbb Q(\zeta)$ and the stage powers differ.
   Thus a repeated point, even zero, suffices. To get a point in
   a fixed disk, use relative density of the left model set with
   internal norm below $1/(5q)$. The coordinate bound from the two
   projections, the even label length, and $\varphi^k\le F_{k+2}$
   give the exact switch budget. One hit radius and starting stage
   work for all observers in any bounded set.
   [Field criterion and bounded hits](walls-observer.md)
2. **One period for every bounded disk.** Write
   $P(b)=D(c+1)/2$ with $5\mid D$ and weight $b=0$.
   At $z=P(a)/D$, left membership tests divisibility by $D$ of
   $T^ka+b$ and its length budget. The right test uses
   $-a$ and $(D/5)\Omega-b$ in the same formula. Two even exponents
   agree as maps on the finite residue space. Their difference is
   a positive period for the congruences beyond the earlier exponent.
   On fixed parity, each signed length comparison is an integer
   affine expression in two consecutive Fibonacci numbers.
   At limiting equality both Fibonacci coefficients vanish by
   irrationality, leaving the exact constant offset test. Bounds
   on the two projections leave finitely many candidates, including
   labels accepted at the shifted stage. One threshold works on
   each disk. The resulting period can be even and the least period
   remains open. [Observer period theorem](walls-observer-period.md)
3. **The alternating window at 9.** At this observer the left offset
   is $\Omega$, so $T^ka+\Omega$ is the integer label whose length
   is tested at unit scale. A tight subset is proper and nonempty.
   Its offset sum is $5\mathbf 1_{0\in S}-|S|$ and cannot vanish.
   Thus an even stage admits a tight subset precisely when it omits
   zero, and an odd stage precisely when it contains zero. The
   right layers at $k,k+2$ are disjoint because a common point
   would have a scaled label with two incompatible residues.
   Both left patches agree on the observation disk once the common
   threshold is reached. A small real internal displacement realizes
   the tie decisions. For every tight subset omitting zero the
   directional derivative is negative, since it contains index
   $1$ or $4$ and either negative derivative dominates the two
   remaining positive derivatives. Taking complements reverses the
   sign. Strict violations persist for small displacement.
   [Alternating window](walls-offset.md) · [Real shift](walls-offset-shift.md)
4. **The five-neighbor test and four layers.** In each internal
   component the maximum difference of two points in the pentagon
   is $1+\varphi/2$, the decagon apothem. Conversely the translated
   decagon whose shift points along the component forces the
   pentagon's corresponding lower bound. Injectivity at fixed
   weight lifts all five neighbor tests consistently from a
   weight-one label. The map $T$ takes weight one bijectively to
   weight two, using the preimage $b+Tb-\mathbf 1$, with physical
   multiplier $\tau$ and internal multiplier $-\varphi$. Negating
   supplies weights $-2,-1$, equivalent to $3,4$ after adding
   $\mathbf 1$, which projects to zero in both planes. I checked
   the window convention against Moody's equation on p. 84. His
   internal embedding is conjugate to the one here, so our test
   with $+u$ corresponds to his window translation by
   $-\overline{u}$. [Pentagon inequalities](walls-pentagon-hull.md) ·
   [Neighbor extraction](walls-pentagon-star.md) · [Four windows](walls-penrose-window.md) ·
   [Moody, *Model Sets: A Survey*, p. 84](https://sophia.repo.nii.ac.jp/record/2026231/files/2000020527_46.pdf#page=85)
5. **Uniform on bounded patches.** Inverting the smallest physical
   multiplier and taking a neighbor requires observations through
   radius $\varphi R+1$. On that disk both finite and shifted
   acceptance tests reduce to finitely many labels. In the order
   of the four unions their internal shifts are
   $u,-u/\varphi,u/\varphi,-u$. Two alternating stages and one
   common tolerance handle these signs and magnitudes. The stage
   threshold and displacement tolerance can both be fixed for the
   disk before choosing a positive physical radius. The one-sided
   set is defined by eventual membership as $\varepsilon\downarrow0$.
   [Four consecutive observations](walls-observer-penrose.md)
6. **Nonsingular realizations.** The doubled components of any
   internal label projection lie in $\mathbb Z[\varphi]$. Adding
   $\pm1/N$ with $N\ge3$ moves every doubled component outside this
   ring: the three possibilities for the extra numerator are
   $2,\varphi-1,-\varphi$, and each has a nonzero coefficient
   smaller than $N$ in magnitude. The supporting values of all
   four scaled pentagons belong to the ring. Therefore all the
   window decisions at these shifts are equivalent to strict
   inequalities. Arbitrarily large $N$ supply shifts inside the
   tolerance for any fixed disk, with the same reciprocal and
   parity convention working at every sufficiently late stage.
   [Nonsingular shifts](walls-penrose-generic.md) ·
   [Generic patch realization in Lean](../../TDCSG/Walls/ObserverGeneric.lean)

The identification is with point sets. Edge adjacency, tile coverage,
and agreement with the photographed overlay remain separate questions.
[Research questions](walls-next.md)

## Independent finite comparison

At observer $9$, unit scale and closed observation radius two,
I enumerated the four-stage extraction directly from the finite
length test on the two uncolored center families. To test observations
through radius five, I represented each candidate as $5z=P(a)$
with $\operatorname{weight}(a)=0$ and a common residue modulo five
in its coordinates. For an accepted point, the label $T^ka$
satisfies one of the two tests
$T^ka+5\Omega\in5A_4$ or $T^ka+4\Omega\in5A_4$, with its
corresponding length at most $10F_{k+2}$. The overall signs
are immaterial to the second length test. The internal norm
of $a$ is at most $10\varphi+25/\varphi^k<25$ for $k\ge6$.
Fourier inversion bounds each integer coordinate by 20, since
$|P(a)|\le25$. I iterated $T$ directly, formed the intersections
and the neighbor sets, and compared the result to a separate
enumeration using the four supporting-line tests at
$u=(-1)^k/101$. All squared norm and window comparisons used
exact integer arithmetic in $\mathbb Z[\varphi]$.

| Starting stages | Layer counts in order $1,2,3,4$ | Total |
| --- | --- | ---: |
| 6 and 8 | 2, 6, 7, 1 | 16 |
| 7 and 9 | 1, 7, 6, 2 | 16 |

The sets agreed in all four comparisons. The parity patches shared
10 points. The closed model at $u=0$ had 30 points on the same disk
and contained both parity patches. The enumeration checks concrete
stages and boundaries using the observable-center formula. The
uniform statement for all sufficiently late stages comes from Lean.

## Formal verification

The [public umbrella](../../TDCSG/Walls.lean) exposes all eleven
modules. `GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`
passed 9,174 jobs with no wall warnings. The build replayed 20
existing unused tactic warnings in `CriticalRadius/Eight.lean`
and `CriticalRadius/Twelve.lean`.

| Defining module | Public theorem records |
| --- | ---: |
| `Observer` | 7 |
| `ObserverGeneric` | 2 |
| `ObserverOffset` | 9 |
| `ObserverParity` | 2 |
| `ObserverPenrose` | 3 |
| `ObserverPeriod` | 8 |
| `OffsetShift` | 1 |
| `PenroseGeneric` | 9 |
| `PenroseWindow` | 7 |
| `PentagonHull` | 3 |
| `PentagonStar` | 5 |
| Total | 56 |

Using Lean 4.36.0, I selected these eleven modules in the
[wall inventory and replay recipe](referee-report-walls-orbit.md#reproducing-the-replay).
The counts include generated equations in the public theorem records.
All 56 records matched `#print axioms` and appeared among 21,742
distinct theorem names in the `leanexport` data. The only axioms
in both checks were `propext`, `Classical.choice` and `Quot.sound`.
The [export decoder](referee-report-physics-kernel.md#reproducing-the-replay)
checks the theorem names and axiom records.
`leanchecker --from-export` accepted the export in an empty
default kernel environment.

Eight fresh examples with only `import TDCSG` checked the scale-$3/2$
criterion with independent physical radii, recovery of the alternating
window on the radius-two disk, the shifted five-neighbor identity,
both uniform four-stage identities, nonsingularity of $1/101$,
generic realization, and radius-two recovery for all sufficiently
large reciprocal integer denominators. I rendered the corrected
four-stage union in the proof note with TeX and checked all four
terms and the normalization.

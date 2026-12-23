# Independent review of repeated rational weights and sextic shift spans

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The repeated-weight graph equivalence and the sextic small-pair criterion both
passed fresh Lean checks. The published Darmon–Merel theorem completes the
rational fibre argument in writing. The geometric obstruction at a sextic
first radius remains a possibility, with a dense algebraic example of the
underlying rank-four span.
[Repeated-weight proof](physics-repeat-fibre.md) ·
[Sextic shift proof](critical-cubic-rank.md)

## The repeated rational fibre

The invariant is $K=(abc)^5(a^2+b^2+c^2)$ for signed, zero-total rational
weights. The reference $(1,1,-2)$ has $K=-192$. The exact equivalence
`graph_collision_iff_residual` quantifies over finite graph contractions with
at most 17 edges and a fixed nonempty finite replica type. It requires a
genuinely different unordered triple. Permuting the entries preserves
the graph gaps. The fresh control swaps two distinct entries to check
this through the public graph interface.
[Physics overview](../physics.md#717-which-averaging-schemes-preserve-the-signal) ·
[Graph gap theorem](../../TDCSG/Physics/SingleRepeatGraph.lean) ·
[Collision equivalence](../../TDCSG/Physics/RepeatFibre.lean)

The primitive direction uses positive coprime $a,b$ and a nonzero rational
scale. The two norm cases reduce to signed integer bases $X,Y,Z$ with
$XYZ\ne0$, positive $B$, and $\gcd(|X|,|Y|)=1$. The split locations of
$2$ and $3^7$ are excluded modulo 103. The reverse construction rescales
$(X^{17},Y^{17},-MZ^{17})$ by dividing by $k(XYZ)^5B$, with $k=1,9$ for
$(M,C)=(2,3),(4374,1)$ respectively. In both cases the two pure powers are
odd by coprimality and the even coefficient $M$. The first residual branch
imposes $X\ne Y$. In the second branch equality of the two bases would
force $B^{17}=3$. Hence the reconstructed values are pairwise distinct.
[Norm cases and signed systems](../../TDCSG/Physics/RepeatFibreSystems.lean) ·
[Reverse construction](../../TDCSG/Physics/RepeatFibre.lean)

The published Main Theorem, parts 1 and 2, excludes signed integer
solutions of $x^n+y^n=2z^n$ for $n\ge3$ and of $x^n+y^n=z^2$ for
$n\ge4$ when $\gcd(x,y,z)=1$ and $xyz\notin\{0,1,-1\}$. Both parts
are unconditional. The first reduction uses coprimality of $X,Y$,
nonzero bases, and $X\ne Y$. If all three absolute values were one,
$X\ne Y$ would give opposite signs and force $Z=0$. The second reduction gives
$(XY)^{17}+B^{17}=(4374Z^{17})^2$. Any prime common to $XY$ and $B$
would divide both $X$ and $Y$ by the norm equation. The square root
is a nonzero multiple of 4374. The signs of $XY$ and $Z$ require no
additional input from the published theorem. These are precisely the
checks performed by `progression_of_solution` and `square_of_solution`.
Thus degree 17 is the minimum for separating the reference from any
other unordered zero-total rational triple. In Lean this conclusion
takes `ProgressionTheorem` and `SquareTheorem` as explicit arguments.
[Darmon–Merel, published version, pp. 81–82](https://math.mcgill.ca/darmon/pub/Articles/Research/18.Merel/pub18.pdf#page=3) ·
[Lean reductions and cost](../../TDCSG/Physics/RepeatFibre.lean)

I separately enumerated the seventeenth powers, including zero, for
the seven primes listed in the proof note. Filtering $r$ by
$r+1\in M S$ and $r^2+r+1\in C S$ gave $\{1\}$ and $\{-1\}$
respectively at each prime. Their product is $3040079756140921831$.
The library implications `dvd_sub_powers_103` and `dvd_z_103`
cover the prime 103. The other six primes were checked by exact
finite computation. These congruences also admit the respective
diagonal and zero-base controls.
[Modular proofs](../../TDCSG/Physics/RepeatFibreModular.lean)

## Small pairs at sextic orders

In `pairs_iff_line`, $S$ consists of algebraic integers in the
rotation field, each equipped with a finite bound on its conjugates.
The bound can vary with the generator. The slope is irrational and
belongs to the real subfield. This field has degree three, so the
first three powers of the slope span it over the rationals. The
proof of necessity works with the rational span $W$ of integral
paired shifts. If the ambient rank is at least five, the dimension
test gives a triple. When the ambient rank is at most four,
$W\cap aW$ gives a triple if $W$ has rank at least three. The short
integral pairs force rank at least two, and at rank two force
collinearity. Then $W+aW$ lies on a real line of rational rank at most
three, again giving an intersection. In the converse, denominator
clearing followed by the density of $\mathbb Z+a\mathbb Z$ yields
arbitrarily small integral pairs.
[Real cubic field](../../TDCSG/CriticalRadius/CubicRankField.lean) ·
[Pair and gap criteria](../../TDCSG/CriticalRadius/CubicRank.lean)

The critical-orbit results use the actual equal-slope frame differences,
a positive shift cutoff, and an infinite orbit at the first radius.
`line_or_rank` and `exists_pair_at_critical` also assume the radius
is nonalgebraic. The unconditional disjunction
`firstRadius_trichotomy` leaves open which alternative holds at orders
7, 9, 14 and 18. If algebraicity and all-phase placement both fail,
the same seed-dependent cutoff works for every irrational slope.
Each fixed slope has its own positive gap, valid at all smaller cutoffs
by inclusion. The placement conclusion is an infimum over radii, with
one pair of words at each permitted radius for all phases and a
possibly phase-dependent trajectory.
[Critical-orbit theorem and placement definition](../../TDCSG/CriticalRadius/CubicRankCritical.lean) ·
[Overview](../supercritical-radii.md)

The dense rank-four example is generated inside the rotation field
by $1,a,q,aq$, with $a=q+q^{-1}$. The fresh control exhibits its
coexisting rational pairs and integral gaps. Its rational span has
a nonzero pair at every nonzero real field slope. Its integer span
has a positive gap at every fixed irrational slope. A separate
control gives arbitrarily small integral pairs at slope one in any
dense integer span. Disk realization of the rank-four example
remains open.
[Dense example](../../TDCSG/CriticalRadius/CubicRankExample.lean) ·
[Downstream controls](../../scripts/reviews/FibreCubicReview.lean)

## Replay

I freshly elaborated all eight track modules, `TDCSG.Physics` and
`TDCSG` in a private build directory, using the normal build for
unrelated imports. Both existing scripts and the fresh `import TDCSG`
script passed with warnings treated as errors. The 37 axiom reports
used only `propext`, `Classical.choice` and `Quot.sound`.
The coordinator owns independent kernel replay.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build +TDCSG.Physics.RepeatFibre +TDCSG.CriticalRadius.CubicRankCritical \
  +TDCSG.CriticalRadius.CubicRankExample +TDCSG
caffeinate -i lake env lean -DwarningAsError=true scripts/physics/RepeatFibre.lean
caffeinate -i lake env lean -DwarningAsError=true scripts/critical-radius/CubicRank.lean
caffeinate -i lake env lean -DwarningAsError=true scripts/reviews/FibreCubicReview.lean
```

A graph tie supplies a solution of a restricted arithmetic problem,
and a solution supplies a graph tie. For sextic placement, the
missing converse runs from a prescribed rational shift span to
reachable frame differences with controlled prefixes. In the
rank-four alternative the nested rational spans stabilize at each
seed. The next geometric test is whether legal frame returns carry
that stabilized span into itself with a rotation whose rational
degree exceeds two. Such a rotation would be incompatible with
both the rank four of the span and degree six of the field.

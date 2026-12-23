# Independent review of simultaneous ranks and reciprocal exits

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [large modulus theorem](tensor-laminar-power.md) selects a single
summand at every cut in the specified family. The
[reciprocal exit test](holonomy-reciprocal-grid.md) identifies a
folded probability law from calibrated readings. Both arguments use
a finite test whose effect on the desired target can be computed
exactly. Their error bounds measure different quantities.

## Permuting many copies

1. The [integer trace](../../TDCSG/Tensor/LaminarPowerTrace.lean)
   comes from the rational regular representation restricted to
   the span of subgroup invariants. Translating on the left only
   needs the weaker containment condition in `Family.conj`.
   Translating on the right preserves each invariant space.
   Extending the dual coordinates to the ambient function space
   puts the inverse trace function in the same span. The operator
   $\sum_{u\in H}L_{ug}$ lands in that span, so the ambient and
   restricted traces agree. The sole possible diagonal term is
   $u=g^{-1}$ and contributes the full group order. This gives
   the coset sum even when $H$ is nonnormal. Mathlib supplies
   integrality of the character and integral closedness of
   $\mathbb Z$. The [projection proof](../../TDCSG/Tensor/LaminarPowerProjector.lean)
   uses a finite-dimensional complex inner product space for
   `Certificate.projection`. Orthogonality follows by averaging
   against each fixed vector. No irreducible decomposition or
   external tensor theorem enters this proof.
2. The [slot action](../../TDCSG/Tensor/LaminarPowerSlots.lean)
   precomposes a coefficient array with a shuffle on just one
   side. Nesting conjugates the smaller shuffle within the same
   permutation group, leaving its central combination unchanged.
   Disjoint shuffles commute directly. This handles repeated cuts
   too. For $h$ cuts and $t$ slots the denominator divides $(t!)^h$.
   The [rank expansion](../../TDCSG/Tensor/LaminarPowerRank.lean)
   uses the column basis at the assigned cut of each summand.
   The colors index the summand and the basis vector. Thus $h\ell$
   designated occurrences of the sum suffice, with arbitrary
   coefficients at the other slots. A zero rank contributes no
   colors. The quantifier in `Recovery` places the choice of
   summand outside the universal quantifier over cuts.
3. For crossing rank $D$ and internal counts $a,b'$ the overlap
   at permutation $g$ is $(ab')^tD^{\#\text{cycles}(g)}$. The
   power of $ab'$ uses **all** slots. Only the crossing word must
   be invariant. Taking the trace on words gives the
   [exact lost mass](../../TDCSG/Tensor/LaminarPowerMass.lean).
   Restricting a colored set to $\ell$ slots shrinks its stabilizer.
   Thus the multisets in the [dimension bound](../../TDCSG/Tensor/LaminarPowerDimension.lean)
   suffice, even with unused colors. If $r=0$ and $\ell>0$ there
   is no allowed coloring. Otherwise $rD\le D^2\le\ell$ bounds
   the multiset count by $2^{2\ell}\le2^t$. The two factors
   of at most $2^t$ and $(r/D)^\ell\le2^{-4t}$ leave squared
   loss at most $2^{-2t}$ relative to the input. Telescoping
   contractions costs at most $h2^{-t}\le1/4$ in relative length.
4. In the [mixed expansion](../../TDCSG/Tensor/LaminarPowerGrid.lean)
   a product with fewer than $t/4$ small-error slots and fewer
   than $t/2$ divisible slots has enough copies of the sum to be
   killed. For the other terms with fewer than $t/4$ small-error
   slots, clearing the mesh gives $q+b$ bits per divisible slot.
   Hence the scaled projection has step $2^{(q-b)t/2}$. Bound
   its length on the product **before** expanding $Z+G=Y-E$.
   This is essential when large entries cancel. The strict
   modulus inequality makes that length smaller than one step.
   The rest of the expansion costs at most
   $(81/256)^{t/4}\|Y\|_F^t$, strictly below the retained length.
   The [finite theorem](../../TDCSG/Tensor/LaminarPower.lean)
   allows equality in $256^2\|E\|_F^2\le\|Y\|_F^2$. Its lattice
   hypotheses apply to the sum and the divisible error.
5. On the [triangle](../../TDCSG/Tensor/LaminarPowerTriangle.lean)
   every site split misses an edge. Each singleton still crosses
   two edges and has rank $2^{56}$. The minimum integral $q$
   satisfying the stated sufficient inequality at $b=100$ and
   $\ell=2^{112}$ is $880$, since its right-hand threshold
   for $q$ is $186+6(112+\log_2 12)$. The example uses $882$.
   The rank guarantee is $2^{56-48}/2=128$. A fresh client used
   arbitrary complex $A$ and arbitrary integer array $z$, with
   $G=2^{882}z$, $E=Y/256$ and summands $A,Y-E-G-A$. This checks
   simultaneous applicability at the relative error boundary,
   including unbounded cancellation.
6. The [price theorem](../../TDCSG/Tensor/LaminarPowerPrice.lean)
   requires nonnegative weights and local restrictions. Source
   alphabets, occurrences and label patterns can vary. The same
   recovered term works at every edge before taking logarithms.
   In `price_limit` the modulus and error bounds are eventual,
   the decomposition and mesh are supplied for every index, and
   the source index may depend on the power. For the written
   combination with [sampling](tensor-laminar-field.md#growing-grid-precision-by-sampling-alphabets-written),
   failure of the modulus test implies $q_k\le b_k+O(k)$.
   Since $q_k\ge1$ and $b_k/q_k\to0$, this gives $b_k=o(k)$ on
   the failing indices. Sampling needs a compatible cut splitting
   every used label. The triangle below the modulus threshold
   remains a useful test for reducing the denominator.

**Independent finite checks.** For three slots, one color and
$\ell=3$ the bad space is the symmetric space. To test a nonnormal
subgroup instead, I used $\ell=2$ and one color. The allowed
transpositions give the sign projection as complement. With
$c(g)=6\mathbf1_{g=1}-\operatorname{sgn}(g)$ all three order-two
subgroups satisfied the coset equations. Applying the signed sum
of six permutations to a basis address with nine distinct entries
verified $P_{\rm int}^2=6P_{\rm int}$ at each of eight cuts of
three sites. Of 64 ordered pairs the 58 nested or disjoint pairs
commuted on that address and the six crossing pairs failed.
For $a=2,b'=3,D=4$, permuting the row words of all $24^3$
supported addresses gave squared lengths $13824$ initially,
$864$ retained and $12960$ lost after dividing by the group order.
The latter equals $6^3(4^3-\binom43)$.

## Reciprocal laws and calibrated measurements

1. In the written Fourier argument, $\int\phi=\mathbb E X^{-1/2}$
   by Tonelli. The substitution for Brownian exit time is
   $X=2L^2\tau/\pi$. At an individual cut the odd sine series
   for the density has coefficients $(2\pi/L)e^{-n\pi^2|v|/L}$.
   Fourier transformation gives $4\pi n/(n^2\pi^2+4L^2u^2)$,
   as does integration by parts in the cut variable. The density
   is positive and integrates to one. Mixing **after** this
   calculation avoids requiring integrability of $1/\sin(\pi t)$
   in the starting law. This covers singular continuous measures
   and laws accumulating at either end of the open interval.
2. After multiplication by $1+e^{-2Lv}$ the signed atomic side
   has finite variation upon weighting each rate $s$ by $e^{-s}$.
   This makes comparison of the positive integer transform values
   a compact moment problem. Below $2L$ only the first sequence
   of odd rates remains. The two positive component measures on
   the other side must each be supported there. Hence $Mt$ and
   $M(1-t)$ are positive odd integers almost surely for
   $M=2L^2/\pi^2$. Their sum forces $M=2r$, $L=\pi\sqrt r$.
   The first sine coefficient is strictly positive. For the
   converse the finite grid ensures exponential decay at infinity.
   The full periodic sine normalization is $1/\sqrt{4r}$.
   Combining both halves gives $1/\sqrt r$ on the lower odd
   entries. Reflection pairs carry their combined mass and a
   midpoint contributes twice its mass to the table.
3. The [Lean support test](../../TDCSG/Continuation/ReciprocalGrid.lean)
   allows arbitrary probability measures carried by the **closed**
   interval. For $L,h>0$ the cosh coordinate identifies only
   reflections. The doubled factors and the possible single
   midpoint factor have exactly the required zeros. The branch
   at index zero in `decode` uses index one twice. The free constant
   is total mass one. Removing every copy of a root gives the
   folded mass including a midpoint only once. The
   [finite sine test](../../TDCSG/Continuation/ReciprocalGridSine.lean)
   then doubles that midpoint. At $r=1$ both extreme columns
   coincide and `family` counts both contributions.
   At $r=0$ the grid is empty and no probability law passes.
   The physical calibration in `raw_dirac` is $L=-M\log w$ for
   $0<w<1$, with $M=n+1$ in the marked inverse. Reciprocity
   imposes the further scale constraint from step 2.
4. For arbitrary distinct positive frequencies the exponential
   zero bound counts multiplicity. A zero with derivative zero
   at a strict folded node gives two double zeros under reflection.
   At a midpoint, vanishing forces the derivative to vanish too.
   The $r$ conditions exhaust the $2r$ possible zeros. Inverting
   folded weights uses only the constant and one fewer kernel
   than the number of folded nodes. For any shorter deterministic
   transcript at the fully occupied law, an affine supporting
   function would have too many zeros. An interior point of the
   resulting convex hull can be enclosed in a simplex with vertices
   realized by positive smooth densities, by approximation and
   openness of strictly positive barycentric coordinates. This
   gives exact matching of every adaptive query. With no queries
   the uniform law suffices. The lower bound is worst case and
   assumes a fixed known scale and absolute calibration.
5. The [formal noise estimate](../../TDCSG/Continuation/ReciprocalGridNoise.lean)
   bounds the expected polynomial by
   $\epsilon\cosh(rLh)\prod_{a\in A}(1+|a|)$. Each recurrence
   averages the two adjacent errors before adding the root term.
   In the written distance bound the cosh difference contributes
   $2(Lh)^2|t-s||t-(1-s)|$ per root. Every distance except a
   nearest one is at least $1/(2r)$. Thus the expected squared
   distance is $O(\epsilon)$. The value and derivative interpolation
   for rounded masses has $r$ independent conditions by the same
   multiplicity count. This improves each rounded folded mass error
   to $O(\epsilon)$. Symmetric splitting of one atom and transferring
   a small mass to a fixed off-grid point give the sharp folded
   transport exponent $1/\max(2,p)$ for finite $p\ge1$. These
   constants depend on the design.
6. For exact arithmetic I chose $Lh=r\log 2$ and tested coordinates
   $\cosh(k\log 2)$ for $0\le k\le r$, $1\le r\le16$.
   All 152 recurrence values equalled their direct products.
   They vanished precisely when $r-k$ was odd. All 408 mass
   interpolations at supported coordinates agreed with the
   indicator. In the [six-bin collision](../../scripts/continuation/ReciprocalGrid.lean)
   the off-grid polynomial expectation is $567/2560$. The third
   cleared reading exceeds that of the equal-weight grid law
   by $567/640$. The latter law fails the sine equation.

## Arithmetic and external input

The [arithmetic module](../../TDCSG/Continuation/ReciprocalGridArithmetic.lean)
reduces coprime multiplication to full multiplication when the
first argument is a unit. The auxiliary table zeroed on nonunits
still changes sign at the half-period because $M$ is even.
For the written implication from a Dirichlet polynomial times
one character series, lift units avoiding the primes of the
character modulus and the indices of all nonconstant polynomial
terms. Products of these lifts still avoid all those primes.
The coefficient at one is normalized to one.

With $N=2M$ and $m=\varphi(N)$, Parseval bounds the common Fourier
magnitude at unit frequencies by $\sqrt N$. The sum of squared
sines there is $m/2-\mu_{\rm Möb}(M)$ by summing the two lifts
of each unit modulo $M$. This forces $m^2/N<6$ above $60$.
The factors at $11$ and above already exceed six. With $7$ the
only possibility is $28$, with $5$ the possibilities are $20,60$,
and with primes only $2,3$ they are $4,8,12,16,24,36,48$.
Thus the bounded Lean reduction through $M=30$ suffices.
I also enumerated the lower unit products directly for every
multiple of four through $60$. Only $4,8,12,20,24$ were closed.
At $16$ the coprime lift $3,19$ would require a real square
to equal $-1$.

At $20,24$ the fifth and third frequencies respectively force
the remaining odd nonunit entries to vanish. At $12$ the relative
middle entry is $\sqrt3-1$, so the relative folded probability
is $(\sqrt3-1)/2$. Writing the coefficients as pairs in
$\mathbb Z[\sqrt3]$ verified multiplication on all 8,709 coprime
ordered pairs $0\le i,j<120$. The square at three fails.
The factor $1+\sqrt3\,3^{-s}$ contributes zeros on the line
$\Re s=1/2$ and none to its right.

I checked [Saias and Weingartner, Theorems 1(ii) and 2](https://arxiv.org/pdf/0807.0783#page=2).
Failure of the single-character factorization leaves at least
two primitive components with nonzero ordinary Dirichlet
polynomials. The distinct-zero lower bound applies in a fixed
open strip just to the right of one. This implication remains
external. The paper's zero theorem and the written Fourier,
adaptive sampling and transport arguments are outside the
following kernel replay.

## Reproduction

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG TDCSG.Continuation.ExitWalkExamples \
  TDCSG.Continuation.ReturnResolventExamples TDCSG.Tensor.LaminarExamples \
  TDCSG.Tensor.LaminarFieldExamples
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/ReciprocalGrid.lean
```

The aggregate built in 10,582 jobs on Lean 4.36.0, with eight
existing unused-tactic warnings in `CriticalRadius/Eight.lean`
and twelve in `CriticalRadius/Twelve.lean`. All fifteen new modules
also passed individual `lake env lean` checks without warnings.
I found no proof placeholders, `native_decide` or new axioms in
these files or the script. All seven examples in the script
passed. The project test driver passed 4,654 self-tests, checked
sixteen animations with no engine errors and found no label gaps
below three pixels. Those checks exercise the orbit engine and the
animations.

Fifteen examples passed in three fresh clients. With `import TDCSG.Tensor`
I tested both sides of the triangle modulus threshold, the absence
of a common split, the price at power two and the cancellation
example above. With `import TDCSG.Continuation` I checked endpoint
rejection, reflected pair mass at five sixths, first occupancy at
$r=1$, the recurrence at general index and rejection of fourteen
bins. With `import TDCSG` I checked a triangle width, period twelve,
coprime multiplication, failure of complete multiplication and
a two-root error bound of $9/100$.

| Module | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| LaminarPower | 3 | 1 | 0 | 0 | 0 |
| LaminarPowerBound | 6 | 1 | 0 | 0 | 0 |
| LaminarPowerDimension | 1 | 2 | 0 | 0 | 0 |
| LaminarPowerGrid | 14 | 6 | 0 | 0 | 0 |
| LaminarPowerMass | 1 | 1 | 0 | 0 | 0 |
| LaminarPowerPrice | 3 | 0 | 0 | 0 | 0 |
| LaminarPowerProjector | 7 | 3 | 0 | 0 | 0 |
| LaminarPowerRank | 3 | 2 | 0 | 0 | 0 |
| LaminarPowerSlots | 6 | 7 | 0 | 0 | 0 |
| LaminarPowerTrace | 5 | 9 | 1 | 1 | 1 |
| LaminarPowerTriangle | 9 | 6 | 0 | 0 | 0 |
| ReciprocalGrid | 22 | 10 | 0 | 0 | 0 |
| ReciprocalGridArithmetic | 19 | 4 | 0 | 0 | 0 |
| ReciprocalGridNoise | 3 | 1 | 0 | 0 | 0 |
| ReciprocalGridSine | 9 | 7 | 0 | 0 | 0 |

All 174 public declarations passed `#check` and `#print axioms`.
The generated matcher `decode.match_1` triggered Lean's warning
about unstable names. Both printed and exported axiom sets were
exactly `propext`, `Classical.choice` and `Quot.sound`. The default
Lean kernel accepted the 308,369,074-byte export from an empty
environment. Every selected name matched its kind among 35,404
theorems, 9,750 definitions, 919 inductives, 1,016 constructors
and 921 recursors.

Use the [export procedure](referee-report-physics-kernel.md#reproducing-the-replay)
with the [kind extension](referee-report-walls-star.md#reproducing-the-replay).
Select the defining modules in the table, prefixing each
`LaminarPower` name with `TDCSG.Tensor.` and each `ReciprocalGrid`
name with `TDCSG.Continuation.`. Include generated declarations.
Add `#check` for each name before the axiom commands.

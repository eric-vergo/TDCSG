# Sturmian center choices and coded returns

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**No bounded walk can follow a raw Sturmian center sequence** if
each letter acts by the prescribed rotation at its center. This holds
at every pair of orders $m,n>1$, including seven, at every radius.
It even holds for fixed powers nonzero modulo their respective orders.
The sequence here is the difference of consecutive floors of
$x+i\alpha$ for irrational $0<\alpha<1$, or of consecutive ceilings,
with any real intercept and either assignment of the two labels.
Every turn must act. Allowing the identity outside the disk changes
the problem.

[Sturmian.lean](../../TDCSG/CriticalRadius/Sturmian.lean) proves
`Flippable.no_turns` and `Flippable.no_powers` without injectivity.
Their bound on distances to two arbitrary reference points covers
ordinary boundedness and two different finite disk radii by taking
the larger radius. For an `ActiveFrameRay`, `Flippable.no_ray`
evaluates the frames at the seed and uses the pulled-back disk tests.
The lower-word specialization is `no_ray`.

## A finite cost

[SturmianFlip.lean](../../TDCSG/CriticalRadius/SturmianFlip.lean)
works in a real inner product space. Let $A,B$ be isometries with
$d(ABz,BAz)\ge D>0$ everywhere. Suppose every finite factor $W$
occurs inside both $U$ and $V$ for some pair of factors $UABV,UBAV$.
Trim the left and right ends of both factors at the same occurrences
so that $W$ starts the first context and ends the last. This is
`Flippable`.

Take walks for those two factors with unrelated initial points.
The distances between them just before and just after the interchange
sum to at least $D$ by the triangle inequality. They stay at least
$D/2$ apart throughout one common context. On its copy of $W$, take
the pointwise midpoints. Isometries preserve these midpoints. For the
common reference point $c$ of the current letter,
$$
 d((x+y)/2,c)^2 =
 \tfrac12(d(x,c)^2+d(y,c)^2)-\tfrac14d(x,y)^2.
$$
Thus `Flip.save` reduces the squared budget by $D^2/16$.
For a nonempty root factor with $k$ nested levels of paired
extensions, `FlipTree.bound` forces a common squared budget at the
leaves of at least $kD^2/16$. Arbitrary depth rules out any fixed
budget even with separate seeds for every factor. No bound on the
length needed to realize depth $k$ is claimed.

[SturmianWord.lean](../../TDCSG/CriticalRadius/SturmianWord.lean)
proves `flippable_bit`. Each finite floor pattern persists under
sufficiently small positive perturbations, including a pattern
starting at a tie. Density modulo one places two copies of $W$
on opposite sides of an integer crossing, using increments
$-\alpha$ and $\alpha$ away from the crossing. Irrationality
isolates that floor from all other jumps in the finite window.
A small negative perturbation interchanges $10$ and $01$.
Density realizes both windows in the original one-sided sequence.
Complementing the lower word with slope $1-\alpha$ and intercept
$-x$ gives `flippable_upper`.

## Which coding is excluded?

For unit complex slopes $a,b$ about $-1,1$, `gap` gives
$D=2|1-a||1-b|$. More generally, the two compositions of direct
plane isometries have identical slope. Their difference is constant,
so boundedness forces commutation by `Flippable.commute`.
For two fixed equal-order words with every intermediate test valid,
`Flippable.words` gives commutation of their global actions.

The [fivefold Fibonacci record](../../TDCSG/Physics/Fibonacci.lean)
records whether a return has length six. By `flippable_record` it
cannot be replayed directly as center choices. Its return paths
remain valid. In fact `translation_walk` exhibits the bounded phase
walk $\{x+i\alpha\}$ with commuting increments $\alpha$ and
$\alpha-1$. The next test for a proposed return coding is to identify
the actual words for each label and check whether they have fixed
global actions. A length alone need not determine a word. These
results decide neither Penrose geometry nor algebraicity of a radius.

## When the same two words recur

[SturmianSlope.lean](../../TDCSG/CriticalRadius/SturmianSlope.lean)
proves a stronger restriction for the lower coding. Assume a bounded
walk with infinitely many distinct endpoints uses two fixed maps
$A_b(z)=u_b z+v_b$ with $u_b^n=1$, $n>0$. For either $b$,
commutation implies that $(A_b(z)-z)^n$ stays constant along the walk.
If $u_b\ne1$ this leaves at most $n$ endpoints. Thus both maps are
translations.

Let $y_i$ follow the bounded real translation control above. Then
$z_i-y_i(v_0-v_1)$ has constant increment $v_0-\alpha(v_0-v_1)$,
which must vanish by boundedness. Equal translation vectors would
both vanish, contradicting infinite range. So `rigidity` gives
$$
 \alpha=\frac{v_0}{v_0-v_1}.
$$
By `slope_mem` every field containing the two displacements contains
the slope. This applies to mixed affine actions given the common
exponent and field hypotheses. For two fixed signed words of one
order $n$, `word_slope` derives those hypotheses and boundedness
from valid disk tests. Even the empty word is allowed.

For the golden slope $\alpha=1/\varphi$, `alpha_mem_iff` proves
$$
 \alpha\in\mathbb Q(\zeta_n)\quad\Longleftrightarrow\quad 5\mid n.
$$
Indeed $\alpha=\zeta_5+\zeta_5^{-1}$. Membership would make
adjoining $\zeta_5$ cost at most a quadratic extension. If $5\nmid n$
the field obtained contains a primitive $5n$-th root and therefore
has at least four times the original degree. The converse follows
from the trace identity. Consequently `five_dvd_of_record` rules out
infinitely many endpoints at seven even with two fixed valid words
selected by the fivefold return record. When both words and radius
may be chosen, the [realization theorem](transport-synthesis.md#which-slopes-occur)
makes divisibility by five sufficient. A prescribed pair at a given
radius still needs its own legality tests.

Background on [Sturmian asymptotic pairs](https://arxiv.org/abs/2011.08112)
and [bounded isometric cocycles](https://arxiv.org/abs/1101.3523)
provides context. The finite argument uses neither characterization.

Run `lake build TDCSG.CriticalRadius.Sturmian` and
`lake env lean scripts/critical-radius/Sturmian.lean`. The [checks](../../scripts/critical-radius/Sturmian.lean)
include an actual first-radius ray at $(7,14)$, the ceiling seam,
a sevenfold exclusion, the fivefold return control, and a single
interchange of opposite half turns with squared cost at least four.

For the field tests run `lake build TDCSG.CriticalRadius.SturmianSlope`
and `lake env lean scripts/critical-radius/SturmianSlope.lean`. The
[slope checks](../../scripts/critical-radius/SturmianSlope.lean) test membership at
five and 35, exclusion at seven and bounded affine data at $(7,14)$.

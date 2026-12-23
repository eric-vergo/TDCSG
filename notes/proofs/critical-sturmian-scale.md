# Scale collapse, slope changes and loop rotations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Lean results.** At equal orders [$n=5$ or $n\ge7$](../../TDCSG/CriticalRadius/Nonempty.lean),
write $R$ for the first infinite-orbit radius.
Fix irrational $0<a<1$. A placement uses two chronological
words for all phases of the lower mechanical coding. Their global
translations are $ad$ and $(a-1)d$, with $d\ne0$. We charge both ends
of each branch, including the common seam. These are selected returns.

## Fixed slopes

[Scale.persist](../../TDCSG/CriticalRadius/SturmianScale.lean) gives,
for every $\varepsilon>0$, one $t>R$ such that **every** placement at
$t$ with $\lVert d\rVert\ge\varepsilon$ has a placement at $R$ with
the same $a,d$. The base and words may change. The longer branch has
length at least $\varepsilon/2$. Its translation has the length of
the shorter branch. The [wide-word bound](../../TDCSG/Family/WideWord.lean)
therefore bounds both lengths away from zero. Its midpoint argument
reduces each squared radius by a quarter of the squared branch length,
giving a finite menu for both words. Each pair determines $a,d$ and has
an attained [placement minimum](critical-sturmian-placement.md).

Thus attainment is equivalent to a positive lower bound on an available
scale at every enlargement. It implies $R$ algebraic and $R^2$ in the
rotation field $K$. If $R$ is nonalgebraic, scales collapse uniformly
even over varying slopes. By `infimum_iff`, $R$ is the placement infimum
exactly when it is attained or arbitrarily small scales are available
at every enlargement. The theorem leaves their possible overlap open.

[Small.transfer](../../TDCSG/CriticalRadius/SturmianScaleTransfer.lean)
preserves the small-scale property for
$b=(ia+j)/(ka+l)$ in $(0,1)$ with integer coefficients and nonzero
denominator. For irrational $b$ this is reversible. At the seam the two
legal translations generate $h=(ka+l)d$ and $bh$. The
[rounding theorem](critical-quartic-tracks.md) bounds the extra radius
for both new words on the full segment by $2\lVert h\rVert$ plus the
sum of generator lengths.

When $\varphi(n)=6$, expand $b$ and $ab$ in the rational basis
$1,a,a^2$ of the real cubic field and eliminate $a^2$. Thus one
**unattained** first-radius infimum forces `CubicRank.Placement`, the
same infimum for every irrational field slope in $(0,1)$. At a
nonalgebraic $R$ all these fixed slopes succeed together or fail together.

## Loops and varying slopes at orders 7, 9, 14 and 18

[Holonomy](../../TDCSG/CriticalRadius/SturmianScaleHolonomy.lean)
assumes that some irrational field slope in $(0,1)$ has placement
infimum strictly greater than $R$. A slope with infimum $R$ and no
placement at $R$ gives the preceding all-slope conclusion instead.
Under the strict gap, at one positive jump tolerance every closed
chain of infinite critical seeds
has factor $u$ satisfying $u^6=1$, hence $u=1$ at seven.
`thick_holonomy` gives a common tolerance throughout a right neighbourhood
of $R$, including newly infinite seeds. `thick_orientation` gives a
locally constant label transforming by $u^6$ at a strict enlargement.

Indeed a gap excludes a [real cubic line](critical-cubic-rank.md)
in the short-shift span even at a small enlargement, uniformly in
the seed. A persistent loop of forbidden factor would supply short
shifts $u^j x$ for $j=0,\pm1,\pm2$ there. The irrational trace
$u+u^{-1}$ and its square applied to $x$ then give such a line.
Compactness makes the tolerance uniform. `descend` pushes entire chains
down using [nearby active turns](../../TDCSG/CriticalRadius/OrbitChain.lean).
If $R$ is also nonalgebraic, `stable_space` and `transport` give
uniformly stable rank-four spaces that transform by $u$ itself.

[Density](../../TDCSG/CriticalRadius/SturmianScaleDensity.lean)
assumes nonalgebraicity alone. At every enlargement, about every infinite
critical seed, each irrational real field element $a$ gives arbitrarily
small placements in every open slope interval inside $(0,1)$, with
$il-jk=1$ and $ka+l>0$. One rational pair of shifts suffices. After
clearing denominators, make a primitive row small, complete it to a
basis and reduce the other row modulo it. A second matrix sends the
ratio into the desired interval. The slope can change with scale.
For a target slope $0\le t<1$, `prefix_realization` matches any
finite lower mechanical prefix at the same phase by increasing $t$
slightly. The endpoint $t=1$ is excluded. At phase zero the first
bit there differs from the first bit for every slope in $(0,1)$.

**Limit.** The [checks](../../scripts/critical-radius/SturmianScale.lean) separate
varying and fixed slopes in a dense rank-four module. They also exclude
the full golden slope at seven despite the conditional finite-prefix
result. Whether $R$ is algebraic or placement holds at seven remains
open. A next test is to find nonidentity loop factors at arbitrarily
small tolerances, or prove an orientation exists independently.

**Background.** [Hearn et al.](https://arxiv.org/abs/2302.12950)
introduce the disk action. [Akiyama, §1](https://arxiv.org/pdf/2103.13619)
describes the floor convention and finite slope ambiguity.

```sh
lake build TDCSG
lake env lean scripts/critical-radius/SturmianScale.lean
```

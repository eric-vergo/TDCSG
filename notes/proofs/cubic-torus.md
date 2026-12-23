# A fixed torus rotation on arbitrarily small legal tiles

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Sevenfold theorem.** For closed disks centered at $-1,1$ of common
radius $s>1.623576155884372$, the orbit of zero contains a sequence
dense in a nondegenerate parallelogram of arbitrarily small diameter.
Choose any irrational $a\in(0,1)$ in $\mathbb Q(\zeta_7)$ in advance.
In the coordinates of the parallelogram, the sequence follows the fixed
translation $(a,a^2)$ modulo one. Four disk words suffice. At each point
of the half-open tile exactly one of them ends in the tile. Intermediate
turns need only be legal in their disks. Every infinite
subsequence of the marked positions has successive displacements of
rational rank three.

**Sextic threshold theorem.** Let $n\ge3$, $\varphi(n)=6$ and write
$R$ for the first infinite-orbit radius. If $R$ is nonalgebraic, then at
**each** infinite critical seed $p$ one of two conclusions holds.

1. The [cubic segment itinerary](cubic-itinerary.md) is available at $p$.
2. The planar exchange just described is available at $p$.

Each conclusion quantifies over every irrational $a\in(0,1)$ in
$K=\mathbb Q(\zeta_n)$, every $s>R$ and every positive diameter cutoff.
The choice of conclusion precedes those parameters. In the stable
rank-four alternative without a cubic line, the second conclusion holds
at every infinite critical seed.

[Lean theorems](../../TDCSG/CriticalRadius/CubicTorus.lean) ·
`Common` · `at_seed` · `stable` · `trichotomy` · `seven`

## A rotation that reads its own branch

Take real-independent sides $U,V$ and $D=aU+a^2V$. The four words
translate by $D-iU-jV$ for $i,j\in\{0,1\}$. At $p+xU+yV$ with
$x,y\in[0,1)$ the only returning choice has
$i=\mathbf1_{x+a\ge1}$ and $j=\mathbf1_{y+a^2\ge1}$. This follows by
comparing coefficients in the two independent directions. At the double
seam the chosen word returns to $p$, while the unwrapped word reaches
$p+U+V$. Every word is legal even on the closed parallelogram.

This coordinate rule is the product of two circle exchanges, as in
[Labbé, §4](https://arxiv.org/pdf/1906.01104#page=12). The problem here
is to realize it by legal translations of the disk action while shrinking
the physical tile at fixed $a$. The rule needs no external schedule.

[Placement](../../TDCSG/CriticalRadius/CubicTorusPlacement.lean) ·
`Placed.rotate` · `Placed.return_iff` · `Placed.next` · `Placed.orbit`

## What survives sparse sampling

For real $b,c$ with $1,b,c$ rationally independent, set
$m_k=p+\{kb\}U+\{kc\}V$ and $D'=bU+cV$. On every strictly increasing
subsequence the jumps span exactly $\langle U,V,D'\rangle_{\mathbb Q}$,
even with dependent sides. The expansion
$$
 m_k-p=kD'-\lfloor kb\rfloor U-\lfloor kc\rfloor V
$$
gives one inclusion. A rational linear functional killing the jumps is
constant on the selected marks. Bounded fractional parts imply that
$k(L(D')-bL(U)-cL(V))$ stays bounded along unbounded indices. The
coefficient vanishes, hence all three values vanish. Separating a
missing vector in the quotient proves equality. Real independence of
$U,V$ then gives rank three and distinct marks.

For $b=a,c=a^2$ the field basis $1,a,a^2$ excludes every nonzero
integer relation modulo one. The project's [character theorem](../../TDCSG/Smoothing/TupleTorusBasic.lean)
therefore gives dense forward multiples on the torus. The quotient map
is open, so every open patch in the interior square is hit by fractional
parts. Continuity gives all four edges in the closure. Density concerns
the full sequence. The rank assertion holds even for subsequences
converging to a single point.

[Rank](../../TDCSG/CriticalRadius/CubicTorusRank.lean) · `span_jumps` · `full` ·
[Density](../../TDCSG/CriticalRadius/CubicTorusDensity.lean) ·
`dense_marks` · `Placed.dense_orbit`

## Two directions in the rational span

Write $E\subset K$ for the rational span of the short shifts at a seed.
Assume $\dim E\ge4$ and that $E$ contains no full line over
$K\cap\mathbb R$. Then $W=E\cap aE$ has dimension at least two.
Choose $w\ne0$ with $w,aw\in E$. The space $F=E\cap\mathbb R w$ has
dimension at most two. Otherwise the [line rank test](../../TDCSG/CriticalRadius/QuarticTracksRank.lean)
gives a triple $x,ax,a^2x$ with $x\ne0$, hence a full cubic line.
If $W\subset F$, equality follows. Then $w=ax$ for some $x\in E$,
again yielding a triple. Thus some $av\in W$ lies outside $F$.
Now $v,w$ are real-independent and $v,av,w,aw$ all belong to $E$.

[Field argument](../../TDCSG/CriticalRadius/CubicTorusField.lean) ·
`directions` · `powers` · `reduction` · `shear` · `clear_direction`

## Shrinking at fixed slope

Write $a^3=P a^2+Q a+R'$ over $\mathbb Q$ and put $t=a-P$.
For each direction $v,w$ separately clear denominators by a positive
integer, retaining the same names. For $u=v,w$ the vectors
$u,au,tu,a^2tu$ now belong to the integer span. At index $k$, let
$j=\lfloor kt\rfloor$, $h=\lfloor kat\rfloor$ and form the row
$$
 X=ja-h,\qquad Y=kt-j,\qquad aX+a^2Y=k a^2t-ha.
$$
All three coefficients applied to either direction give integral
combinations. This remains true for differences of rows.

The complex row $X+iY$ equals $\{kat\}+(i-a)\{kt\}$. Here $1,at,t$
are rationally independent by an invertible rational change of basis.
Choose a convergent subsequence and take a tail with arbitrarily small
jumps. By the span lemma these jumps span both $1$ and $i-a$ over
$\mathbb Q$, so two jumps $(X_1,Y_1),(X_2,Y_2)$ have nonzero
determinant. Set
$$
 U=X_1v+X_2w,\qquad V=Y_1v+Y_2w.
$$
Both sides are tiny and independent. The combined translation
$aU+a^2V$ belongs to the same integer span. The construction itself
uses compactness and the span lemma alone.

[Integral sides](../../TDCSG/CriticalRadius/CubicTorusSides.lean) ·
`sides_of_directions` · `sides`

## Disk words and the two applications

At cutoff $\delta$ keep at most six shifts spanning $E$ and apply
denominator clearing to these generators. Choose
$\|U\|+\|V\|<\delta$. Every branch translation has norm at most
$\delta$. The bounded-excursion theorem `QuarticTracks.translate_span`
charges at most $7\delta$ above the starting radius for each word.
Another $\delta$ covers the closed tile, plus any distance to a new
base. This proves `of_directions`.

At an infinite critical seed under nonalgebraicity, either every
enlarged cutoff has a cubic line and `CubicItinerary.common_of_lines`
applies, or one enlarged cutoff lacks a line. Every smaller cutoff
at the original radius then lacks a line, so `CubicRank.line_or_rank`
gives rank at least four. Apply the construction with arbitrarily
small cutoffs.

At seven the [certified rotation centres](../../TDCSG/CriticalRadius/RotationCentresSeven.lean)
$C^k,C^{k+1}$ approach zero. Take $\|C^k\|<\delta/4$. At radius
$1.623576155884372+\delta$ their short shifts supply a cubic line.
The space at the first centre is invariant under the nonreal rotation
$u$ by `RotationCentres.mul_mem_shifts`. A nonzero vector on the line
and its image under $u$ supply the two directions. The remaining
reserve moves the base to zero.

## Checks and limits

[Public checks](../../scripts/critical-radius/CubicTorus.lean) include a tile of diameter
below $10^{-12}$ at radius $1.623576155884373$, both outcomes at the
double seam, and a dense abstract rank-four example with a positive gap
for ordinary pairs $x,ax$ but arbitrarily small planar tiles in its
integer span. The [rank checks](../../scripts/critical-radius/CubicTorusRank.lean)
include exponentially sparse sampling and degenerate counterexamples.

The sevenfold bound remains an upper bound. The abstract example does
not establish occurrence of the no-line alternative at onset. Uniqueness
refers only to the four chosen words. An earlier return along a prefix
or another disk word remains possible. A next test is whether a positive
area lower bound along shrinking enlargements can force a limiting
certificate at the first radius.

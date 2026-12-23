# Penrose defects and a smooth disk word

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[Plate 16](../figures/walls/16-penrose-defect.svg) shows an exact comparison of
the observer-nine Penrose limits on one disk. [Plate 17](../figures/walls/17-smooth-word.svg)
shows four numerically replayed examples of the symbols in the smooth entropy theorem.
The cyclic computation below tests a different survivor defined using all integer times.

## Penrose parity at observer nine

Write $P(a)=\sum_i a_i\zeta^i$ and $P^*(a)=\sum_i a_i\zeta^{2i}$ for
$\zeta=\exp(2\pi i/5)$. The observer recovery theorem identifies late even and
odd patches, on any fixed disk, with the positive and negative real one-sided
limits of the internal window. The four weights $w=1,2,-2,-1$ have scales
$c=1,-\varphi,\varphi,-1$ in order, where $\varphi=(1+\sqrt5)/2$.
[Observer extraction](../../TDCSG/Walls/ObserverPenrose.lean) · [Defect proof](walls-penrose-defect.md)

For $s=1$ on the even side and $s=-1$ on the odd side, the exact window
test at normal $j$ has doubled margin and slope, after scaling by $|c|$,

$$
b=\varphi|c|+\operatorname{sgn}(c)\,2\Re(P^*(a)\bar\zeta^{2j}),
\qquad d=s\operatorname{sgn}(c)\,2\Re(\zeta^{2j}).
$$

Accept this test when $b>0$, or when $b=0$ and $d\ge0$. Both quantities
are represented by their two integer coefficients in $\mathbb Z[\varphi]$.
Every label selected in the closed radius-eight disk has $|P^*|\le\varphi<2$
because the one-sided limits lie in the closed pentagons. Parseval gives
$5\sum_i a_i^2=w^2+2(|P|^2+|P^*|^2)\le140$ under the enumeration bounds
$|P|\le8$, $|P^*|\le2$. Thus all relevant coordinates are integers in
$[-5,5]$. The generator enumerates four coordinates and gets the fifth from
the weight. The kernel of $P$ on integer labels consists of constant
vectors, so the given weights ensure distinct projected sites.

The closed radius-eight disk contains 200 shared vertices, 46 even-only
vertices and 46 odd-only vertices. The even patch also matches the
four-observation output at stages 12–15 in the generator. To count line
incidences, use the exact physical equality $2\Re(P(a)\bar\zeta^j)=d_0$.
The rows below are the four values of $d_0$ obtained by conjugating the
tight internal equations. The counts include every changed vertex on the
indicated line, with **E** for even only and **O** for odd only.

| Weight of the generating layer | $d_0$ | $j=0$ | $j=1$ | $j=2$ | $j=3$ | $j=4$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| $1$ | $\varphi-1$ | 4 E | 3 O | 3 E | 3 E | 3 O |
| $2$ | $2-\varphi$ | 8 O | 7 E | 7 O | 7 O | 7 E |
| $-2$ | $\varphi-2$ | 8 E | 7 O | 7 E | 7 E | 7 O |
| $-1$ | $1-\varphi$ | 4 O | 3 E | 3 O | 3 O | 3 E |

The following labels witness all the lines in the first two rows.
Their negatives witness the rows at the opposite doubled offsets and
have the opposite parity. The $j=1,4$ lines of weight one also meet at
$P(e_0)=1$, the marked odd-only vertex on the plate.

| $j$ | Weight-one witness | Weight-two witness |
| --- | --- | --- |
| 0 | $(0,-1,-1,1,2)$ | $(1,-3,-1,2,3)$ |
| 1 | $(-1,0,2,1,-1)$ | $(-3,1,3,2,-1)$ |
| 2 | $(-1,-1,0,2,1)$ | $(-1,-3,1,3,2)$ |
| 3 | $(-1,1,2,0,-1)$ | $(-1,2,2,1,-2)$ |
| 4 | $(-1,-1,1,2,0)$ | $(-3,-1,2,3,1)$ |

The counts sum to 104 incidences for 92 vertices because some vertices
lie on two supporting lines. An independent [count along the edges](referee-report-cycle-plates.md#counting-along-the-edges)
finds 80 interior ties and 12 corners. The global Lean results furnish containment
in the same twenty lines, a linear discrepancy bound and arbitrarily
large common vertex and rhomb patches away from the lines. The table
concerns the specified sample. The witness at $1$ reads parity in a patch
anchored at the observer, and a translated patch can miss every line.
[Line theorem](../../TDCSG/Walls/PenroseDefect.lean) · [Counting theorem](../../TDCSG/Walls/PenroseDefectCount.lean) · [Common patches](../../TDCSG/Walls/PenroseDefectPatches.lean)

## The four-symbol word

Use centres $0$ and $1$, common radius one and order five. For the
clockwise sign the turn fraction of a single letter at radius $r$ is
$-1/(5(1+\exp((r^2-1)/h)))$. The full word applies ten letters about
zero followed by ten about one. In the smooth case let $A$ be the first
block and use $T(z)=1-A(z)$, so the full word is $W=T^2$. The sharp word
is the identity since each closed generator has order five. The proved
smooth factor reads the two turn strips $[1/4,3/4]$ and $[5/4,7/4]$ at
successive half steps. This gives a continuous factor onto the one-sided
full four-shift on a compact forward-invariant set $K$ and entropy at
least $\log 4$ per full word. On $K$ both squared radii differ from one
by at most $h\log 7$. For each fixed seed the smoothed word converges to
the identity as $h\downarrow0$, while some varying real seeds move by
at least two. [Signed word and entropy](../../TDCSG/Smoothing/Horseshoe.lean) ·
[Localization and limit](../../TDCSG/Smoothing/HorseshoeLimit.lean) · [Proof guide](smoothing-horseshoe.md)

At $h=0.01$ the plotted examples have the following approximate readings.
The inset coordinates are $(|z|^2-1)/h$ and $(|T(z)|^2-1)/h$ so that its
rectangles show the actual two strip tests.
The generator replays the literal twenty letters from each computed seed
before rounding, with return error at most $10^{-10}$. The six decimals
shown here and in the console identify the examples. Rounding the seed
of $11$ to those digits gives a return error of about $0.099$. To replay
at full precision, run the generator below. The plate's white
panel compares the two pairs of crossing endpoints with $a^2=0.9025$ and
$b^2=1.1025$. The sample crossing fixes the second radius at one and uses
positive imaginary parts. Its first strip gives squared output radii
about $0.276$ and $3.740$. The theorem's crossing estimate applies to
every continuous crossing path in the prescribed radius interval.

| Symbol | Seed $\Re z$ | Seed $\Im z$ | First reading | Second reading |
| --- | ---: | ---: | ---: | ---: |
| $00$ | 0.500000 | 0.875238 | 0.334788 | 0.334788 |
| $01$ | 0.511604 | 0.868594 | 0.330566 | 1.336954 |
| $10$ | 0.488396 | 0.868594 | 1.336954 | 0.330566 |
| $11$ | 0.500000 | 0.862023 | 1.332694 | 1.332694 |

## Scaled rim periodic replay

Use the positive half-step sign for the recurrence. Complex conjugation
exchanges the two signs. Let $F(x)=2/(1+e^x)$, $z_j=T^jz_0$,
$x_j=(|z_j|^2-1)/h$, and $\sigma_j=\operatorname{sgn}(\Im z_j)$.
For the proposed survivor, require $|x_j|\le3$ at every integer time.
The identity $|z_j-1|=|z_{j-1}|$ gives the two squared radii needed
for reconstruction. The integer winding $m_j$ satisfies

$$
F(x_j)=m_j-
\frac{\sigma_j\theta(x_j,x_{j-1})+\sigma_{j+1}\theta(x_j,x_{j+1})}{2\pi},
\qquad
\theta(x,y)=\arccos\frac{1+h(x-y)}{2\sqrt{1+hx}}.
$$

The experiment enumerates the proposed sign and winding graph for a
closed half-step word of length $2n$. A pointed word has a distinguished
index zero. For $++$ use windings $1,2$, for $--$ use $0,1$, and for
a sign change use $1$. The program starts all $x_j$ at zero and applies
$F^{-1}(t)=\log((2-t)/t)$ simultaneously at every index until the maximum
change is at most $10^{-13}$. It reconstructs each site from

$$
\Re z_j=\frac{1+h(x_j-x_{j-1})}{2},\qquad
\Im z_j=\sigma_j\sqrt{1+hx_j-(\Re z_j)^2}.
$$

The separate forward test rotates each reconstructed site directly about
zero, using its recomputed squared radius, and applies $z\mapsto1-z$.
It compares to the next reconstructed site, also on the wrap from the
last index to zero. It checks both scaled radii, the imaginary sign,
and recovers the intended winding from the arguments of $z_j$ and
$1-z_{j+1}$. It repeats those tests with the sites conjugated and the
sign and winding reversed.

The pointed symbolic count is $\operatorname{tr}(M^{2n})=9^n+1$ for
$M=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$. Every
enumerated word passed forward replay at both widths. Each row counts
the reconstructed candidates for $W^n(z)=z$, including shorter periods
that divide $n$. Residuals are the maximum Euclidean error at one half
step across both signs, and separation is the smallest pairwise distance
between distinct reconstructed sites at the initial index within one sign.

| Width $h$ | $n$ | Replayed candidates | Maximum residual | Minimum separation |
| ---: | ---: | ---: | ---: | ---: |
| 0.010 | 1 | 10 | $3.44\cdot10^{-14}$ | $4.00\cdot10^{-3}$ |
| 0.010 | 2 | 82 | $6.52\cdot10^{-14}$ | $7.33\cdot10^{-6}$ |
| 0.010 | 3 | 730 | $1.05\cdot10^{-13}$ | $1.35\cdot10^{-8}$ |
| 0.010 | 4 | 6562 | $1.04\cdot10^{-13}$ | $2.48\cdot10^{-11}$ |
| 0.005 | 1 | 10 | $7.00\cdot10^{-14}$ | $2.00\cdot10^{-3}$ |
| 0.005 | 2 | 82 | $1.38\cdot10^{-13}$ | $1.84\cdot10^{-6}$ |
| 0.005 | 3 | 730 | $1.84\cdot10^{-13}$ | $1.69\cdot10^{-9}$ |
| 0.005 | 4 | 6562 | $2.10\cdot10^{-13}$ | $1.55\cdot10^{-12}$ |

This is a numerical replay of an enumerated symbolic family.
A separate [written contraction proof](referee-report-cycle-plates.md#finite-cycles-by-contraction-a-written-proof)
gives $9^n+1$ fixed points of $W^n$ in the scaled layer and $2\cdot4^n$
in the strip survivor. These counts have no Lean formalization here. At
$h=0.005$, $n=4$, the smallest measured separation is about seven times
the largest residual. Certifying these numerical positions would require
bounds on rounding and on the residual in the scaled recurrence.

On $[-3,3]^2$ for $0<h\le0.01$, the argument of $\arccos$ is between
$0.46$ and $0.55$. Its two partial derivatives have absolute sum below
$1.32h$, using $\sqrt{1+hx}\ge0.98$. The derivative of $\arccos$ then
gives a $4h$ Lipschitz bound in the maximum norm.
Together with the bound $32/7$ for the derivative of $F^{-1}$ on
$[1/4,7/4]$, this gives a contraction constant below $0.06$ for the
finite cyclic recurrence.
The [two-sided classification](smoothing-rim.md) identifies the
allowed windings and reconstructs both signs in the full layer.
The [exact entropy](rim-trace.md) on this layer is $\log 9$.
The one-sided factor on $K$ gives the lower bound $\log 4$ there.

As a resolution test, both constructions supply exact observables with
small distinguishing sets. Penrose parity can be read by one anchored
vertex, and translating away from the lines removes every parity
change in a fixed patch. The smooth bits are read from turn fractions
whose physical radius bands shrink with $h$. The periodic count
in the rim box leaves the spectral clock question open.
The fixed twenty-letter clock here still supplies integer multiples of
one unit for periodic word returns. [Clock obstruction](physics-spectral.md)

## Reproduce

From the repository root, run the [Lean generator](../../scripts/plates/WallPlates.lean).
It writes all seventeen SVGs and prints the exact line witnesses, the
four smooth examples, and the cyclic replay measurements.

```sh
lake env lean --run scripts/plates/WallPlates.lean
git diff --exit-code -- 'notes/figures/walls/0*.svg' 'notes/figures/walls/1[0-5]-*.svg'
```

Open the two new SVGs directly or render them with `rsvg-convert`. Their
geometry uses floating-point display coordinates, including the physical
projections of the exactly selected Penrose labels.

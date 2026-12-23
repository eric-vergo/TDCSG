# A sevenfold path that cannot be regrouped into two translations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Theorem.** In the two-disk group of [Hearn et al.](https://arxiv.org/abs/2302.12950),
take centers $-1,1$, orders $7,7$ and a common closed radius
$s>B=1.623576155884372$. From zero there is a legal path with distinct
marks in an arbitrarily short segment such that **every infinite
subsequence** has successive displacements spanning dimension three
over $\mathbb Q$. Thus no choice of two translations can reproduce
those selected displacements, even with unbounded gaps.

The path uses four fixed words. Even cuts inside the words at signed-block
boundaries cannot reduce the displacements to a rational span of two
vectors if the cuts meet infinitely many word occurrences. Yet two of
the same four words support an ordinary mechanical track at every phase.
Changing the path and regrouping this path are different questions.

[Sevenfold theorem](../../TDCSG/CriticalRadius/CubicItinerary.lean) ·
`seven_alpha` · `seven` ·
[Physical paths](../../TDCSG/CriticalRadius/CubicItineraryPlacement.lean) ·
`Placed.orbit` · `Placed.no_recut` · `Placed.single`

## The marked points

Put $u=\exp(-2\pi i/7)$ and $a=u+u^{-1}-1$. The cosine is strictly
between $1/2$ and $1$, so $0<a<1$. The trace is irrational since a
rational trace would give a quadratic equation for a primitive seventh
root. More generally let $N\ge3$, $\varphi(N)=6$, and take any irrational
$a\in(0,1)$ in the rotation field $K=\mathbb Q(\zeta_N)$. Its real
subfield $K^+$ has degree three and basis $1,a,a^2$.

Use the circle rotations by $a$ and $a^2$, choosing the second precisely
when the next positive index is a square. This is a multi-rotation in
the sense of [Yu, §1.1](https://arxiv.org/pdf/1808.09911#page=1), with
representatives in $[0,1)$. Yu studies density and dimension of orbit
closures. Here we measure rational linear span of differences, and the
proof uses no density theorem for multi-rotations.

Write $k_n=\lfloor\sqrt n\rfloor$ and take $v\ne0$. The lift, wrap
count and mark are
$$
 L_n=na+k_n(a^2-a),\qquad C_n=\lfloor L_n\rfloor,\qquad
 x_n=p+(L_n-C_n)v.
$$
The three vectors $v,av,(a^2-a)v$ form a rational basis of $K^+v$.
The coefficient of $av$ in $x_n-p$ is $n$, proving injectivity.

**Span lemma.** For every strictly increasing $f:\mathbb N\to\mathbb N$,
$$
 \operatorname{span}_{\mathbb Q}\{x_{f(i+1)}-x_{f(i)}:i\ge0\}=K^+v.
$$
[Lean](../../TDCSG/CriticalRadius/CubicItineraryRank.lean) ·
`span_jumps` · `full` · `Full.no_pair`

A rational functional vanishing on these differences has constant value
$c$ on $x_n-p$ along the subsequence. Write $A,D,E$ for its values on
$av,(a^2-a)v,v$ respectively. Then $nA+k_nD-C_nE=c$, so
$$
 |n(A-aE)+k_n(D-(a^2-a)E)|\le |c|+|E|.
$$
Since $k_n^2\le n$ and $k_n$ tends to infinity, first $A-aE=0$ and
then $D-(a^2-a)E=0$. Irrationality forces $E=A=D=0$. If any generator
were missing from the span, a functional on the quotient could take
value one on its nonzero class. This proves equality. In fact
`span_jumps` needs only irrationality for the equality with the span
of the three displayed generators.

For a fixed execution prefix $U$, its global motion is an invertible
affine map. Only finitely many $U(x_i)$ can belong to
$y+\operatorname{span}_{\mathbb Q}\{d,e\}$. Otherwise the inverse motion
would put all differences of an infinite subsequence in a space of
dimension at most two. There are only finitely many prefixes, which
are list suffixes because signed words act rightmost first. Taking
their union gives `Placed.finite_cuts`. If all successive cut displacements
lay in the span of $d,e$, telescoping from the first cut would put
every cut in one such translate.

## Which shifts suffice?

Let $S\subseteq\mathbb C$ be arbitrary. A **line** means
$K^+v\subseteq\operatorname{span}_{\mathbb Q} S$ for some $v\ne0$.
The following conditions are equivalent for the same field slope $a$.

1. At one nonzero scale the successive jumps of one infinite subsequence
   lie in $\operatorname{span}_{\mathbb Q} S$.
2. The rational span contains a line.
3. At arbitrarily small nonzero scales $v$, all three vectors
   $v,av,a^2v$ lie in $\operatorname{span}_{\mathbb Z} S$.
4. At arbitrarily small nonzero scales every difference of marks lies
   in $\operatorname{span}_{\mathbb Z} S$.

[Lean](../../TDCSG/CriticalRadius/CubicItinerarySpan.lean) ·
`line_of_jumps` · `line_inter` · `triples_iff_line` · `jumps_iff_line`

The span lemma gives the first implication. For the second, put
$M=\operatorname{span}_{\mathbb Z} S$ and
$U=\{x\in M:ax\in M\}$. Each element $x$ of the line, and also $ax$,
lies in the rational span. Clearing both denominators gives a positive
integer $j$ with $jx\in U$. Thus the rational span of $U$ contains the
same line. Apply [the small-pair lemma](critical-quartic-tracks.md)
to $U$ to obtain arbitrarily short nonzero $v$ with $v,av\in U$.
This gives all three integral memberships. The mark formula gives
the fourth condition and the final implication is immediate.

## From integral combinations to legal words

For mixed orders $m,n$ with $N=\operatorname{lcm}(m,n)$ and
$\varphi(N)=6$, take $S$ to be the shifts of length at most $\delta$
from pairs of equal-factor frames reached at $p$ at radius $r$. If the
line condition holds, select at most six shifts with the same rational
span. Apply the criterion to this finite subset to obtain $0<|v|<\delta$.
The four displacements
$$
 av,\quad (a-1)v,\quad a^2v,\quad (a^2-1)v
$$
are all integral combinations, each of length below $\delta$.
The bounded excursion theorem `QuarticTracks.translate_span` realizes
each by an active word at $p$ at radius $r+7\delta$. Moving the base
to $c$ and using the full closed segment from $c$ to $c+v$ costs at
most $|c-p|+\delta$ more. This proves `of_line`. The overhead bounds
the radius, with no uniform bound claimed on spelling length.

At seven choose $\delta=\min(\varepsilon,(s-B)/10)$ and consecutive
[rotation centers](critical-rotation-centres.md) $p=C^k,q=C^{k+1}$
at radius $B$ with $0<|q|<|p|<\delta/4$. Then
$|1-u|\,|p-q|<\delta$. The center-pair construction
`RotationCentres.line_of_pair` supplies the line at $r=B+\delta$,
using the shift between the two equal-factor frames and its rotates.
The reserve suffices with $c=0$. All four words are active on the
entire segment. The square schedule and wrap bit select which one
keeps the next mark on the segment.

## Consequence at onset

Let $F$ be the common first radius for equal orders $n$ with
$\varphi(n)=6$. For one eligible $a$, the following are equivalent.

1. At every $s>F$, ordinary all-phase two-word placements for $a$
   exist with arbitrarily small nonzero displacement scale.
2. There is one seed $p$ with infinite orbit at $F$ such that for
   **every** eligible slope, every $s>F$ and every positive scale
   cutoff there is a four-word placement at $p$ as above.

[Lean](../../TDCSG/CriticalRadius/CubicItineraryCritical.lean) ·
`lines_of_small` · `small_iff_common` · `algebraic_or_common`

Choose placements at $F+1/(k+1)$ with scales below $1/(k+1)$.
The two branch words are simultaneously active at the seam. The first
letter of a nonzero translation bounds its starting point in norm by
the radius plus one. Pass to a subsequence of seams converging to $p$.
For each $\delta>0$, sufficiently late pairs replay at $p$ at radius
$F+\delta$ with both shifts below $\delta$. Subtracting the two shifts
puts $v,av$ in the integer span for arbitrarily small nonzero $v$.
The [cubic pair criterion](critical-cubic-rank.md) now applies because
these are actual frame shifts with cyclotomic size bounds. This gives
the line at each enlarged cutoff. The radius reserve proves the desired
placements. The closed half-line of infinite radii for this seed
includes $F$. Conversely, keep just the two words for $a$.

If $F$ is the mechanical placement infimum for one eligible slope,
either attainment proves algebraicity or the
[scale theorem](critical-sturmian-scale.md) gives the first condition.
Without the infimum hypothesis, `trichotomy` leaves a third alternative
of stable rank four without a line at every infinite critical seed.

The proof does not establish any four-word placement at $B$ or at $F$,
or determine whether $F$ is algebraic at seven. The square schedule is
externally selected. The marks need not be first returns. A further
test is to force a comparable obstruction with a deterministic
first-return rule on a finite partition.

## Reproduction

The [downstream checks](../../scripts/critical-radius/CubicItinerary.lean) use
$s=1.623576155884373$ and $|v|<10^{-12}$, test the alternative path,
and exclude the empty alphabet and zero scale.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.CriticalRadius.CubicItinerary
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true scripts/critical-radius/CubicItinerary.lean
```

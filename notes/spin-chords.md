# Spin returns, reflected seeds and chords

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol

Suppose an active turn takes an infinite-orbit seed to another in
the same connected component of the set of such seeds. For every order
$n\ge 7$ except $12$, this already gives two kinds of chord at
**every larger radius**. One can also force chords using approximate
spin returns or by reaching a reflection of a seed.
The theorems below are proved in Lean. The last section explains the
remaining issue at the critical radius.

Fix a matching order $n>0$. Write $X_R$ for the seeds with infinite
orbit at radius $R$. An active word at $x$ is a sequence of turns, each
taken inside its closed disk. Its frame is the affine isometry obtained
by applying the same rotations on the whole plane. Write $E_R(x,\alpha)$
for its possible endpoints $y$ when the linear factor is $\alpha$, so
the affine map is $z\mapsto\alpha(z-x)+y$ and $\alpha^n=1$.

## Two certificates at radius $r$

1. An [algebraic chord](../TDCSG/CriticalRadius/SliceOrders.lean)
   has an algebraic seed and a nonzero algebraic direction. Starting at
   the seed, finitely many return words reach infinitely many parameters
   on this line by repeated application.
2. A [split chord](../TDCSG/Family/WordCover.lean) has two translations
   $u\ne0$ and $v=a u$, with $a>0$ irrational. For a common base point
   $p$, one word translates all of $[p,p+v]$ by $u$ and another translates
   all of $[p,p+u]$ by $v$. Here each cover uses just **one word**.
   On $[p,p+u+v]$ the first word and the inverse of the second implement
   addition of $1$ modulo $1+a$ in units of $u$.

Throughout, “both chords” means an algebraic chord and a split chord
of positive width with one word per cover. The two certificates may
use different seeds. The
[density theorem](../TDCSG/Family/FiveChordDensity.lean) for a split
chord works even with several words per cover. As soon as a frame lands
on the chord, endpoints with that same linear factor are dense on it.

The common tool is the [small shift theorem](../TDCSG/CriticalRadius/FrameChord.lean).
A frame shift $d$ at $x$ is the difference of endpoints of two frames
with the same factor, divided by that factor. Suppose at radius $t<r$
there are four shifts at one seed, each of norm less than $(r-t)/16$.
Repetitions are allowed. If their integer span contains $w\ne0$ and
$b w$ for some irrational real $b$, both chords exist at $r$.

## Approximate spin returns

An [approximate spin return](../TDCSG/Family/ApproximateSpinReturn.lean)
of phase $s$ means lifted words send $x$ arbitrarily close to itself
with phase exactly $s$ at $x$. At a seed in the disks at positive
radius $R$ this is equivalent to
$$
 x\in\overline{E_R(x,s^2)}.
$$
The square comes from the [action of the lift](spin-family.md).
The two signs of $s$ are interchangeable by prepending $n$ turns of
a disk containing $x$. At any larger radius, one can compose sufficiently
close returns to realize every natural power of the frame factor in
approximate returns.

**Theorem.** Suppose $x\in X_R$, $x\in\overline{E_R(x,\alpha)}$ and
$2\operatorname{Re}\alpha$ is irrational. Then both chords exist for
every $r>R$. For a spin phase $s$, the quantity tested is
$2\operatorname{Re}(s^2)$.

Choose $R<t<r$ and a nonzero shift $d$ at $x$ at radius $R$ with
$|d|<(r-t)/16$. Such [short shifts](../TDCSG/CriticalRadius/FrameTileConverse.lean)
exist at every infinite seed. Prepending an approximate return of factor
$\alpha$ to the two frames witnessing $d$ divides their shift by
$\alpha$. A small increase in radius covers the return error. Using
the same argument for $\alpha^2$, with an intermediate radius below
$t$ for composition, gives three shifts at $t$,
$$
 d,\qquad \alpha^{-1}d,\qquad \alpha^{-2}d.
$$
The middle vector and the sum of its neighbors work because
$$
 d+\alpha^{-2}d=(2\operatorname{Re}\alpha)\alpha^{-1}d.
$$
Repeat $d$ as the fourth shift. This is the
[irrational trace argument](../TDCSG/Family/SpinReturnChord.lean).

A sufficient test is $\alpha^{12}\ne1$. Indeed, if
$k=\alpha+\alpha^{-1}$ is rational, it is a rational algebraic integer
of absolute value at most two. The five possibilities $k=-2,-1,0,1,2$
give orders $2,3,4,6,1$ respectively by $\alpha^2-k\alpha+1=0$.
The test leaves some cases undecided. For example a primitive twelfth
root has irrational trace. In contrast, a nonreal factor alone suffices
for [independent shifts and orbit tubes](segment-chains.md#lines-and-tubes).

## Closed chains and consistent labels

A [frame chain](../TDCSG/Family/FrameChain.lean) moves in $X_R$ by
active words and jumps of length strictly below $\delta$. Its factor
is the product of the frame factors, with jumps counted as $1$.

**Theorem.** Let $0<\delta\le r-R$. If some closed chain has factor
$\alpha$ with $\alpha^{12}\ne1$, both chords exist at $r$.

If an infinite seed lacks arbitrarily short independent shifts, all
sufficiently short shifts there are collinear. Fix one such nonzero
shift $u$. All shifts are algebraic integers. A nonzero algebraic
integer sufficiently short compared with this fixed $u$ cannot be a
rational multiple of $u$, by the
[integral displacement bound](../TDCSG/Family/SegmentCover.lean).
Choosing $u$ and then the second shift below $(r-R)/16$ gives both
chords directly by [collinearity](../TDCSG/Family/FrameLineChord.lean).

Otherwise every infinite seed has independent small shifts. The chain
is finite and all jumps are strict, so choose a smaller positive jump
bound $\eta<\delta$ for this chain. At $R+\eta<r$ the
[chain approximation theorem](../TDCSG/Family/FrameChain.lean)
puts the starting point in its own endpoint closure with factor
$\alpha$. Apply the irrational trace argument.

**Coloring obstruction.** If at least one kind of chord is absent at
$r>R$, there is a function $f$ on $X_R$ with values among the $n$th
roots of unity such that
$$
 \begin{aligned}
 f(y)&=\alpha^{12}f(x) &&(y\in E_R(x,\alpha)),\\
 f(y)&=f(x) &&(x,y\in X_R,\ |x-y|<r-R).
 \end{aligned}
$$
In particular a change of color requires distance at least $r-R$.

For any natural exponent $k$, the
[label theorem](../TDCSG/Family/ChainChord.lean) says the local rules
with $k$ in place of $12$ hold exactly when every closed chain has
factor with $k$th power one. Choose one representative in each chain
class. Label a point by the $k$th power
of the factor of any chain from its representative. Following one
choice and reversing another gives a closed chain, so the label is
well defined. Conversely the local rules multiply along a chain and
a closed chain must preserve its nonzero initial label.

Labels are locally constant and thus constant on every connected subset
of $X_R$. If an active turn has both endpoints in such a set, the labels
force its factor to have twelfth power one. Its order is $n$, so $n$
must divide $12$. This proves the stated consequence for $n\ge7$ except
$12$, formalized as
`hasAlgebraicChord_and_hasSplitChord_of_isPreconnected_turn`.

## Reflections

For $\sigma=1$ or $-1$, let $z=\sigma\bar x$ be the reflection of $x$
in the real or imaginary axis. The
[reflection theorem](../TDCSG/Family/ReflectionChord.lean) gives both
chords at $r$ if $x\in X_R$ and some $y\in E_R(x,\alpha)$ satisfies
$$
 |y-z|<2(r-R).
$$
Here the factor $\alpha$ can be any $n$th root of unity. The factor of
two comes from using a midpoint. Move the seed to
$p=x+\alpha^{-1}(z-y)/2$. The same frame sends $p$ to $(y+z)/2$.
The initial and final errors are both $|y-z|/2$.

Choose $R+|y-z|/2<t<r$. Reflection preserves the two-disk system,
possibly exchanging the centers and reversing the turns. Each short
shift $d$ at $x$ gives two shifts at $p$ at radius $t$,
$$
 d,\qquad T(d)=\alpha^{-1}\sigma\bar d.
$$
The real-linear reflection $T$ fixes $d+T(d)$ and negates $d-T(d)$.
For arbitrarily short nonzero $d$, one fixed choice of sign gives
nonzero vectors on one line. These vectors are algebraic integers.
Choose two with irrational ratio by the integral displacement bound.
Their four constituent shifts give the chords.

A chain from $x$ to $z$ also suffices for $0<\delta\le r-R$, by
the same cases as for a closed chain. In particular, one infinite seed
on either coordinate axis, including the origin, gives both chords
at every larger radius by the empty word.

## What remains at the critical radius

An [algebraic chord](../TDCSG/CriticalRadius/SliceOrders.lean) gives an
[algebraic slice walk](../TDCSG/CriticalRadius/AlgebraicLines.lean).
Such a walk or a [split chord](../TDCSG/Family/SplitChord.lean)
**at** $R=r_c(n)$ forces $R$ to be algebraic. The constructions above
require a positive radius margin. Their split widths may tend to zero and the words may
vary as $r$ decreases to $R$. Under the irrational trace hypothesis at
an infinite critical seed, Lean proves that if $R$ is transcendental,
algebraic chords occur exactly for $r>R$. This conditional statement
leaves the general algebraicity question open.

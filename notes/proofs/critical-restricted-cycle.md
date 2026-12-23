# One boundary direction and seven interior directions

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take centers $-1,1$ and a common physical radius. Write $F_{m,n}$ for
the first radius with an infinite orbit and $F_7=F_{7,7}$. Then

$$
 1.621 < F_7 \le 1.6235761558844 .
$$

The [lower certificate](../../TDCSG/CriticalRadius/SevenFrontier.lean)
and the [upper proof](../../TDCSG/CriticalRadius/RestrictedCycleSeven.lean)
are in Lean. At the upper endpoint the orbit of **zero** is infinite.
The gain over the [shifted pair](physics-seven.md) is $6\cdot10^{-13}$
in the certified bound. More significantly, one can use that pair
to replace each switch by an odd palindrome. All seven replacements
begin and end in the same direction. Two rounds give a positive scalar
rule on even return blocks. This answers the existence question left by
the [boundary obstruction](critical-switch-substitution.md#which-directions-can-survive-at-block-boundaries).
The exact value and algebraicity of $F_7$ remain open.

## A palindrome from an even bridge

**Lean.** In folded coordinates the disk radius is $R=r/2$ and switch
$i$ acts by $s_i(y)=\zeta^i-y$, with $\zeta=\exp(2\pi i/n)$. Let
$q=1/2+c$. Suppose a nonempty even word $H$ takes $q$ to $\zeta^k q$
in the disk of radius $s$, including all intermediate tests. Assume
that for every $i$ there is $l_i\ge1$ with
$\zeta^{k l_i}=\overline{\zeta^i}$, and that
$$
 s+|2c|R\le R.
$$
Rotate $H$ by each of $1,\zeta^k,\ldots,\zeta^{k(l_i-1)}$ in order
and concatenate to get $J_i$. Rotation of a word adds the rotation
index to every digit. Write $j_i=k l_i$. Use
$$
 \sigma(i)=J_i\,[j_i]\,\operatorname{reverse}(J_i),\qquad
 f(y)=q-2c\bar y .
$$
The first and last digits are both the first digit of $H$.
Indices may be reduced modulo $n$ since every switch uses only
the corresponding power of $\zeta$.

For $|y|,|s_i(y)|\le R$, transport the outgoing bridge by the
offset $-2c\bar y$. Even parity keeps this offset at its end.
The middle switch takes
$\zeta^{j_i}q-2c\bar y$ to $\zeta^{j_i}q-2c\overline{s_i(y)}$.
Reverse the bridge with this new offset. Every visit stays inside
the disk by the same inequality, in both directions. Thus
$\sigma(i)$ takes $f(y)$ to $f(s_i(y))$. The map $f$ preserves the
disk since $|q|\le s$. The [word proof](../../TDCSG/CriticalRadius/RestrictedCycleWord.lean)
checks the construction for arbitrary orders and transports every
finite legal word. The zero-length word uses disk preservation too.

## The sevenfold input

**Lean.** Use the two [packed even words](../../TDCSG/CriticalRadius/SevenClosePair.lean)
$W,V$ with endpoints $P,Q$ at respective starting points
$\zeta^6/2,\zeta/2$. Set
$$
 \beta=0.000000424624793969362\,i,\quad
 c=(P-Q)/(\zeta-\zeta^6),\quad \delta=0.00000000000019 .
$$
The certified nonzero gap and residual give $c\ne0$ and
$$
 |c-\beta|\le 0.000000000000295/1.5636 \le \delta.
$$
The words already fit at radius $0.811787388531$ when started at
$\zeta^6(1/2+\beta)$ and $\zeta(1/2+\beta)$. Moving to $c$ costs
at most $\delta$ and makes the endpoints coincide exactly. Hence
$W$ followed by reversed $V$ connects $\zeta^6q$ to $\zeta q$.
Rotate this entire word by $\zeta$ to obtain $H$ with $k=2$.
Since $q\ne0$ and $\zeta^2\ne1$, the bridge is nonempty.
Choose $l_i=3i+7$ so $2l_i\equiv-i\bmod 7$.

The radius check at $r=1.6235761558844$ is the rational inequality
$$
 s+(|\beta|+\delta)r\le r/2,\qquad s=0.81178738853119.
$$
It uses the same disk at every level. Since $f(1/2)=1/2$ and
$0<|2c|<1$, the images under $f^m$ of the legal switch from
$1/2$ to $\zeta-1/2$ have a common start and strictly decreasing
nonzero lengths. The latter switch fits since
$|\zeta-1/2|^2=5/4-\cos(2\pi/7)$. Every endpoint maps by
$y\mapsto 2y-1$ into the symmetrized orbit of zero, which is just
the orbit of zero. See [folded walks](../../TDCSG/CriticalRadius/FoldedWalk.lean)
and [the infinite orbit](../../TDCSG/CriticalRadius/RestrictedCycleSeven.lean).
This argument needs neither an injective path nor a prescribed first digit.

## The actual fixed word and its cost

**Exact computation and written consequences.** The
[replay](../../scripts/critical-radius/RestrictedCycle.lean) reads the packed words
directly. The rotated bridge has 117,942 switches, begins
$1,2,3,2,1,0,6,5$ and has all seven directions strictly inside it.
For $i=0,\ldots,6$ the palindromes have respective lengths
$$
 1651189,\ 2358841,\ 3066493,\ 3774145,\ 4481797,\ 5189449,\ 5897101 .
$$
These particular digits are a calculation on the data. The Lean
existence theorem uses the abstract interface to the certificate.

Reduce digits modulo seven. The first-letter and last-letter maps
are both constant $1$. As $\sigma(1)$ starts with $1$, its iterates
grow by prefix inclusion. They form one infinite legal word and
contain the distinct endpoints above. Group adjacent switches
into pairs, starting at the beginning. Substitute each pair by
the pairs of its image under $\sigma^2$. This is well defined
because all images under $\sigma$ have odd length. Every pair
image begins with $(1,2)$ and ends with $(2,1)$. Both maps are
constant on the occurring pairs, and the incident directions on
their cycles are both $1$. The initial pair has nonzero displacement
$\zeta^2-\zeta$. Consecutive palindromes also have immediate
reversals at their joins, so this path fails injectivity. The
45-switch test for injective segments cannot be imposed globally.

The [identity](../../TDCSG/CriticalRadius/RestrictedCycleSeven.lean)
$f^2(y)=1/2+\lambda(y-1/2)$, $\lambda=|2c|^2$, proves exact
multiplication by $\lambda$ on every even displacement. An odd
switch, in contrast, has new folded reflection parameter
$1-\lambda+\lambda\zeta^i$. Omitting $1-\lambda$ fails even
arithmetically. To see this in the group ring, encode a row
$(d_j)$ by $\sum_j d_j\zeta^j$. The row for $2(P-Q)$ in the replay is
$$
 (-2194,1829,-1036,304,304,-1036,1829).
$$
It equals $(\zeta-\zeta^6)D$ with
$D=(0,1097,-1829,2133,-2133,1829,-1097)$, so $D$ represents
$2c$. Its coefficient sum is zero. Thus $\lambda=D\bar D$ also
has zero residue and cannot multiply an odd switch into another
odd block by the [prime-power criterion](critical-switch-substitution.md#displacements-and-labels).

**An unrestricted length obstruction.** For any order $n$, a required
normalized same-label displacement $z$ has minimum switch count equal
to the minimum $\ell^1$ norm of an integral row $(d_j)_{j<n}$ with
$\sum d_j=0$ and $\sum d_j\zeta^j=z$, provided a row exists.
Indeed, every switch contributes one signed unit, and conversely the
positive and negative units can be interleaved in either alternating
order. The empty word is allowed for $z=0$. At prime orders the row is
unique, since a difference polynomial of degree at most $n-1$ must
be a multiple of $1+\cdots+X^{n-1}$, and its value at one vanishes.
For $n=p^a$ the difference rows are exactly those constant on classes
modulo $p^{a-1}$ with the constants summing to zero. This follows by
multiplication by $\Phi_{p^a}=\sum_{i=0}^{p-1}X^{i p^{a-1}}$ and the
degree bound. Thus even at prime powers one only minimizes over shifts
of those classes, with one linear constraint. A bounded search follows
by discarding any candidate whose norm exceeds that of the initial row.

At seven the cyclic autocorrelation of $D$ represents $\lambda$.
Subtracting its shift by $j$ gives the unique balanced row for
$\lambda(1-\zeta^j)$. Its exact norm is

| Shorter cyclic difference | Minimum switches before any radius tests |
| --- | ---: |
| 1 | 154,993,534 |
| 2 | 69,123,414 |
| 3 | 124,411,286 |

This excludes short exact replacements at **this** scale with any
boundary cycles and any intermediates. It explains a limitation of
length-first searches. A different multiplier or a rule allowing
offsets has to be tested separately.

## Discounted sums with several successors

**Lean.** Fix an intermediate field $K$ of $\mathbb C/\mathbb Q$
closed under conjugation. For a finite family of sets $S_i$, write
$x$ exposed if it uniquely maximizes some real linear functional on
$S_i$. At every such $x$ suppose
$$
 x=a+\sum_{j=1}^d b_j y_j,\qquad
 a,b_j\in K,\quad b_j>0,\quad \sum b_j<1,\quad y_j\in S_{J_j}.
$$
For each $j$ require only that
$x+b_j(z-y_j)\in S_i$ for every $z\in S_{J_j}$.
Simultaneous variation is unnecessary. The case $d=0$ permits
a terminal point in $K$. An ordinary edge with a discounted successor
has $d=1$. Independent children of a discounted decision tree allow
larger $d$. In either case these tests are needed only at exposed points.

Every exposed point lies in $K$. Fix its exposing direction. Each
successor must be uniquely exposed by the same direction, since any
tie or improvement at the child propagates to the parent. There is
at most one such point per state. If one lies outside $K$, choose
a $K$-linear map on $\mathbb C$ vanishing on $K$ and taking value
one at that point, by linear extension. Among this finite set of
exposed points let $M>0$ be the maximum modulus of their
images. At a maximizer one gets $M\le M\sum b_j<M$, impossible.
No continuity of the linear map is used. The discount sums need
no common bound below one.

A disk contact is exposed by its radius vector. A compact state's
positive minimum enclosing disk has either antipodal contacts or
three distinct contacts. The midpoint or the circumcenter belongs
to $K$, as does the squared radius by conjugation. The
[Lean proof](../../TDCSG/CriticalRadius/RestrictedCyclePolicy.lean)
extends the [homothetic predecessor argument](../critical-radius/homothetic-walk.md)
to sums and to conditions on exposed points alone. Positivity and
strict discount matter. With coefficient one and identity transitions,
a singleton outside the field would satisfy every other condition.

**Written application to the paired word.** Put
$a_i=2(1/2-(-1)^i y_i)$ for the folded visits $y_i$ starting at
$1/2$. These are physical pulled-back centers with alternating
increments $2(-1)^i\zeta^{k_i}$. For each occurring pair type take
the closure of positions just before that type. An occurrence of
type $B$ inside the replacement of type $A$ maps the set for $A$
into that for $B$ by $x\mapsto u+\lambda x$, where $u$ is the
internal prefix displacement. All occurrences arise this way by
the fixed-word property. The decomposition survives closure
because it is finite. Add a state for all visits by including the
same pieces and those shifted by the first switch in $B$. Thus
the entire set of visits has a discounted representation over
$\mathbb Q(\zeta_7)$, and its minimum enclosing radius squared lies
in the real cubic field. Enclosing it in a disk would
replay the same infinite-range walk by the
[switch equivalence](../../TDCSG/CriticalRadius/SwitchWalk.lean).
This gives an algebraic upper bound of degree at most six. Equality
with $F_7$ would require a matching lower bound.

## Mixed orders and independent registrations

**Lean.** Take $m,n\ge3$ with $N=\operatorname{lcm}(m,n)$ equal
to five or at least seven. A finite transcript here is a finite set
$A$ of disk tests supporting $k+2$ distinct **affine frames**.
A frame $(u,b)$ represents $x\mapsto ux+b$. A forward rotation about
$d$ can be appended only when $(d-b)/u\in A$, with the prescribed
order at $d$. The corresponding [paths](../../TDCSG/CriticalRadius/ProjectionHeightPaths.lean)
start at the identity. Counting sites at an arbitrary seed could
identify different frames.

Suppose for every $k$ and every $\varepsilon>0$ some such $A$ matches
a model $B$ as follows. For each subset of at most three tests choose
a plane isometry taking those tests within $\varepsilon$ of the convex
hull of $B$. The isometry can change with every subset and every
transcript. If $B\subset\overline B(p,t)$, each triple fits in a
disk of radius $t+\varepsilon$. Pull the disk back by that triple's
isometry. Helly's theorem applied to possible disk centers gives one
disk of this radius enclosing all of $A$. Consequently
$$
 \operatorname{threshold}(m,n,k)\le t+\varepsilon,\qquad F_{m,n}\le t
$$
by taking the tolerance to zero and then the
[supremum of frame thresholds](../../TDCSG/CriticalRadius/ProjectionHeightThreshold.lean).
An exact infinite family of frames already supplies the finite
transcripts by pruning. Pairs alone fail as a geometric argument.
Every pair of vertices of an equilateral triangle of side two fits
in a diameter of a unit disk, but the triple requires $2/\sqrt3$.

Now let $B$ be a compact state of the discounted family. If $B$
fits in a disk of radius $F_{m,n}$, its minimum enclosing radius
is exactly $F_{m,n}$. Hence the center in **model coordinates**
and $F_{m,n}^2$ lie in $K$. See
[Cover.first_of_transcripts](../../TDCSG/CriticalRadius/RestrictedCycleTranscript.lean).
Taking $K=\mathbb Q(\zeta_N)$ gives algebraicity over $\mathbb Q$.
Nothing requires that the registration maps or the physical seeds
lie in this field. A fit at a larger radius gives only an upper bound.
This test is for the first radius at one common disk size. Universal
infinitude, density, and independent left and right radii require
separate arguments.

## Checks and next questions

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG.CriticalRadius.RestrictedCycleSeven \
  TDCSG.CriticalRadius.RestrictedCycleTranscript
caffeinate -i lake env lean --run scripts/critical-radius/RestrictedCycle.lean
~~~

The [script](../../scripts/critical-radius/RestrictedCycle.lean) also rejects a
corrupted first digit, checks a two-successor example and an impossible
exact singleton registration, and rules out a radius-one model at
$(5,10)$. All 22 theorem checks use only `propext`, `Classical.choice`
and `Quot.sound`. The packed digit readout and the exact row arithmetic
are separate from the proof of the radius bound.

For context see [Hearn et al. on the disk problem](https://arxiv.org/abs/2302.12950),
[Vass on hulls of iterated function systems](https://arxiv.org/abs/1502.03788)
and [Feinberg and Shwartz on weighted discounting](https://pubsonline.informs.org/doi/10.1287/moor.19.1.152).
The proofs use no external optimization or fractal theorem.

The first obstruction to test next is injectivity after erasing
the forced palindrome reversals. An even displacement survives
erasing a closed subword, but a common substitution need not.
For smaller scales, use the balanced row length to filter orders
and multipliers before checking any disk tests. For mixed pairs,
target a model fitting the limit of the registered triples and
test its exposed points directly. This avoids imposing a common
orientation across the finite transcripts.

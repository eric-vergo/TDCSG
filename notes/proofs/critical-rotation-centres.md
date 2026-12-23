# Rotation centres, spin phases and two-word prices

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Lean result at seven.** Write $R$ for the first radius with an infinite
orbit. The [lower bound](../../TDCSG/CriticalRadius/SevenFrontier.lean)
and [scaled copy](../../TDCSG/CriticalRadius/RotationCentresSeven.lean) give
$$
1.621 < R \le B,\qquad B=1.623576155884372.
$$
Here $B$ is one rational certificate. At $B$ a sequence of distinct legal
rotation centres with a common primitive factor tends to zero. Zero itself
has an infinite orbit. At every $s\ge B$ the exact spin phases at zero are
$\pm1$, while approximate returns realize all fourteen roots of $z^{14}=1$.

**Strict motion at the certificate.** At any positive order with
centers $\pm1$, a word starting at an algebraic integer has
algebraic-integer cost. Rotations preserve integrality. Each squared
distance to a center is a product with its conjugate, and taking
the nonnegative square root preserves integrality. A nonempty
word costs the maximum of finitely many such distances. Thus at a
nonnegative radius outside the algebraic integers, each reachable
closed frame from this seed admits a strict realization with the
same slope. In particular this holds at zero and the rational
$B\in(1,2)$. The strict orbit is infinite, and even slope one
occurs at nonzero endpoints arbitrarily close to zero.

For each $\varepsilon>0$ there exists $1<t<B$ such that **at every
$r\ge t$**, the phases attainable at $0<|y|<\varepsilon$ starting
from zero are exactly the fourteen roots. For a fixed tolerance,
choose one strict frame per squared phase at $B$. The maximum of
their finitely many costs leaves room below $B$. Both spin signs
over each frame are available. This gives no uniform $t<B$ over
all tolerances. [Endpoint checks](../../scripts/continuation/StrictReturnEndpoint.lean)

For every **strict** enlargement $s>B$ and every irrational $0<a<1$ in
$\mathbb Q(e^{2\pi i/7})$, the lower mechanical coding of slope $a$ works
at base zero. More precisely, for each $\varepsilon>0$ there are
$0<|d|<\varepsilon$ and two words serving **all** phases $x$. From site
$\{x+ia\}d$, the word selected by
$\lfloor x+(i+1)a\rfloor-\lfloor x+ia\rfloor$ reaches the next site.
Braces denote fractional part. Every selected letter is active and the
sites have infinite range. This includes the
[certified radius](critical-restricted-cycle.md) $1.6235761558844$.
The proof leaves attainment at $B$ and placement throughout $s>R$
undecided.

## Why the copy can be iterated

For equal orders $n>1$, write $S_r(u)$ for the
[centres](../../TDCSG/CriticalRadius/RotationCentresBasic.lean)
$p$ admitting a word active at $p$ at radius $r$ with unrestricted
formula $z\mapsto u(z-p)+p$. Conjugation along a legal path puts the
whole orbit of $p$ in $S_r(u)$. For $u\ne1$, the translation divided by
$1-u$ gives $p$ in the rotation field $K=\mathbb Q(e^{2\pi i/n})$.

Suppose $0\le r<L$, $C\ne0$, and a physical group element at $r$
implements the model right turn at $L$ under multiplication by $C$ on
the whole right disk. Symmetry supplies the left turn.
[Frame transport](../../TDCSG/CriticalRadius/RotationCentresScale.lean)
uses the slack $L-r$ to get local affine agreement around every scaled
active step at radius $r$. Among finitely many active subwords one
recurs arbitrarily close to the seed. Closed prefix tests retain that
word at the seed, and two points determine its affine formula.
Consequently a valid frame at $r$ scales to another valid frame at
$r$ with the same factor.

The [outermost point test](../../TDCSG/Supercritical/SevenOrigin.lean)
gives $|C|<1$. Scaling the right centre repeatedly puts every $C^k$
in $S_r(e^{-2\pi i/n})$. The closed disk union contains their limit,
so zero admits a right turn. For each $u^n=1$ the
[scaled endpoints](../../TDCSG/CriticalRadius/RotationCentresSpin.lean)
from zero include $C^k(1-u)$ with factor $u$. This proves infinitude
for $u\ne1$ and gives both square roots of every $u$ as approximate spin
phases. At odd orders any exact return with phase square different
from one would force $n/2$ to be an algebraic integer by the
[collision test](../../TDCSG/CriticalRadius/FrameCollision.lean).

At seven the [shifted folded words](../../TDCSG/CriticalRadius/SevenClosePair.lean)
supply an algebraic $C$ with $r=B$ and $L=1.623576156$.
The centre error used here is at most $2.95\cdot10^{-13}/1.5636
\le 1.8867\cdot10^{-13}$.

## Two finite words and the critical seed

Fix $u^{12}\ne1$. For distinct $p,q\in S_r(u)$ set $D=|p-q|$.
[Replaying the second rotation](../../TDCSG/CriticalRadius/RotationCentresPairs.lean)
at $p$ costs $D$ in radius. The resulting shift $v=(1-u)(q-p)/u$
and $u^jv$ for $j=\pm1,\pm2$ span $v,tv,t^2v$ over $\mathbb Q$,
where $t=2\operatorname{Re}u$. Their total length is at most
$5|1-u|D$. The [placement argument](critical-sturmian-scale.md)
therefore works at base $p$ for slope $\{t\}$ whenever
$s>r+(1+5|1-u|)D$, in particular at $r+11D$.
When $\varphi(n)=6$ it works for every irrational field slope in
$(0,1)$. Moving the base costs at most the distance moved.
Applying this to two late powers of $C$ gives the conclusion at zero.

Charge two rotation words $w,w'$ at distinct centres $p,q$ the
[price](../../TDCSG/CriticalRadius/RotationCentresPrices.lean)
$$
\max(\operatorname{wordCost}(w,p),\operatorname{wordCost}(w',q))
  + c|p-q|,\qquad c\ge11 .
$$
Each cost is the largest distance tested along its word. For algebraic
$c$ each price is algebraic. Every price admits a cheaper pair.
At orders with infinite orbits, let $R$ be their first radius. The following
[threshold tests](../../TDCSG/CriticalRadius/RotationCentres.lean)
are equivalent.

* The infimum of prices equals $R$.
* For every $s>R$, some $q\in S_s(u)$ has an infinite orbit at $s$.
* For every $s>R$, $S_s(u)$ is infinite, equivalently it contains
  arbitrarily close distinct pairs.
* One seed $p$ with infinite orbit at $R$ admits, for **every**
  $\varepsilon>0$, a loop of factor $u$ using active words at $R$
  and jumps shorter than $\varepsilon$ between infinite-orbit points.
  Equivalently, for a prescribed $z^2=u$, one such seed has approximate
  spin returns of phase $z$ at **every** $s>R$.

The exact centres may depend on $s$. At seven all nonidentity seventh
roots have the same centres. If the all-phase infimum fails to equal
$R$ for some admissible slope, only finitely many such centres survive
at some $s>R$.

**Checks and open test.** The [script](../../scripts/critical-radius/RotationCentres.lean)
tests the excluded order three, proves the critical price equality at
five and transports Penrose crops from centres near a critical chord
endpoint to centres near zero there. At seven it matches finite prefixes
simultaneously for finitely many phases, including the golden target
whose full all-phase coding by a common pair of words is impossible.
The certificate supplies algebraic prices below every $s>B$.
The next test is to obtain prices below every $s>R$, or to separate
the two infima. Algebraicity of the sevenfold $R$ remains open.

For background see [Hearn et al. on the disk action](https://arxiv.org/abs/2302.12950)
and [Akiyama on lower mechanical words, §1](https://arxiv.org/pdf/2103.13619).

~~~sh
lake build TDCSG
lake env lean scripts/critical-radius/RotationCentres.lean
~~~

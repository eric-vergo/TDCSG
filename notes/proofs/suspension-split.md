# Straight sections and split chords

Eric Vergo and OpenAI GPT-6.3 Astra

**Theorem.** Fix an order $n$ and a radius $r$. Let $P(x)=p+xD$ with
$D\ne0$, and let $0<\tau<1$ be irrational. Suppose that for every
$x\in[0,1)$ some word in a fixed finite set $W$ is valid at $P(x)$ and
takes it to $P(\{x+\tau\})$. Then there is a split chord of width $|D|$
with at most $|W|$ words per branch. At $r=r_n$, the critical radius,
this implies that $r_n$ is algebraic over $\mathbb Q$.

**Proof.** Put $u=\tau D$ and $v=(1-\tau)D$. On $[0,1-\tau)$ the
displacement is $u$. At input $x+1-\tau$ for $0\le x<\tau$ the output
is $P(x)$. Reversing and inverting that word therefore realizes displacement
$v$ from $P(x)$, including at $x=0$.

For either branch write $[0,b)$ for its parameter interval and $d$ for
its displacement. For each word $w$ in the corresponding library, let
$S_w$ consist of parameters where $w$ is valid and its global motion sends
$P(x)$ to $P(x)+d$. This set is closed because each prefix tests membership
in a closed disk under a continuous motion, and the final equality is closed.

Fix $t\in[0,b]$. Even after removing $t$, the interval $[0,b)$ has $t$
in its closure. Closure commutes with finite unions, so for some $w$ we have
$t\in\overline{S_w\setminus\{t\}}$. Thus $w$ works both at $t$ and at
some other parameter. A complex affine map agreeing with a translation at
two distinct points is that translation everywhere. This gives both closed
covers without prescribing a word at either missing endpoint. Their ratio
$(1-\tau)/\tau$ is positive and irrational. The algebraicity claim follows
from [the split chord theorem](../../TDCSG/Family/SplitChord.lean).

**Converse.** Given a split chord with vectors $u$ and $au$ for positive
irrational $a$, take $D=(1+a)u$ and $\tau=1/(1+a)$. Use the first cover
before the cut and the reversed second cover from the cut onward.
The union has at most $2M$ words if each cover has at most $M$.
This equivalence concerns a single affine section of a one-square return.

[Lean statements](../../TDCSG/Suspension/Split.lean) in
`TDCSG.Suspension` are `AffineReturn.hasSplitChord`,
`AffineReturn.isAlgebraic_criticalRadius` and `affineReturn_of_hasSplitChord`.

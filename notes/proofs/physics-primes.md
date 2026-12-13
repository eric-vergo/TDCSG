# What the fivefold translations see at a prime

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see LICENSE

A prime can enter the dynamics through a finite quotient, independently of any list
of zeta zeros. Ask which groups of $p$ colours allow translation to add a colour
and rotation to multiply it by a scalar. There are **four distinct kernels** when
$p\equiv1\pmod5$, **one** at $5$, and **none** otherwise. Above the critical
radius every colour occurs by a valid translation arbitrarily close to zero.

For example, modulo $11$ the four possible rotation multipliers are $3,4,5,9$.
At $2$ a scalar reading would have to use the identity rotation, which fails
the five-term relation. This difference already distinguishes the result from
a single Euler factor per rational prime.

## From words to colours

Let $\zeta=e^{2\pi i/5}$, $E=\zeta-\zeta^2$ and $O=\mathbb Z[\zeta]$.
The [global word classification](../../TDCSG/Physics/CloudGlobal.lean)
gives the affine actions
$$
z\longmapsto\zeta^k(z+1)-1+2Ex,\qquad x\in O.
$$
In particular translation coefficients add, and conjugating by the rotation
multiplies the coefficient by $\zeta$. The half-displacement $Ex$ has a unique
weight-zero integer label. Indeed each $E\zeta^i$ is the projection of
$e_{i+1}-e_{i+2}$ with indices modulo five. Extend over the integral power basis
and use [injectivity at fixed weight](../../TDCSG/Physics/Lattice.lean).

Fix a rational prime $p$. A reading is an additive map $f:O\to\mathbb F_p$
with $f(\zeta x)=a f(x)$. By induction $f(\zeta^i)=a^i f(1)$.
Thus $f(1)=0$ forces the zero map, and otherwise the power basis determines
$f$ up to a nonzero scalar. Normalize by $f(1)=1$. The five-term relation
forces $\Phi_5(a)=0$. Conversely the integral minimal polynomial of $\zeta$
is $\Phi_5$, so every such root gives a well-defined evaluation on $O$.

At $5$, $\Phi_5(X)=(X-1)^4$ in the residue field. Elsewhere its roots are
precisely the elements of order five, which exist exactly when $5\mid p-1$.
A normalized map is onto because it reads integers modulo $p$. Its kernel
determines it, since $x-n$ belongs to the kernel precisely when $f(x)=n\bmod p$.

These steps are checked in [PrimeModes.lean](../../TDCSG/Physics/PrimeModes.lean)
by `unique_label`, `classify`, `readingEquiv`, `card_reading`, `nonempty_reading`,
`ker_injective` and `quotientEquiv` in `TDCSG.Five.PrimeModes`.

## Physical representatives and entropy

Let $\tau=\varphi-1=\zeta+\zeta^4$. This is a unit of $O$ with inverse
$\varphi$, and $0<\tau<1$. For colour $b$ choose a positive integer $n$
congruent to $b$. The coefficients
$$
x_k=n\tau^{(p-1)k}
$$
all read $b$ by Fermat's theorem applied to the nonzero image of the unit.
Their physical shifts are nonzero and tend to zero. For $0<2\rho<r-R$,
where $R$ is the critical radius, `strict_words` applies
[cyclotomic_words](../../TDCSG/Physics/Cloud.lean) to `small_shift`.
One radius $s<r$ works for every colour and every reading, with each chosen
word valid at **all** inputs in the closed $\rho$-ball about $-E$.
This gives an obstruction to measuring colour continuously in the physical
plane. Even the colour $1$ occurs along shifts tending to the identity.

For a reading take two copies of $Q=O/\ker f$ and choose the Bell state
$$
p^{-1/2}\sum_{i\in Q}|i\rangle|i\rangle.
$$
Simultaneous translations preserve its amplitude. The left reduced state is
$I/p$ with trace one and purity $1/p$, so the order-two Rényi entropy is
$\log p$ in natural units. [PrimeEntropy.lean](../../TDCSG/Physics/PrimeEntropy.lean)
uses the project's trace normalization of the identity amplitude and converts
bits to natural units in `entropy_bell`. The state is an extra choice.
Simultaneous translation symmetry alone also permits a product of two uniform
superpositions, with zero entanglement.

## Which Euler factors fit?

For $p\ne5$ the Frobenius map in characteristic $p$ sends a primitive fifth
root $u$ to $u^p$. Its $m$-th iterate fixes $u$ exactly when $5\mid p^m-1$.
The Lean theorems `order_eq_period` and `frobenius_return` check the period
$d$ on each root. Thus the four roots form $4/d$ cycles, each of length $d$.

The last column below is an arithmetic comparison on paper. By the
[cyclotomic splitting theorem, Corollary 3.8.2](https://math.berkeley.edu/~apaulin/NumberTheoryNotes.pdf#page=37),
each cycle gives a prime of norm $p^d$ in $K=\mathbb Q(\zeta)$.
At the [ramified prime 5](https://www.lmfdb.org/NumberField/4.0.125.1),
the single distinct linear factor gives one prime of norm $5$.
With $T=p^{-s}$ the local factors of the Dedekind zeta function are therefore

| Prime | Normalized readings | Frobenius cycles away from 5 | Local factor for $K$ |
| --- | ---: | --- | --- |
| $p\equiv1\pmod5$ | 4 | Four of length 1 | $(1-T)^{-4}$ |
| $p\equiv4\pmod5$ | 0 | Two of length 2 | $(1-T^2)^{-2}$ |
| $p\equiv2,3\pmod5$ | 0 | One of length 4 | $(1-T^4)^{-1}$ |
| $p=5$ | 1 | Ramified | $(1-T)^{-1}$ |

For example the negative logarithmic derivative of an unramified factor is
$4\log p\sum_{j\ge1}T^{dj}$ for $|T|<1$. The rational Riemann zeta function
requires $\log p\sum_{j\ge1}T^j$ for **every** prime. Counting the scalar
readings misses whole residue classes, and even the full cycle count gives
a different weight. The arithmetic suggests a further test. The constant
line in the permutation action on the four roots contributes one factor
$(1-T)^{-1}$. Can the disk dynamics select that line intrinsically and
assemble the primes into a trace formula? The finite calculations supply
neither such a selection nor a self-adjoint operator whose spectrum recovers
the zeros. They imply no result about the Riemann hypothesis.

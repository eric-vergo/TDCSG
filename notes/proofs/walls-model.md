# Repetition in the rational switch limits

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For positive integers $p,q$, the [switch limit](walls-window.md) $S$ at scale
$p/q$ is an **aperiodic Delone and Meyer set**. It is **repetitive exactly when
$q$ does not divide $p$**. Repetition means that for every closed disk $D$
the offsets $t$ satisfying

$$
z\in S\iff z+t\in S\qquad(z\in D)
$$

have bounded gaps. This includes empty positions throughout the disk.
The [formal theorem](../../TDCSG/Walls/ModelSet.lean) is
`TDCSG.Five.Label.rationalSwitchLimit_modelSet`.

## Finding frequent small internal shifts

Write $P,P^*$ for the physical and internal projections on weight-zero labels.
The [golden step](walls-golden.md) $T$ multiplies these projections by
$\tau=\varphi-1$ and $-\varphi$ respectively. For each $\varepsilon>0$,
the points $P(b)$ with $|P^*(b)|<\varepsilon$ have bounded gaps.

Here is the [rounding argument](../../TDCSG/Walls/ModelDensity.lean).
For a fixed root $a$ and any real $t$, take

$$
n=\lfloor t/(2\varphi-1)\rfloor,\quad m=\lfloor n\varphi\rfloor,
\quad b=ma+nTa.
$$

Then $|P^*(b)|=|m-n\varphi|\,|P^*(a)|\le |P^*(a)|$.
The physical error is at most $5|P(a)|$, since
$t-m-n\tau=t-n(2\varphi-1)+(n\varphi-m)$ lies between zero and $2\varphi$.
The projections of $e_0-e_1$ and $e_1-e_2$ span the plane, as their ratio
is a nonreal fifth root of unity. Rounding both coefficients gives uniform
bounds $R,B$ on physical and internal errors for any target.
Choose $k$ with $B<\varepsilon\varphi^k$. Round the target $\tau^k z$
and take a weight-zero preimage under $T^k$. Its physical error from $z$
is at most $R/\tau^k$, and its internal norm is below $\varepsilon$.

## Separation and periods

The [decagonal window](walls-decagon.md) contains a neighborhood of zero,
so $S$ has bounded gaps. Its labels have internal norm at most
$B=2p\varphi$. Thus $S-S$ and $(S-S)-(S-S)$ have internal bounds $2B$
and $4B$. By the golden minimum bound, a nonzero weight-zero label with
physical norm below $|1-\zeta|\tau^k$ has internal norm at least
$|1-\zeta^2|\varphi^{k+1}$. Choose $k$ making this larger than $4B$.
This separates distinct points of $S$ and also distinct points of $S-S$,
giving the Delone and Meyer properties.

Since $0\in S$, a period has the form $P(a)$ with all its natural multiples
in $S$. Physical projection is injective on weight-zero labels, so
$n|P^*(a)|\le B$ for every $n$. Hence $P^*(a)=0$. The residual formula
then gives $\tau a_j=(Ta)_j$ for each $j$. Irrationality forces $a=0$.

## Exact returns

At nonintegral scale no internal projection meets the boundary. For a disk
inside $|z|\le R$, only finitely many weight-zero labels satisfy both
$|P(a)|\le R$ and $|P^*(a)|\le B+1$, by
[finite window counting](../../TDCSG/Physics/Lattice.lean).
Continuity of the gauge preserves all these decisions simultaneously under
sufficiently small internal shifts. Take shifts of norm below one as well,
so no omitted label can enter. For a translated point with label $d$,
subtract the shift label $b$ to test $d-b$ in the original disk.
This proves both implications, and the rounding argument gives bounded gaps.

At integral scale $n$, choose the disk about zero of radius $n|1-\zeta|$.
It contains all five $nP(e_i-e_{i+1})$. Their
[unique occurrence](../../TDCSG/Walls/DecagonRegular.lean) forces every
return offset to equal zero, which rules out bounded gaps.

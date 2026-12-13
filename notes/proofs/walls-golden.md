# Sharp projection bounds for fivefold labels

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For $a\in\mathbb Z^5$ with $\sum a_j=0$, write
$P(a)=\sum a_j\zeta^j$ and $P^*(a)=\sum a_j\zeta^{2j}$, with $\zeta=e^{2\pi i/5}$.
Set $d=|1-\zeta|$, $D=|1-\zeta^2|$, $\varphi=(1+\sqrt5)/2$ and $\tau=\varphi-1$.
For $k\ge0$ the [simultaneous minimum theorem](../../TDCSG/Walls/Golden.lean)
classifies all nonzero labels satisfying

$$
|P(a)|\le d\tau^k,\qquad |P^*(a)|<D\varphi^{k+1}.
$$

They are exactly $\pm T^k(e_i-e_{i+1})$, where $(Ta)_j=a_{j+1}+a_{j-1}$ with cyclic indices.
Their two lengths are $d\tau^k$ and $D\varphi^k$. Their physical projections are
$\pm\tau^k\zeta^i(1-\zeta)$, the ten vertices of a regular decagon.
A strict improvement in the physical length forces the internal length to be at least
$D\varphi^{k+1}$. The next ten labels attain this bound.

## Reduction to a root

The [scaling identities](../../TDCSG/Walls/GoldenStep.lean) follow from the sums
$\zeta+\zeta^{-1}=\tau$ and $\zeta^2+\zeta^{-2}=-\varphi$.
Thus $P(Ta)=\tau P(a)$ and $P^*(Ta)=-\varphi P^*(a)$.
The inverse of $T$ on this layer is $I+T$. The physical multipliers cancel,
and $P$ is injective on the layer. The same sums give
$d^2=3-\varphi$ and $D^2=2+\varphi$, so $D=\varphi d$.

Allow the wider internal bound $|P^*(a)|\le(5/2)\varphi^{k+1}$.
Then $b=(I+T)^{k+1}a$ satisfies $|P(b)|\le D$ and $|P^*(b)|\le5/2$.
[Parseval's identity](../../TDCSG/Physics/Lattice.lean) gives

$$
5\sum b_j^2=2(|P(b)|^2+|P^*(b)|^2)\le 2(2+\varphi+25/4)<20.
$$

Since $b_j^2\equiv b_j\pmod2$, the positive squared length is even.
It must be two, and zero weight forces $b=e_i-e_j$ for distinct indices.

Up to sign, an adjacent pair gives $a=T^{k+1}(e_i-e_{i+1})$.
A diagonal pair gives the previous scale because
$T(e_i-e_{i+2})=-(e_{i+3}-e_{i+4})$.
This proves the two-scale bound in `golden_two_minima`.
The strict internal cutoff excludes the adjacent case for $b$, leaving precisely the
claimed labels. Their exact lengths give the converse in `golden_minimum_iff`.

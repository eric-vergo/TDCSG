# Five waves rule out a spectral gap

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $A,B$ turn the closed disks of radius $r>0$ about $-1,1$ through
$-2\pi/5$, fixing their exteriors. Write $D$ for the union of the disks
and $\|\cdot\|_2$ for the norm with respect to area on $D$. For **every**
real $C$, [the Poincaré counterexample](../../TDCSG/Walls/GoldenModesGap.lean)
gives a continuous $f:\mathbb C\to\mathbb C$ with $\int_D f=0$ and
$$
 C\bigl(\|f\circ A-f\|_2^2+\|f\circ B-f\|_2^2\bigr)<\|f\|_2^2.
$$
Thus there is no spectral gap on the space of mean-zero functions.
This holds even at and above the necklace radius, where
[normalized area is the unique invariant probability](walls-local-haar.md).
Multiplying area by a positive constant scales both sides equally.

## The near periods

Put $\zeta=e^{2\pi i/5}$, $\varphi=(1+\sqrt5)/2$ and
$\psi=1-\varphi$. Let $b_n$ be the Fibonacci numbers starting at $0,1$.
The [five-wave sum](../../TDCSG/Walls/GoldenModes.lean) is
$$
 F_n(z)=\sum_{j=0}^4
  \exp\bigl(2\pi i\, k_n\operatorname{Re}(\zeta^j z)\bigr),
 \qquad k_n=2b_n .
$$
A turn about zero simply permutes the five terms. Translation by one
multiplies term $j$ by a phase whose number of full turns is
$k_n\operatorname{Re}(\zeta^j)$. The identity
$b_{n+1}-\varphi b_n=\psi^n$ gives the exact errors.

| $j$ | Full turns | Integer approximation | Error |
| --- | --- | --- | --- |
| $0$ | $2b_n$ | $2b_n$ | $0$ |
| $1,4$ | $(\varphi-1)b_n$ | $b_{n+1}-b_n$ | $-\psi^n$ |
| $2,3$ | $-\varphi b_n$ | $-b_{n+1}$ | $\psi^n$ |

Since $|e^{iu}-1|\le |u|$, shifting by $1$ changes $F_n$ by at most
$10\pi|\psi|^n$. The same bound holds for $-1$ by reversing the comparison.
Each active turn is a translation to the origin, a rotation, and the
opposite translation. An inactive turn changes nothing. Hence
$$
 |F_n(gz)-F_n(z)|\le 20\pi|\psi|^n
 \qquad (g=A,B)
$$
uniformly in $z$ and $r$. This tends to zero since $|\psi|<1$.

## Why the functions stay far from constants

Write $V$ for the area of $D$. The [wave integral limits](../../TDCSG/Walls/WaveIntegrals.lean)
give
$$
 \int_D F_n\longrightarrow 0,\qquad
 \int_D|F_n|^2\longrightarrow 5V.
$$
Each nonzero frequency goes to infinity, so its integral against the
indicator of $D$ goes to zero by the Riemann–Lebesgue lemma. Expanding
the square gives five constant terms and twenty waves whose frequencies
are $k_n(\zeta^j-\zeta^\ell)$ with $j\ne\ell$. Only the constants survive.

Set $f_n=F_n-V^{-1}\int_D F_n$. Subtracting a constant leaves both
generator differences unchanged. Their squared integrals are at most
$V(20\pi|\psi|^n)^2$ apiece. The [integrability proof](../../TDCSG/Walls/GoldenModesEnergy.lean)
checks measurability across each disk boundary. By expanding the centred
square, $\|f_n\|_2^2$ tends to $5V>0$. For any proposed $C$, all
sufficiently large $n$ therefore give the strict inequality above.

## The cost of approaching a quarter

For odd $b_n$, the real-axis term equals $-1$ at $1/4$. The other
four terms each have real part at most one, whereas $F_n(0)=5$.
Choosing $n=3k+1$ at the appropriate scale and summing defects over
signed words gives a lower bound of order $1/\varepsilon$.

The [word-length theorem](walls-golden-cost.md) also gives an independent
lower bound from an odd algebraic norm and a matching upper bound from
four exact translations. For $0<\varepsilon\le1/4$ and
$r\ge\sqrt{24-11\varphi}$, the shortest length $m$ taking zero to
distance strictly less than $\varepsilon$ from $1/4$ satisfies
$1/36\le\varepsilon m\le44\sqrt5$. This includes the necklace radius.

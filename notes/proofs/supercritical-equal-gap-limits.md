# Limiting constants at equal orders

Eric Vergo and OpenAI GPT-6.3 Astra

For equal orders $n$ write $F_n$ for the first infinite-orbit radius,
$U_n$ for the overlap infimum and $N_n$ for the polygon contact radius.
The [finite-order comparison](supercritical-equal-gap.md) leads to

$$
n^2(F_n-1)\longrightarrow 4\pi^2,
\qquad
n^2(N_n-1)\longrightarrow \frac{17\pi^2}{2},
\qquad
\liminf_{n\to\infty}\frac{U_n-1}{F_n-1}\ge\frac{17}{8}.
$$

The lower limit means that for each constant $c<17/8$, all sufficiently large
equal orders satisfy $U_n-1>c(F_n-1)$. The
[exact overlap threshold](supercritical-sharp-overlap.md) gives
$U_n=N_n$ for $n\ge629$ and upgrades the lower limit to convergence to $17/8$.

## The two limits

Put $x=\pi/n$ and $t=\sin^2 x$. Then $n^2t\to\pi^2$ by the limit of
$\sin x/x$ at zero. Rationalizing the square root gives

$$
n^2(\sqrt{1+8t}-1)=\frac{8n^2t}{\sqrt{1+8t}+1}\longrightarrow 4\pi^2.
$$

The difference between the upper and lower bounds for $F_n$ is
$4352t^2$. Multiplying it by $n^2$ gives a term tending to zero.
This proves the [first limit](../../TDCSG/Supercritical/EqualGapLimits.lean#L68).

For the [polygon limit](../../TDCSG/Supercritical/EqualGapLimits.lean#L88)
use $N_n^2-1=t(\sec^2 x+16)$. Its product with $n^2$ tends to $17\pi^2$,
and division by $N_n+1\to2$ gives the stated result.

## Passing to the overlap infimum

The denominator $F_n-1$ is positive for $n\ge7$, and $U_n\ge N_n$.
The ratio with $N_n$ in the numerator converges to $17/8$ by the two limits.
To use a real-valued lower limit in Lean, one also needs an eventual upper
bound on the ratio with $U_n$. The bounds
$F_n>1+2/n^2$ and $U_n\le1+20000/n^2$ give $10000$ for $n\ge110$.
See the [lower-limit proof](../../TDCSG/Supercritical/EqualGapLimits.lean#L117).

## The route to equality

The lower bound gives the exact ratio limit once $U_n=N_n$ for all
sufficiently large orders. The [geometric descent](supercritical-sharp-overlap-geometry.md)
examines a hypothetical finite orbit meeting the overlap at $N_n$. Choose a point of
least norm in its intersection with the overlap and use the symmetries to put
it in the first quadrant. Write $b=2\sin(\pi/n)$, $s=b^2$, and
$u=e^{-2\pi i/n}$. The two pairs of turns
$Q(z)=u^2 z-su$ and $P(z)=\overline{Q(\bar z)}$ give, in opposite orders,
translations by $-2s\bar u$ and $-2su$. The difference is exactly vertical.
The closed-disk path checks make the step legal and minimality bounds the imaginary part.
The crucial disk test has equality at the upper corner
$i\tan(\pi/n)$, so the closed-disk convention matters.

The minimum has norm at most $3s/4$. The [exact threshold proof](supercritical-sharp-overlap.md#excluding-finite-orbits-at-contact)
uses the infinite orbit of zero from the four-block construction and the
extra radius available at $N_n$ to transfer infinitude to this minimum.

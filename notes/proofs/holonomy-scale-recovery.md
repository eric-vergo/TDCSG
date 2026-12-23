# Recovering an unknown width from raw exit readings

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For a probability law $\mu$ on $[0,1]$ and width $L>0$, put
$$
 R_{\mu,L}(u)=\int_{[0,1]}\frac{\cosh((1-2t)Lu)}{\cosh(Lu)}\,d\mu(t),
 \qquad F(t)=|1-2t|.
$$
If the readings at $p,2p,3p$, with $p>0$, agree with those
of an interior single cut $s$ at width $W>0$, then $L=W$ and
$F_*\mu=\delta_{F(s)}$. At $s=1/2$ the first two readings
give $L=W$ and $\mu=\delta_{1/2}$.
Both are Lean theorems for arbitrary probability laws on the closed
interval, including atoms at the endpoints. [ScaleRecovery](../../TDCSG/Continuation/ScaleRecovery.lean).

## Three raw readings

Write $C=\cosh(Wp)$ and $x=\cosh((1-2s)Wp)$. The target readings are
$$
 a=x/C,\qquad b=(2x^2-1)/(2C^2-1),\qquad
 e=(4x^3-3x)/(4C^3-3C).
$$
For the competing width, write $c=\cosh(Lp)$ and let
$X=\cosh((1-2t)Lp)$ for $t$ sampled from $\mu$.
The first three raw readings give the first three ordinary power
moments of $X$ by the double- and triple-angle identities. [ScaleRecoveryBasic](../../TDCSG/Continuation/ScaleRecoveryBasic.lean).

If the first two readings agree, then
$$
 k=\frac{1-a^2}{2C^2-1}=a^2-b>0,\qquad
 \mathbb EX=ac,\qquad \mathbb E(X-ac)^2=V=k(C^2-c^2).
$$
Thus $c\le C$. At the midpoint $aC=1$ and $X\ge1$, so
$c=C$ already. The third matching reading gives
$$
 \mathbb E[X(X-ac)^2]=qV,\qquad
 q=\frac{ac(3-2C^2)}{4C^2-3}.
$$
The left hand side is at least $V$. If $3-2C^2\le0$, then $q\le0$.
Otherwise $ac\le C$ and
$$
 4C^2-3-C(3-2C^2)=(C-1)(2C^2+6C+3)>0.
$$
In either case $q<1$, so $V=0$, $L=W$, and $t=s$ or $t=1-s$
almost surely. Arbitrary redistribution of mass within the pair
preserves all readings.

The certificate uses the third reading. The first two then determine
the recovered parameters through these formulas.
$$
 \widehat C=\sqrt{\frac{1-b}{2(a^2-b)}},\qquad
 \widehat W=\frac{\operatorname{arcosh}\widehat C}{p},\qquad
 \widehat F=\frac{\operatorname{arcosh}(a\widehat C)}
                    {\operatorname{arcosh}\widehat C}.
$$
`inverse_three` returns the pushforward measure $\delta_{\widehat F}$.
`inverse_midpoint` returns the original Dirac law. The formulas reuse
the double-angle inverse in [FiniteClockProfile](../../TDCSG/Continuation/FiniteClockProfile.lean).

## Arbitrary triples and sharp lower bounds

Every triple $0<u<v<w$ identifies the width and one folded cut.
The following is a written proof. Put $B=WF(s)$ and $Y=LF(t)$.
Jensen's inequality for the second reading uses the strictly convex
function $f(z)=\cosh((v/u)\operatorname{arcosh}z)$ on $z\ge1$.
Its derivative is $(v/u)\sinh((v/u)y)/\sinh y$ at $y=\operatorname{arcosh}z$,
which increases by strict increase of $r\coth r$.
With the first raw reading $a$ fixed, for $L\ge W$ set
$B_L=u^{-1}\operatorname{arcosh}(a\cosh(Lu))$.
Then $0\le B_L<L$ and $B_W=B$. The derivative of
$\log(\cosh(vB_L)/\cosh(vL))$ on $L>W$ is
$$
 v\left[
   \frac{\tanh(vB_L)}{\tanh(uB_L)}\tanh(uL)-\tanh(vL)
 \right]>0.
$$
Indeed $\tanh(vz)/\tanh(uz)$ decreases on $z>0$, since its
logarithmic derivative $2v/\sinh(2vz)-2u/\sinh(2uz)$ is negative.
Thus Jensen excludes $L>W$, and equality at $L=W$ identifies the
folded law. Continuity handles $B=0$. In that case the first
cleared moment is at least one and also excludes $L<W$.

If $0<B<W$ and $L<W$, clearing denominators and multiplying
coshes shows equal integrals at $u,v,w$ against the two measures
$$
 \operatorname{law}(W+Y)+\operatorname{law}(W-Y),\qquad
 \delta_{r}+\delta_z,\qquad r=|L-B|,\quad z=L+B.
$$
Both have mass two. If $r>0$, interpolate a function
$$
 P(x)=x-c_0-c_1\cosh(ux)-c_2\cosh(vx)-c_3\cosh(wx)
$$
with double zeros at $r,z$. A nonzero sum of $n$ coshes at
distinct nonnegative frequencies has at most $n-1$ positive
zeros with multiplicity. For the induction divide by
$g(x)=\cosh(\lambda_1x)$ and use
$(g^2(f/g)')'=g(f''-\lambda_1^2f)$. The even quotient gives
$(f/g)'(0)=0$, so the two Rolle steps cost at most one positive
zero in total. If $f(0)=0$ the first step also uses the interval
from zero to the first positive zero, and the bound improves to
$n-2$. Independence follows from the distinct growth rates.
The bound with $n=4$ proves invertibility of the homogeneous
interpolation system. The second derivative of $P$ has at most
two positive zeros, so $P$ has at most four. Both prescribed
zeros are exactly double. The derivative has zeros at $r,z$
and between them, exhausting its budget. Since $P'(0)=1$,
$P(x)<0$ for $0\le x<r$ and its double roots preserve the sign.
Integration forces $2W\le r+z=2\max(L,B)<2W$. If $r=0$, choose a
nonzero combination of $1$ and the three coshes vanishing at zero
and doubly at $z$. The strengthened zero bound gives constant
strict sign off those roots. Its integral forces both measures to
live on $\{0,z\}$. The mass and the first cosh integral force
one unit at zero, whereas $W-Y\ge W-L>0$.

With one chosen positive frequency, the width derivative of the
log-reading at fixed $B$ is $-u\tanh(uW)$. The implicit function
theorem keeps that reading exact while adding a small positive
admixture of any fixed different starting law and varying the width.
This works at the midpoint. For two frequencies at $0<B<W$,
the rows of the Jacobian in $(W,B)$ are
$$
 (-u\tanh(uW),u\tanh(uB)),\qquad
 (-v\tanh(vW),v\tanh(vB)).
$$
The strict ratio inequality gives independence, so the implicit
function theorem keeps both readings exact against the admixture.
The added law's readings are differentiable in the width by
compactness of $[0,1]$ and of a neighborhood of the target width.
A continuous law or the dyadic natural-boundary law from §10 can be
used for the admixture. For an adaptive exact rule, fix the target's
transcript before constructing the alternative. The two endpoint
cuts give the constant reading one for every width.

For an exact two-reading collision take $p=1,C=2,x=3/2$. The
readings are $3/4,1/2$. At $c=7/4$ the law $X=1$ with probability
$3/8$ and $X=3/2$ with probability $5/8$ gives the same pair.
The folded coordinates of this law are
$\operatorname{arcosh}(X)/\operatorname{arcosh}(7/4)$.
For the one-reading midpoint obstruction, $C=2,x=1$ and
$c=3,X=3/2$ both read $1/2$.

The [general finite-support test](holonomy-width-design.md) uses one
extra sample above the known-width certificate for every distinct
positive design. It gives the sharp lower bound at each finite
interior law, including with deterministic adaptive choices.
The general proof uses a strict interpolation determinant.

## Stability in the width and folded law

Let the three raw errors be $\delta_i$, with $|\delta_i|\le\epsilon$,
and put $A=ac$. The Lean identity `discrepancies` gives
$$
 \begin{aligned}
 R_2&=\mathbb E(X-A)^2=V+E_2,\\
 R_3&=\mathbb E[X(X-A)^2]=qV+E_3,\\
 E_2&=(c^2-\tfrac12)\delta_2-2ac^2\delta_1,\\
 E_3&=(c^3-\tfrac34c)\delta_3-2ac(c^2-\tfrac12)\delta_2
        +((ac)^2+\tfrac34)c\delta_1.
 \end{aligned}
$$
Since $c\ge1$ and $0<a<1$, $|E_2|\le3c^2\epsilon$ and
$|E_3|\le5c^3\epsilon$. The inequality $R_2\ge0$ gives
$(k-3\epsilon)c^2\le kC^2$. If $\epsilon\le k/6$, then
$c\le D=\sqrt2 C$ and $(c-C)_+\le6C\epsilon/k$.

Set $j=a(3-2C^2)/(4C^2-3)$,
$\gamma=(1-\max(0,Cj))/2>0$ and $Q=D|j|$.
If also $6C|j|\epsilon/k\le\gamma$, then $q=cj\le1-\gamma$
and $|q|\le Q$. Using $R_3\ge R_2$, the written bounds are
$$
 R_2\le M\epsilon,\qquad |c-C|\le N\epsilon,\qquad
 M=\frac{5D^3+3QD^2}{\gamma},\qquad N=\frac{M+3D^2}{2k}.
$$
Indeed $(1-q)R_2\le E_3-qE_2$ and
$k|C^2-c^2|\le R_2+|E_2|$. The bounds apply without a prior
upper or lower compact bound on the competing width.

For $x,y\ge0$, subtraction and $\sinh z\ge z$ for $z\ge0$
give $|\cosh x-\cosh y|\ge \sinh(y/2)|x-y|$. Consequently
$$
 |L-W|\le \frac{N\epsilon}{p\sinh(Wp/2)}.
$$
For $F=F(s)>0$, let $d=Wp\sinh(FWp/2)$.
The same secant bound, $F(t)\le1$, and
$\mathbb E(X-x)^2\le2(R_2+a^2|c-C|^2)$ give
$$
 \mathbb E(F(t)-F)^2
 \le \frac{4}{d^2}(M\epsilon+a^2N^2\epsilon^2)
        +\frac{2N^2\epsilon^2}{W^2p^2\sinh^2(Wp/2)} .
$$
This is a bound in squared Wasserstein distance of order two to
the Dirac law. Dividing by $r^2$ bounds the mass at distance at
least $r>0$. The transfers from the moment coordinate to the
width and folded displacement have Lean proofs. [ScaleRecoveryStability](../../TDCSG/Continuation/ScaleRecoveryStability.lean).

At the midpoint $a=1/C$. From $1\le c(a+\delta_1)$ it follows
that $C-c\le CD\epsilon$. The same second-moment estimate gives
$c-C\le6C\epsilon/k$ if $\epsilon\le k/6$.
Use $N_0=\max(CD,6C/k)$ in the width bound. If
$N_0\epsilon/(p\sinh(Wp/2))\le W/2$, then $L\ge W/2$. Since
$\mathbb E(X-1)\le (aN_0+D)\epsilon$ and
$\cosh z-1=2\sinh^2(z/2)\ge z^2/2$, this gives
$$
 \mathbb E F(t)^2 \le \frac{8(aN_0+D)}{W^2p^2}\epsilon .
$$
Only the two midpoint readings enter these estimates.

The exponents are sharp at each fixed interior target. A width
change $h$ with fixed folded coordinate gives raw errors $O(|h|)$.
Off the midpoint split equally between folds $F-h,F+h$ at the
same width. Taylor expansion gives raw errors $O(h^2)$, with
Wasserstein distance $|h|$. At the midpoint use just the fold
$|h|$ and evenness of cosh. These examples can have total variation
distance one from the target.

## Four-bin marked return checks

The same Cayley base $1/2$, raised to exponents $1,2,3$, gives
$W=4\log 2$ in the four-bin normalized coordinate. Each reading
evaluates the centered marked inverse. The actual geometric records
supply its finite matrix, and its first-exit representation gives the
positive kernel. See the [marked records](physics-marked-returns.md)
and [first-exit transform](holonomy-exit-walk.md).

| Cut | First reading | Second reading | Third reading | Recovered fold |
| --- | ---: | ---: | ---: | ---: |
| $1/4$ | $68/257$ | $4112/65537$ | $262208/16777217$ | $1/2$ |
| $1/2$ | $32/257$ | $512/65537$ | | $0$ |

The [downstream checks](../../scripts/continuation/ScaleRecovery.lean) calculate the
transcripts from the finite marked inverse and apply the new inverse
to any supported probability law, including laws without grid support.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Continuation.ScaleRecoveryStability
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/ScaleRecovery.lean
```

[Independent review](referee-report-natural-scale.md)

# A smooth natural boundary for a law on interior cuts

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For any real $a$ let $y_n=2^{n+1}$, starting at $n=0$, and set
$$
 S_a(s)=\sum_{n\ge0}\exp((s-a)y_n-\sqrt{y_n}).
$$
All complex derivatives extend continuously from $\Re s<a$ to the
closed half-plane. **No meromorphic germ agrees with $S_a$ from the
left at any point of the line.** A path from an interior point
admits continuation exactly when it stays strictly on the left,
including at intermediate times.

For $a\ge0$ this example divided by a positive constant is the
endpoint moment $\mathbb E d^{-s}$ of an explicit probability law on
$0<d<1/2$. The passage to the completed first-exit transform requires
the endpoint integral decomposition. The last Lean theorem states
its analytic hypotheses explicitly. The written proofs below derive
them and give finite positive replacements preserving prescribed data.

## Lean results

Import [NaturalBoundary](../../TDCSG/Continuation/NaturalBoundary.lean)
and open the namespace `TDCSG.Continuation.NaturalBoundary`.
The [downstream checks](../../scripts/continuation/NaturalBoundary.lean) exercise
the public import, including a path from $-1$ back to $-1$ that touches
the line $\Re s=0$ exactly once.

### The series and its boundary derivatives

[Series](../../TDCSG/Continuation/NaturalBoundarySeries.lean) defines
`jet a k j` by inserting $y_n^j$ in the series and dropping
the first $k$ terms. On the closed half-plane each term has norm
at most
$$
 y_n^j e^{-\sqrt{y_n}}\le\frac{(2j+2)!}{y_n}.
$$
Use the $(2j+2)$nd term of the exponential of $\sqrt{y_n}$.
Thus the tail bound in `norm_jet_le` is $(2j+2)!/2^k$.
`uniform_jet` proves uniform convergence, and `hasDerivAt_jet`
differentiates on the open half-plane. Together `analyticOnNhd_series`
and `continuous_extension` give the claimed regularity. The boundary
data are limits of the interior derivatives. No value of a complex
derivative across the boundary is assumed.

### Why the sheet stops

At $s_0=a+2\pi i m/2^k$ with $m$ integral, subtract the first $k$
terms from any proposed analytic representative. The remaining
phases are all one at $s_0$. Hence the derivatives of this difference
$f$ there, determined by continuity from the left, dominate
$y^j e^{-\sqrt y}$ for each individual $y=y_n$ with $n\ge k$.
At a fixed sufficiently small $h>0$ the absolute Taylor sum would
satisfy
$$
 \infty>B=\sum_{j\ge0}\frac{h^j}{j!}|f^{(j)}(s_0)|
 \ge \sum_{j\ge0}\frac{(hy)^j}{j!}e^{-\sqrt y}
 =e^{hy-\sqrt y}.
$$
These lower bounds grow without bound. The proof in
[Taylor](../../TDCSG/Continuation/NaturalBoundaryTaylor.lean)
uses one frequency at a time and needs no interchange of infinite sums.

[Line](../../TDCSG/Continuation/NaturalBoundaryLine.lean)
selects the next higher dyadic grid point in every punctured
neighbourhood on the vertical line. A meromorphic germ is analytic
throughout a small punctured neighbourhood, contradicting the
preceding calculation. This proves `no_meromorphic`.
Subtracting a meromorphic correction and dividing by any meromorphic
multiplier nonzero as a punctured germ proves `no_meromorphic_mul_add`.
Even an isolated zero of the multiplier is allowed.

[Path](../../TDCSG/Continuation/NaturalBoundaryPath.lean)
uses this obstruction to prove `NaturalLine.isClopen_sheet`.
The sheet of the initial function in the space of holomorphic
germs is open by construction. If a local representative touches
that sheet inside a disk of analyticity, the identity theorem gives
agreement on the entire intersection of that disk with the left
half-plane, which is convex. A limit point over the boundary
would therefore supply a forbidden extension. This proves closedness.
A lifted path stays on the sheet by connectedness. Conversely the
initial function itself supplies the lift of every path lying in
the half-plane. The results `NaturalLine.mem_domain_iff`,
`NaturalLine.lift_iff` and `NaturalLine.wordTransport_iff` apply to the
series, the endpoint moment and any function satisfying the same
analytic criterion. The last test uses each
[universal disk-word chart](holonomy-word-atlas.md).

### Matching finite data

For any entire $R$, finite set $A$ of interior points and finite
orders $m_z$, the function
$$
 G(s)=R(s)+S_a(s)\prod_{z\in A}(s-z)^{m_z+1}
$$
has the natural line while agreeing with $R$ through order $m_z$
at every $z\in A$. This is `exists_matching`. It is a statement about
analytic functions. For probability laws, the positive replacement
argument below uses linearity in the masses instead.

### The endpoint moment and completed exit transform

For $a\ge0$ use $d_n=e^{-y_n}$, $b_n=e^{-a y_n-\sqrt{y_n}}$ and
$p_n=b_n/Z$, where $Z=\sum b_n$. In
[NaturalBoundary](../../TDCSG/Continuation/NaturalBoundary.lean),
`cut_mem`, `mass_pos` and `hasSum_mass` prove that these are interior
cuts with positive masses summing to one. The theorem `hasSum_moment`
gives the convergent sum
$$
 M_a(s)=\sum_n p_n d_n^{-s}=S_a(s)/Z,\qquad \Re s\le a.
$$
`naturalLine_moment` and `continuous_extension_moment` give the natural
boundary and the continuous extensions of all derivatives.

At scale $L>0$, `factor_regular` proves that
$$
 C_L(s)=\frac{\pi^{s/2}\Gamma(1+s)}
                  {(2L)^s\Gamma(1+s/2)}
$$
is analytic and nonzero for $\Re s>-1$. `naturalLine_of_endpoint`
assumes $F$ analytic on $\Re s<a$, $R$ analytic on $\Re s>-1$
and $F=C_L M_a+R$ on $-1<\Re s<a$. It concludes the full
natural line and hence the path criterion for $F$. No formula on
the far left or on the boundary is required.

## Written proof · the exit kernel

Take the positive random variable $X$ of the
[first-exit model](holonomy-exit-walk.md), normalized at folded distance $d=\min(t,1-t)$ by
$$
 K_d(u)=\mathbb E_d e^{-\pi u^2X}
       =\frac{\cosh((1-2d)Lu)}{\cosh(Lu)}.
$$
For $\Re s>-1$ the single-cut transform is
$$
 F_d(s)=\mathbb E_d X^{-s/2}
       =\frac{\pi^{s/2}}{\Gamma(1+s/2)}
         \int_0^\infty u^s(-K'_d(u))\,du.
$$
For fixed $X$ substitute $v=\pi u^2 X$. Differentiation inside
the expectation is justified locally for $u>0$ by exponential
damping. Tonelli first gives the identity at real $s$ and absolute
convergence then covers complex $s$. Indeed $K'_d$ is bounded near
zero and decays exponentially at infinity for fixed $d>0$.

Replacing $K_d$ by $e^{-2Ldu}$ in the integral gives $C_L(s)d^{-s}$.
For the remainder use
$$
 K_d(u)-e^{-2Ldu}
 =\frac{e^{-2L(1-d)u}-e^{-2L(1+d)u}}{1+e^{-2Lu}}.
$$
The two numerator rates lie in $[L,3L]$ and sum to $4L$.
The denominator is at least one and its derivative has modulus
at most $2L$. Thus the derivative of the difference has modulus at
most $8L e^{-Lu}$ for $u\ge0$, uniformly in $0<d\le1/2$.
On compact subsets of $\Re s>-1$ this bound permits averaging and
differentiating the remainder integral at every order, including
the factors $(\log u)^j$. It gives the analytic $R$ in the strip
formula for the dyadic mixture.

For completeness, all positive moments are bounded uniformly in
$d$. Write $v=u^2$. The ratio of the two even power series is
analytic in $v$ near zero with coefficients bounded uniformly in
$d$ at each fixed order. For $v>0$ its $m$th derivative equals
$(-\pi)^m\mathbb E_d[X^m e^{-\pi vX}]$. Monotone convergence as
$v\downarrow0$ gives the uniform integer moment bounds, and
$x^r\le1+x^m$ for $0\le r\le m$ gives the rest. The strip
calculation gives finite negative moments at real $0<s<a$ when
$a>0$. Domination by moments at two real exponents bracketing
each compact vertical range now gives holomorphy of the mixture
on $\Re s<a$, also when $a=0$. These arguments supply the
probabilistic hypotheses of the Lean transfer theorem on paper.

## Written proof · finite positive replacements

Keep any finite initial segment of the dyadic masses unchanged.
Choose finitely many readings linear in the law and combine their
single-cut values into real vectors $v_n$, splitting complex values
and adjoining a constant one. Assume $\sum_n p_n\|v_n\|<\infty$.
This includes bounded raw tests and every fixed endpoint derivative
at $\Re s\le a$ by the series estimate, using interior limits on
the line. The product rule in the endpoint decomposition also
gives absolute integrability of the completed transform's limiting
derivatives there. The remainder derivatives are uniformly
bounded in the cut on compact subsets of $\Re s>-1$, and
the series bound controls the derivatives of $d^{-s}$.

From the indices after the frozen segment choose a finite basis
of the span of the corresponding vectors. For $N$ beyond all
basis indices truncate after $N$ and express
$\sum_{n>N}p_n v_n$ in this basis. The sum lies in the span by
finite-dimensional closedness. Add the signed coordinates to the
masses at the chosen indices. The coordinate maps are continuous,
so the corrections tend to zero. All retained masses are positive
for large enough $N$, the constant coordinate restores total mass,
and every prescribed reading agrees exactly. The change in $\ell^1$
is at most the tail mass plus a fixed constant times
$\sum_{n>N}p_n\|v_n\|$, hence tends to zero.

Each finite law has an entire endpoint sum and an entire completed
exit transform. Its cuts are strictly interior, so the endpoint
integral gives all negative moments and the estimate near $u=0$
gives all positive moments. A deterministic
procedure halting after finitely many such queries at the dyadic
law therefore shares its complete transcript with an arbitrarily
close finite law. Apply the construction to just the queries
encountered and then induct over the answers. This covers
one-sided boundary derivatives, even at multiple phases.

## Written strengthening · exact Gevrey order two

At **every** boundary point the formal Taylor series of the limiting
derivatives has radius zero. More precisely, the smallest exponent
$\sigma$ admitting a bound $|S_a^{(j)}(s)|\le A B^j(j!)^\sigma$
for all $j$ is two, even if $A,B$ may depend on the point. This
growth condition is called Gevrey order $\sigma$. The upper bound
is uniform in the entire closed half-plane, since
$$
 (2j+2)!\le 4^{j+1}((j+1)!)^2\le 4\cdot16^j(j!)^2.
$$

For the lower bound take $j=2^k$ and $n=2k+1$. Then $y_n=4j^2$
and the central term has modulus $D_j=(4j^2)^j e^{-2j}$.
For $D(y)=y^j e^{-\sqrt y}$ the ratio toward higher frequencies
is $D(2y)/D(y)=2^j e^{-(\sqrt2-1)\sqrt y}$, decreasing in $y$.
Toward lower frequencies the ratio is
$D(y/2)/D(y)=2^{-j} e^{(1-1/\sqrt2)\sqrt y}$, increasing in $y$.
Starting at the central frequency, each step outward on either
side therefore costs at most $q^j$, where
$$
 q=\max\{2e^{-2(\sqrt2-1)},\,e^{2-\sqrt2}/2\}<1.
$$
Indeed $2-\sqrt2<2/3<\log 2<3/4<2(\sqrt2-1)$, with the middle
inequalities from the midpoint and trapezoid bounds for $1/x$
on $[1,2]$. Once $q^j\le 1/5$ the remaining terms together
have norm at most $2D_j q^j/(1-q^j)\le D_j/2$. The reverse
triangle inequality gives $|S_a^{(j)}(s)|\ge D_j/2$ uniformly in
the phase. For $0\le\sigma<2$ use $j!\le j^j$ to get
$$
 \left(\frac{|S_a^{(j)}(s)|}{(j!)^\sigma}\right)^{1/j}
 \ge 2^{-1/j}\,4e^{-2} j^{2-\sigma}\longrightarrow\infty
$$
on this subsequence. In particular $\sigma=1$ gives zero Taylor
radius. The same bounds up to normalization hold for $M_a$.
A direct Lean test of this strengthening would compare the two
geometric tails against the central term before taking any limits.

[Unknown-width sharp finite designs](holonomy-width-design.md) ·
[Independent review](referee-report-natural-scale.md)

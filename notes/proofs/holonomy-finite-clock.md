# Five readings of a marked return clock

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Five distinct positive exponents determine the offset, gain, reflected
cut fraction and normalized base.** The four-reading obstruction below
holds for every fixed choice of the exponents. Adaptive sampling changes
the answer for rational cuts.

## 1. The inverse in Lean

Choose $0<w<1$, an interior cut $0<a<M$, an offset $u$ and a nonzero
real gain $g$. Put $d=\min(a,M-a)$. Measure the
[finite matrix inverse](holonomy-return-resolvent.md) at $w^p$,
with the exponent $p$ known. The rational continuation gives
$$
 f(p)=u+g\frac{w^{2dp}+w^{2(M-d)p}}{1+w^{2Mp}}
     =u+gR(p),\qquad R(p)=\frac{\cosh(Bp)}{\cosh(Ap)},
$$
where $A=-M\log w$ and $B=-(M-2d)\log w$. Thus $A>B\ge0$.
The measurement uses the continued resolvent. Convergence of the
series of physical counts at these points is unnecessary.

In the namespace `TDCSG.Continuation.FiniteClock`,
[`interior_readings_iff`](../../TDCSG/Continuation/FiniteClock.lean)
says that two such observers agree on a finite set of at least five
positive exponents **if and only if** they have the same
$$
 u,\quad g,\quad d/M=(A-B)/(2A),\quad w^{2d}=e^{B-A}.
$$
Only the first gain needs a nonzero hypothesis. For example the cut
$3/4$ at $w=1/4$ and the cut $2/8$ at $w=1/2$ agree everywhere
with the same calibration. Endpoint cuts or a vanishing gain would
allow constant data. The midpoint is included.

[`five_samples`](../../TDCSG/Continuation/FiniteClockSamples.lean)
covers all real $A>B\ge0$. Clear both positive denominators in the
difference of two readings. There are three products of two coshes,
with coefficients $u-u'$, $g$ and $-g'$. Two coefficients have the
same weak sign. Reverse the whole sign if needed, then move the third
product to the other side. Each product expands into four real
exponentials. The left side has nonnegative coefficients, and the
right side has four terms of arbitrary sign. Evenness gives ten
distinct real points of agreement. Nine suffice.

The general lemma [`expSum_eq`](../../TDCSG/Continuation/FiniteClockZeros.lean)
compares a nonnegative combination of real exponentials with any
$m$ terms at more than $2m$ distinct real nodes. At $m=0$, positivity
at one node forces every left coefficient to vanish. Otherwise choose
a right frequency $b$, divide both sums by $e^{bx}$, and differentiate
twice. Rolle's theorem gives a derivative zero in each open gap between
successive zeros of the difference. In Lean we select a witness for
every ordered pair of nodes and use the interleaving cardinality
bound twice. This leaves more than $2(m-1)$ nodes. The new multiplier
$(a-b)^2$ preserves the left signs and kills the chosen right term,
even with repeated frequencies. Induction makes the second derivative
of the difference zero everywhere. Each of the first derivative and
the difference has a zero, so both vanish identically.

The limit at infinity gives $u$, then evaluation at zero gives $g$.
These are consequences of the identity and require no further samples.
For calibrated $r=R(p)$ and $s=R(2p)$ with $p>0$,
[`denominator_sq` and `calibrated`](../../TDCSG/Continuation/FiniteClockProfile.lean)
give
$$
 X^2=\frac{1-s}{2(r^2-s)},\qquad Y=rX,
 \qquad X=\cosh(Ap),\quad Y=\cosh(Bp).
$$
Indeed $s(2X^2-1)=2Y^2-1$ and $s<1$, so $r^2-s>0$. Positivity
and strict increase of cosh on the nonnegative ray give uniqueness.
One calibrated reading permits every fixed $B/A\in[0,1)$ by varying
$A$ continuously from zero to infinity.

## 2. Arithmetic consequence in Lean

For a cut already reflected into the first half, `fit` tests $M=dq$
by $2A=q(A-B)$ for each natural $q$. When this holds, the normalized
coefficient variable is $v^d$ with $v=w^{2p}$. The midpoint has
leading coefficient two, so divide it out before testing multiplication.
By the [return coefficient theorem](physics-return-clock.md),
[`multiplicative_iff`](../../TDCSG/Continuation/FiniteClockArithmetic.lean)
identifies the existence of such a subdivision with completely
multiplicative normalized coefficients precisely when
$$
 B=0,\qquad A=2B,\qquad\text{or}\qquad 2A=3B.
$$
These are the half, quarter and sixth cuts. This finite inverse assumes
a single cut. For an unrestricted analytic germ, adding
$x^2\prod_j(x-x_j)$ preserves every sample and the value and derivative
at zero. The [analytic clock theorem](../../TDCSG/Physics/ReturnClock.lean)
uses an infinite tail of a doubling orbit to handle a different class
of competitors.

## 3. Why four fixed readings fail (written proof)

Fix $0<p_1<p_2<p_3<p_4$. Use cuts $1/3$ and $1/4$ and allow different
scales $s,t>0$. Their profiles at scale $u$ are $R_j(up)$ with
$$
 R_3(z)=1/(2\cosh z-1),\qquad R_4(z)=\cosh z/\cosh(2z).
$$
Each is realized with $d=1$ and $w=e^{-u/2}$. Put $x_i=p_i^2$,
$$
 D_i=\frac{R(up_i)-R(up_{i+1})}{x_{i+1}-x_i},\quad H=D_2/D_1,\quad K=D_3/D_2.
$$
Both profiles decrease strictly on the positive ray. Equal $H$ and
$K$ mean the triples of slopes are positive multiples, so a positive
gain and an offset match all four readings.

**Match the first ratio.** $H_3$ decreases strictly from one to zero.
For $d(z)=-R_3'(z)$ and $c=\cosh z$, $b=\sinh z$, the logarithmic
derivative in log scale is $z\coth z-4zb/(2c-1)$. The first term has
derivative at most $b/c$ by $z\ge\tanh z$. The second has derivative
$$
 4\frac{b(2c-1)+z(2-c)}{(2c-1)^2}>b/c.
$$
For $c\le2$ drop $z(2-c)$, and otherwise use $z\le b$.
Hence $d(vp)/d(up)$ decreases in $p$ for $v>u$. Integrating
on the two adjacent intervals shows $D_2(v)/D_2(u)<D_1(v)/D_1(u)$.
The endpoint limits follow from the expansions below. Also
$-R_4'(z)/z=(\tanh z/z)c(2c^2+1)/(2c^2-1)^2$ is strictly decreasing
since both factors decrease. Thus $0<H_4<1$ by comparison of slopes
in squared position. Set $s(t)=H_3^{-1}(H_4(t))$, continuous with
limits zero and infinity at the respective ends.

**Small scales.** Write $R(z)=1-Cz^2(1-dz^2+ez^4+O(z^6))$.
The triples $(C,d,e)$ are $(1,11/12,301/360)$ and
$(3/2,19/12,921/360)$. Put $h=(1-H)/(x_3-x_1)$,
$k=(1-K)/(x_4-x_2)$. Dividing adjacent slopes gives
$$
 h=du^2+((x_1+x_2)d^2-(x_1+x_2+x_3)e)u^4+O(u^6)
$$
and the same formula with shifted indices for $k$. Thus
$(h-k)/h^2$ tends to $(x_4-x_1)e/d^2-(x_3-x_1)$.
Since $602/605<1842/1805$ for the respective $e/d^2$, at equal
$H$ we get $K_4(t)>K_3(s(t))$ near zero.

**Large scales.** The expansions are
$R_3(z)=e^{-z}(1+e^{-z}+O(e^{-2z}))$ and
$R_4(z)=e^{-z}(1+O(e^{-2z}))$.
Thus $D_i^{(3)}(t)/D_i^{(4)}(t)=1+e^{-p_it}+o(e^{-p_it})$.
The log derivatives of $H_3,K_3$ tend to $-(p_2-p_1),-(p_3-p_2)$
by differentiation. Applying the mean value theorem first to
$\log H_3$ and then to $\log K_3$ gives
$$
 s(t)-t\sim-\frac{e^{-p_1t}}{p_2-p_1},\qquad
 \log\frac{K_3(s(t))}{K_4(t)}
 \sim\frac{p_3-p_2}{p_2-p_1}e^{-p_1t}.
$$
Continuity forces a collision. Only the quarter cut passes the
multiplicativity test. Thus five fixed samples are necessary even
for that decision.

## 4. Adaptive readings (written proof)

Suppose the cut fraction belongs to a known countable set, for
example the rational fractions. Read $1,2,4$. For each fixed fraction
the profile is strictly decreasing in positive exponent, since
$A\tanh(Ap)>B\tanh(Bp)$. The predicted $H$ is therefore analytic
in positive scale and nonconstant by
its limits one and zero. Hence its level set is countable. Each
candidate scale and fraction fixes the calibration from the first
two readings. Two distinct fitted profiles can coincide at at most
one further positive exponent by the five-sample theorem. A fourth
exponent in $(8,16)$ outside the countable set of collisions suffices.

Three adaptive readings cannot decide even multiplicativity. Give any
deterministic strategy two distinct outputs decreasing in the first
two distinct arguments, repeating answers to repeated questions.
The third argument is now fixed. For three distinct arguments in
sorted order both $H_3$ and $H_4$ attain every value strictly between
zero and one. Match one such value and adjust both affine calibrations
to the two supplied outputs. This matches the third as well.

The fourth choice assumes exact real exponents. No continuous choice
on raw triples with values in $(8,16)$ works for the initial
$1,2,4$. Normalize their readings to $(1,0,-4H)$ along the matched
curve above. The opposite inequalities at small and large scale
are uniform for $p_4\in[8,16]$ by compact Taylor bounds and the gap
$p_4-p_3\ge4$. Continuity would still force a collision. Countable
avoidance gives a mathematical decision rule, without a numerical
stability guarantee or an effective procedure for recognizing an
arbitrary exact rational from noisy data.

With rational cuts, a real-number oracle for each of the first
three readings also allows a search for some valid fourth exponent.
Enumerate pairs of fractions and integers $n\ge2$. Restrict both
scales to $[1/n,n]$ and require a gap of at least $1/n$ for equal
fractions. For each such compact set, the two level sets of $H$
are finite. Thus only finitely many exponents can cause a collision.
Starting with $[9,15]$, choose a closed rational subinterval of
positive length at most half the previous length, excluding all
collisions for the current compact set. To certify exclusion, add
the squared discrepancies in the two fits of $H$ and in the two
predictions of
$$
 (R(p)-R(1))/(R(2)-R(1)).
$$
On a collision-free subinterval the sum has positive minimum.
Search candidate intervals in parallel by refining interval bounds
on the compact domains, using the two closed triangles for the
gap constraint. Strict positivity is eventually certified for
some candidate at every stage. The nested intervals specify an
exponent to arbitrary precision. Different oracle descriptions of
the same readings may give different valid answers. The fourth
measurement itself still assumes exact access at that real exponent.
[Independent review](referee-report-finite-loop.md)

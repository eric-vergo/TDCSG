# Referee report on three weighted translations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The [uniform cubic estimate](triangle-uniform.md) and
[quadratic criterion](triangle-dependent.md) hold with the stated
quantifiers. I found no proof gap. The sharp claims concern powers and
orders of growth. The optimal numerical constants remain undetermined.

## Checks on the estimates

1. The signal has counting mass at most $M$ and is summable. The residual
   bound holds at every complex argument. A finite set of taps assigns
   one weight per position. If coincident taps are counted separately,
   the cancellation example in [the tests](../../scripts/walls/TriangleUniform.lean)
   defeats the cubic estimate with the original sum of magnitudes.
2. At dyadic length $n$ the grid mean for $T_n^2$ costs
   $520\cdot16448$ for $L\ge8n$. The row centre may vary with the other
   coordinate. Parseval uses $L=72n+1$, strictly larger than twice
   the support radius $36n$. The squared filter applied to the signal is
   $T_n^8$. Its two factors $T_n^4$ allow the weighted row bound. With
   $p\ne0$ only one coordinate must be injective along a row. With
   independent addresses the full row costs at most $M$. These are
   different hypotheses.
3. For weights $2,-3+\eta,1$ at $0,1,3$, $0<\eta\le1$, dividing the
   residual by $6-\eta$ gives the normalized lower coefficient
   $(6-\eta)/(130\sqrt\eta)$. This tests the quadratic loss as the
   gap closes. The fixed strict triangle estimate permits a different
   constant for each magnitude triple.
4. A collision of integer addresses gives a common step when the sites
   are distinct. The second difference bound works for negative steps
   by shifting the recurrence backwards. The unperturbed weights are
   fixed for every signal length. Increasing all magnitudes by $N^{-2}$
   costs at most three in residual and makes them strict. The strict
   examples can therefore depend on the proposed constant. For four
   distinct taps the verified bounds still leave powers four and five
   undecided.

## Independent Lean tests

I read the definitions and proofs, built the public library and ran
[fresh tests](../../scripts/reviews/TriangleUniformReview.lean) before consulting
the accompanying scripts and notes. In `TDCSG.Walls.TriangleUniformReview`,
`real_criterion` characterizes the existence of one quadratic constant
for all strict masks with real shifts $1,r$ by irrationality of $r$.

At shifts $1,q$ with independent addresses, let $M=1$ and let the strict
weights have total magnitude at least one. For natural $m,d$,
`threshold` gives a uniform bound $|f(x)|^m\le K\varepsilon^d$ exactly
when $m\ge2d$. The upper constant works simultaneously for all such
$q$. For the converse, `small_tap` uses weights $1,-1,1/N$. The
first-order box signal divided by $3N^2$ has peak $1/(3N)$, mass at most
one and residual at most $1/N^2$ for every $q$. At $q=\sqrt2$,
`fixed_vs_uniform` tests $m=3,d=2$. Every fixed strict mask admits the
estimate, while the family admits no common constant.

## Matching lower bound for the squared residual

**Written argument.** Fix independent displacements $p,q$ and arbitrary
complex weights $u,v,w$ with ordered magnitudes $a\ge b\ge c>0$,
$a+b+c=1$ and $g=b+c-a>0$. Set $D=\sqrt{cg}$ and $d=c/b$, both in
$(0,1]$. The Lean test `tilted_zero` gives unit complex $X,Y$ with
$$
u+vX+wY=0,\qquad |wY-dvX|\le 2D.
$$
The following cutoff and Taylor estimates are written proofs.

Put $k(t)=\max(1-t^2,0)^3$, $h(x,y)=k(x)k(y)$ and
$$
f(ip+jq)=X^iY^j h(D^2 i,D(j-di)),\qquad (i,j)\in\mathbb Z^2.
$$
Set $f=0$ off the generated subgroup. Injectivity makes the definition
unambiguous, even on a dense subgroup of a line. The peak is one. At
most $3/D^2$ integers $i$ occur, and each permits at most $3/D$ integers
$j$. Thus $M=9/D^3$ suffices.

The cutoff is twice continuously differentiable, with
$|k|\le1$, $|k'|\le6$ and $|k''|\le30$ by differentiation on $[-1,1]$
and vanishing through second order at both endpoints. The Hessian of
$h$ has diagonal entries bounded in modulus by 30 and mixed entries by
36, giving operator norm at most 66. The two shifts act by steps
$(D^2,-dD)$ and $(0,D)$ on the arguments of $h$. Their squared lengths
are at most $2D^2$. After removing the common phase, the constant term
cancels. The linear term
$$
D^2 vX h_x + D(wY-dvX)h_y
$$
has modulus at most $18D^2$. The combined Taylor remainder is at most
$66(b+c)D^2$. Outside the subgroup all three terms vanish. Taking
$\varepsilon=84D^2$, any coefficient in
$|f(0)|^3\le K M\varepsilon^2$ must satisfy
$$
K\ge \frac{1}{9\cdot84^2\sqrt{cg}}.
$$
This matches the dependence in [angle](../../TDCSG/Walls/TriangleUniformAngle.lean)
for every normalized strict triple and every choice of phases. A next
test is to formalize this cutoff and its count on the tilted lattice.

## Reproduction

The library built successfully. All five scripts passed with the flags
below. Their 50 axiom queries returned only `propext`, `Classical.choice`
and `Quot.sound`. I also checked the scoped direction and agent summaries.
[Kenyon, Okounkov and Sheffield, Lemma 4.4, p. 1039](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p06.pdf#page=21)
concerns Fourier asymptotics at a simple torus zero. The finite estimates
do not invoke that asymptotic formula. Separate kernel replay is outside
this review.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for f in scripts/*/TriangleUniform*.lean; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true "$f" || exit 1
done
```

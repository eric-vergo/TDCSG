# A reciprocal exit law with a zero off the critical line

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**For a positive mixture of two cuts at eight bins, the Mellin
transform has exactly one zero, counting multiplicity, in**
$$
 |s-c|<h,\qquad c=0.829205+37.026049i,\qquad h=10^{-5}.
$$
The exit time is infinitely divisible under addition. Its logarithm
is not. The law obeys the same weighted reciprocity as the four primitive examples in the
[exit calculation](holonomy-exit-walk.md). The difference is arithmetic.
Its coefficients fail multiplicativity even on coprime arguments.

## The two cuts

Put $M=8$, $N=16$, $u=\sin(\pi/8)$, $v=\cos(\pi/8)$ and
$\beta=(1-u)/v$. Take cuts $1,3$ with probabilities $d,d\beta$,
where $d=1/(1+\beta)$. Let $\tau$ be the time for standard Brownian
motion starting at $2a$ to reach either endpoint of $[0,16]$ and set
$X=\pi\tau/32$. For $x>0$ the Laplace transform is
$$
 \mathbb E e^{-x^2\tau/2}=\frac{\cosh(6x)+\beta\cosh(2x)}{(1+\beta)\cosh(8x)}
 =d\sum_{n\ge1} b_n e^{-2nx}.
$$
The table $b$ has period sixteen, vanishes on even indices and reads
$(1,\beta,\beta,1,-1,-\beta,-\beta,-1)$ on the odds. For odd $n$,
$\mathbb E_a\sin(2\pi n a/N)=d b_n=d\sqrt N b_n/4$.
Indeed the first two entries before multiplying by $d$ are
$u+\beta v=1$ and $v-\beta u=\beta$. Reflection about four
and the sign change after eight give all others. Thus the same
Fourier and Mellin arguments apply. For the scaled exit time $X$
and $F(s)=\sum_{n\ge1} b_n n^{-s}$,
$$
 \mathbb E X^{-s/2}=\frac d4(16/\pi)^{(s+1)/2}\Gamma((s+1)/2)F(s)
 =\mathbb E X^{-(1-s)/2}.
$$
The factor multiplying $F$ is regular and nonzero on the displayed disk.

The odd character $\chi$ modulo sixteen with $\chi(3)=i$ is determined
by $3,-1$, which generate the units. The table gives
$2F=(1-i\beta)L(s,\chi)+(1+i\beta)L(s,\bar\chi)$.
Compare the linear combinations in
[Bombieri and Ghosh, §5](https://doi.org/10.1070/RM2011v066n02ABEH004740).
Here $b_3 b_5=\beta^2$ while $b_{15}=-1$. This test says nothing
about zeros of either individual character series.

## The time is infinitely divisible under addition

Put $\theta=\arccos((1-\beta)/2)\in(\pi/3,\pi/2)$. The numerator
normalized to one at zero factors as
$$
 \cosh(2x)\frac{\cosh(4x)-\cos\theta}{1-\cos\theta}
 =\cosh(2x)\frac{\sin(\theta/2+2ix)\sin(\theta/2-2ix)}
                     {\sin^2(\theta/2)}.
$$
Use the [sine product](https://dlmf.nist.gov/4.22.E1) and
[cosh product](https://dlmf.nist.gov/4.36.E2). For the sine pair,
the linear prefactors give $1+16x^2/\theta^2$. Pairing terms of
index $k\ge1$ gives the two factors $1+16x^2/(2k\pi\pm\theta)^2$.
Thus the numerator factors $1+x^2/r^2$ have ordered frequencies
$r$ given in units of $\pi/16$ by
$$
 (4\theta/\pi,4,8-4\theta/\pi)+8j,\qquad j=0,1,\ldots .
$$
Pair these with the denominator frequencies $q$ given in the same
units by $(1,3,5)+6j$. Each $r>q$. The reciprocal squares are
summable, so the products converge absolutely for real $x$ and
the pairing is valid.

At the Laplace variable $z=x^2/2$ for the unscaled exit time each
ratio is $(1+Az)/(1+Bz)$ with $0<A=2/r^2<B=2/q^2$. Its negative
logarithm equals
$$
 \int_0^\infty(1-e^{-zt})\left(\int_A^B e^{-t/u}\frac{du}{u^2}\right)dt.
$$
Integrating in $t$ first gives $\int_A^B z/(1+uz)\,du$.
The density in parentheses has mass $\log(B/A)$ and first moment
$B-A$. Take a Poisson number of independent jumps with this mean
count $\log(B/A)$ and the normalized density. Summing the Poisson
series gives exactly the paired Laplace transform. The independent
sum over pairs is finite almost surely since $\sum(B-A)<\infty$.
Dividing each Poisson mean by any integer $m\ge1$ gives a law whose
$m$ independent copies sum to the exit law by uniqueness of Laplace
transforms. This proves additive infinite divisibility for the time
and its positive rescalings.

## Counting the zero

The partial sums of $b$ are bounded by four. Partial summation gives
holomorphy on $\Re s>0$ and $|F(s)|\le 4|s|/\Re s<300$ on
$|s-c|\le1/4$. Cauchy's estimates bound the error after the linear
term on $|s-c|\le h$ by $300(4h)^2/(1-4h)<5\cdot10^{-7}$.

The calculation below gives $|F(c)|<10^{-6}$ and
$\Re(F(c+h)-F(c-h))>3\cdot10^{-5}$. Applying the error bound
at both endpoints yields $h|F'(c)|>1.45\cdot10^{-5}$.
On the circle of radius $h$ the linear term $F'(c)(s-c)$ therefore
dominates the sum of the constant and remainder. Rouché's theorem
gives the count.

**Why the logarithm fails.** Write the zero as $\sigma+it$. Weight
the law of $Y=\log X$ by $e^{-\sigma Y/2}$ and renormalize. Its
characteristic function vanishes at $-t/2$. If $Y$ were a sum of
$m$ independent identically distributed variables, the weighting
would preserve that decomposition by applying the same exponential
weight to each summand. Every exponential moment of $Y$ is finite
by the exit bounds, so each factor has finite exponential moments
as well. With $V$ the variance of the weighted sum, each centered
weighted summand has variance $V/m$. Its characteristic function
at $-t/2$ differs from one by at most $|t|\sqrt{V/m}/2$, by
$|e^{iu}-1|\le |u|$ and Cauchy–Schwarz. For large $m$ no factor
can vanish, a contradiction.

An argument independent of zero locations covers the four primitive
examples too. For any of these nonconstant exit times, including the
eight-bin mixture, the two tail bounds give
$\mathbb E\exp(\delta(X+1/X))<\infty$ for some $\delta>0$.
Thus $J(s)=\mathbb E e^{sY}$ satisfies
$\log J(\pm s)=O(s\log s)$ as $s\to+\infty$, by maximizing
$u^s e^{-\delta u}$ over $u>0$ and using Jensen for the lower bound.
If $Y$ were infinitely divisible, take one of its $m$ identically
distributed independent summands $Z$ and an independent copy $Z'$.
For real $s$,
$$
 J(s)J(-s)=\big(\mathbb E\cosh(s(Z-Z'))\big)^m
 \ge (1+s^2\operatorname{Var}(Y)/m)^m .
$$
Letting $m$ tend to infinity contradicts the growth bound because
$\operatorname{Var}(Y)>0$. Nonconstancy follows from the Laplace
transform. Its logarithm is $-2x+O(1)$ at infinity, whereas a
constant positive time would give a negative quadratic.

## Reproducing the bounds

The [Lean executable](../../scripts/continuation/ExitClockZero.lean) checks the
integer inequalities for $\beta$, the weights and the floors below.
The analytic estimates and the passage from integers to bounds on
$F$ are written proofs.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/continuation/ExitClockZero.lean --check
```

| Argument | Real floor in units of $10^{-12}$ | Imaginary floor in the same units |
|---|---:|---:|
| $c$ | −134180 | −689509 |
| $c+h$ | 15238870 | −1577836 |
| $c-h$ | −15507368 | 198841 |

Each floor is for the computed finite sum. The true component lies
within two units of the tabulated integer after scaling by $10^{12}$.

**Tail.** Keep $n<1025$ unchanged. For $S(g)=\sum_{n\ge1025} b_n g(n)$
put $Dg(n)=g(n)-g(n+8)$. The sign change gives
$2S(g)=\sum_{n=1025}^{1032} b_n g(n)+S(Dg)$.
Iterating sixteen times leaves weights
$\sum_{k=r}^{15}2^{-k-1}\binom{k}{r}$ on the original terms in
block $1025+8r$ through $1032+8r$, $0\le r<16$.
The shift sign cancels the sign in the binomial expansion.
For $g(t)=t^{-s}$ the residual $2^{-16}S(D^{16}g)$ has modulus at most
$$
 (4\cdot41)^{16}\sum_{n\ge1025}n^{-3/4-16}
 \le \frac{(4\cdot41)^{16}1024^{1/4-16}}{16-1/4}
 <8\cdot10^{-14}.
$$
Indeed the sixteenth difference integrates the sixteenth derivative
over sixteen intervals of length eight, and $|s+j|<41$ at the three
arguments for $0\le j<16$.

**Rounding.** Use the lower bound $0.66817863791929891999775768$
for $\beta$ with error at most $10^{-26}$, checked by integer square
roots. Floor intermediate real components to forty decimal places
at these steps.

1. Write $n=2^m t$ with $1\le t<2$. For $t$ and for two use the
   first forty terms $2z^{2k+1}/(2k+1)$ with $z=(t-1)/(t+1)$,
   flooring each term. Since $z\le1/3$, the omitted tail is less than
   $10^{-40}$. As $m\le10$, the error in $\log n$ is below $10^{-37}$.
2. Floor $q=-s\log(n)/512$ componentwise. Its error is below $10^{-37}$
   and its modulus below $0.61$. Starting at one, floor each term
   obtained by multiplying the previous term by $q/j$, $1\le j\le35$.
   Each term error stays below $10^{-36}$ by induction, since the
   exact terms have modulus at most one. The tail of the exponential
   is bounded by $e/36!<10^{-40}$.
3. Square the sum nine times, flooring after each square. The exact
   moduli are at most one, so an error $\delta<1$ becomes at most
   $3\delta+2\cdot10^{-40}$. The final error is below $10^{-29}$.
   Multiply by the table and weights and sum exactly. All weights
   lie in $[0,1]$ and there are 576 odd inputs, giving a total
   arithmetic error below $10^{-22}$ before the final floor.

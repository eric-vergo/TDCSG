# How many locations fit a rational exponential matrix?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $x_1,\dots,x_n$ be distinct real points of $[-1,1]$ and $T>0$.
Suppose $D$ and $p$ are positive integers, $D,e^T\le 2^p$, and
$D e^{T x_i x_j}$ is an integer for every pair. Then **$n\le 56p$**.
[ExponentialGram.card_le](../../TDCSG/Physics/ExponentialGramBasic.lean)
requires no lower bound on the gaps between points.

This finite bound gives an irrational entry on every rationally independent
triple. For an independent triple $1,u,u^2$ and any $t>0$,
[irrational_pow](../../TDCSG/Physics/ExponentialGram.lean) finds an
irrational $e^{t u^j}$ with $0\le j\le4$. With two different lists of
locations, [irrational_pow_le_three](../../TDCSG/Physics/ExponentialGramSix.lean)
cuts the list to $0\le j\le3$.

## A short integer vector

Write $H=2^p$. Unless all sites are zero, choose a nonzero column
location $y$. The integers $D e^{T x_i y}$ are distinct and lie between
$1$ and $H^2$. Thus $n\le H^2$.

Choose $1\le b\le p$ and $A=2^b$. For a vector $c$ with entries
$0,\ldots,A-1$, the moments $M_k(c)=\sum_i c_i x_i^k$ have absolute
value below $H^3$. The code
$\lfloor(M_k(c)+H^3)H^4\rfloor$ has at most $H^8$
possible values. If $bn>56p^2$, two vectors agree in the first $7p$
codes. Their difference $a\ne0$ has $|a_i|<A$ and
$|M_k(a)|\le H^{-4}$ for $k<7p$. Beyond this range $H^3\le 2^k/H^4$.

For every $|y|\le1$, summing the exponential series now gives

$$
\left|\sum_i a_i e^{T x_i y}\right|
\le \sum_{k\ge0}\frac{T^k}{k!}\frac{1+2^k}{H^4}
=\frac{e^T+e^{2T}}{H^4}<\frac1H.
$$

[exists_small_columns](../../TDCSG/Physics/ExponentialGramBasic.lean)
allows an infinite family of such $y$. Set $b=p$. If $n>56p$,
each signed sum at $y=x_j$ vanishes because multiplication by $D$ gives
an integer of absolute value below one. Yet `hasSum_form` and `form_pos` give

$$
\sum_{i,j}a_i a_j e^{T x_i x_j}
=\sum_{k\ge0}\frac{T^k}{k!} M_k(a)^2>0.
$$

The Vandermonde matrix forces at least one nonzero moment below order $n$.

## From entries to grids

Take real lists $v,w$ separately linearly independent over $\mathbb Q$.
Form all sums $\sum_i a_i v_i$ with $0\le a_i<m$, divided by
$m C_v$ for $C_v=1+\sum_i|v_i|$. Use length $l$ for the second list.
These sites are distinct on each side. At $T=mlt C_v C_w$ the entry for
$a,b$ is $\prod_{i,j}(e^{t v_i w_j})^{a_i b_j}$ by
[grid_exp](../../TDCSG/Physics/ExponentialGram.lean).
If all the generators were rational, the product $B$ of their denominators
would give the common denominator $B^{ml}$. Choose $K>0$ with
$B,e^{t C_v C_w}\le2^K$. The grid satisfies the height bounds at $p=Kml$.

* For $v=w$ a triple, put $m=l=56K+1$. Then $m^3>56Km^2$,
  contradicting `card_le`. This is `irrational_entry`.
* For a triple and a pair, use $m=N^2$, $l=2N^3$, $N=112K+1$.
  The $4N^6$ columns outnumber twice the $N^6$ rows.
  [FiniteClock.expSum_eq](../../TDCSG/Continuation/FiniteClockZeros.lean)
  extends a vanishing column sum to every real argument by Rolle's theorem.
  Evaluating at the row locations gives the same positivity contradiction.
  Thus [card_le_rect](../../TDCSG/Physics/ExponentialGramSix.lean)
  would imply $N^6\le112KN^5$.

The second case proves `six_exponentials`, the real irrationality assertion
in [Waldschmidt's interpolation article](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/EID.pdf#page=4).
His [elementary proof](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SixExponentialsIrrationality.pdf)
uses an interpolation determinant. The Lean argument here uses signed
column sums. The full six exponentials theorem allows complex lists and
concludes transcendence. These modules prove irrationality over the reals.
A next test is to replace the denominator bound with a lower bound for
nonzero algebraic column sums, using the separate budget $b$.

## Checks

Run `lake build TDCSG` and `lake env lean scripts/physics/ExponentialGram.lean`.
The [controls](../../scripts/physics/ExponentialGram.lean) use the
[principal tie threshold](../../TDCSG/Continuation/MahlerValue.lean) for
$u$ and $t=\log 2$. The zeroth value is two, so at least one of
$j=1,2,3$ works. At $u=1$ every value is two. Repeated sites and zero
scale also defeat the corresponding obstructions. The interval test
uses $908$ labels and $|a_i|<32$ for a uniform error below $1/512$.

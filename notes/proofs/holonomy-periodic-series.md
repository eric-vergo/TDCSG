# Continuing a periodic Dirichlet series along a path

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix a positive integer $q$ and any function $a:\mathbb N\to\mathbb C$
with $a(n+q)=a(n)$. Start at $\Re x>1$ with the germ of
$F(s)=\sum_{n\ge1}a(n)/n^s$. Write $\mu=q^{-1}\sum_{j=0}^{q-1}a(j)$.

**A continuous path from $x$ admits continuation exactly when $\mu=0$
or the path avoids one at every time.** The terminal germ then depends
only on the endpoint. For $\mu=0$ the function is entire. Otherwise its
only pole is simple, at one, with residue $\mu$.

The [main theorem](../../TDCSG/Continuation/PeriodicSeries.lean)
is `continuation` in `TDCSG.Continuation.PeriodicSeries`. It includes
the ordinary series and the analytic extension of $(s-1)F(s)$ through
one. The construction applies to all periodic readouts, including the
ones in the [signed determinant argument](physics-orbit-determinants.md).
That argument must still identify the scalar series from its marked
blocks. Continuing the scalar does not establish convergence of a
primitive orbit product beyond its original domain.

## Centered coefficients and a finite error bound

Begin with $c_0$ of period $Q>0$ and sum zero. For $j\ge1$ take the
partial sums $\sum_{i=1}^n c_{j-1}(i)$ and subtract their mean on
$0,\ldots,Q-1$. The [primitive](../../TDCSG/Continuation/PeriodicSeriesBasic.lean)
$c_j$ has sum zero and $c_j(n+1)-c_j(n)=c_{j-1}(n+1)$.
Writing $f_s(x)=x^{-s}$ for real $x>0$ and
$\Delta f(x)=f(x)-f(x+1)$ gives the [charts](../../TDCSG/Continuation/PeriodicSeriesCharts.lean)

$$
 -\sum_{j=1}^k c_j(0)\Delta^{j-1}f_s(1)
 +\sum_{n\ge1} c_k(n)\Delta^k f_s(n),\qquad \Re s+k>1.
$$

The boundary term has a minus sign because the first series index
is one. In `series_step` shifting an absolutely convergent sum removes
its initial term. This proves equality throughout each overlap.
In `hasDerivAt_delta` the derivative in $x$ is
$-s\Delta^k f_{s+1}(x)$. The mean value bound on $[x,x+1]$ then gives

$$
 |\Delta^k f_s(x)|\le |s(s+1)\cdots(s+k-1)|\,x^{-\Re s-k}
 \qquad (\Re s+k\ge0).
$$

On a neighbourhood of each point choose $1<p<\Re s+k$ and bound the
factorial there. A multiple of $n^{-p}$ controls the series uniformly,
giving holomorphy. At each point `entire` chooses a sufficiently deep
chart. By `entire_eq_chart` any depth valid there gives the same value.

If $|c_0(n)|\le C$, each primitive increases the bound by at most $2Q$.
For $N\ge1$ and $u=\Re s+k>1$,
[`norm_entire_sub_truncate_le`](../../TDCSG/Continuation/PeriodicSeriesTail.lean)
bounds the error after $N$ terms by

$$
 (2Q)^k C\,|s(s+1)\cdots(s+k-1)|\,N^{1-u}/(u-1).
$$

The scalar mean value theorem bounds the next power $(n+1)^{-u}$ by
the drop of $x^{1-u}/(u-1)$ from $n$ to $n+1$. These drops telescope.
This is a truncation bound for exact arithmetic. Dividing by a small
scalar factor can amplify errors.

## Two bases and the pole

For $b=2,3$ use `sieve` to form $c_0(n)=a(n)-b\,a(n/b)$ at multiples
of $b$ and $a(n)$ elsewhere. The period $Q=bq$ has sum zero.
Call the resulting entire function $H_b$ and put $D_b(s)=1-b^{1-s}$.
[Reindexing positive multiples](../../TDCSG/Continuation/PeriodicSeriesBases.lean)
gives $H_b=D_b F$ in the initial half-plane. The identity theorem
extends $D_2 H_3=D_3 H_2$ everywhere. If both denominators vanish
away from one, the exponential periods force equal positive powers
of two and three, impossible by divisibility. Hence `quotient` uses
$H_2/D_2$ wherever possible and $H_3/D_3$ elsewhere off one.

At one, [`tendsto_sums_one`](../../TDCSG/Continuation/PeriodicSeriesPole.lean)
uses finite summation by parts. The last term $c_1(N)/(N+1)$ tends
to zero. For the sifted sequence the sum through $bN$ is exactly
$\sum_{N<n\le bN}a(n)/n$. Its centered part tends to zero by the same
result. For the constant part `Real.tendsto_harmonic_sub_log` gives
the limit $\mu\log b$. Thus $H_b(1)=\mu\log b$, while $D_b'(1)=\log b$.
Dividing $H_2$ by the analytic divided difference of $D_2$ gives
`cleared` near one. Use `extension` for the continued function, since
it uses the centered chart at a removable point.

## The path test and controls

In [`mem_domain_iff`](../../TDCSG/Continuation/PeriodicSeriesPath.lean)
the analytic section of `extension` gives the lift on each admissible
path. Conversely, cut any proposed lift at a visit to one and multiply
by the lift of $s-1$. Uniqueness identifies the product germ there with
`cleared`. Its marked value must be zero, forcing $\mu=0$.
`wordTransport_iff` gives the exact endpoint condition for any
[universal word chart](holonomy-word-atlas.md).

The [examples](../../TDCSG/Continuation/PeriodicSeriesExamples.lean)
check the following consequences.

1. At $s=-d$, $d\ge0$ integral, the boundary sum through $d+1$ suffices.
   Use depth $d+2$ for strict convergence, then eliminate both the
   series and the last boundary term by the zero rising factorial.
2. The nonprincipal character modulo three gives $1/3$ at zero.
   Binary sifting of the constant sequence gives the alternating
   value $1/4$ at $-1$, hence $F(-1)=-1/12$ for constant coefficients one.
3. Reading $-1$ at multiples of three and $+1$ elsewhere gives a real
   zero at $\log 2/\log 3\in(1/2,1)$. The value at nine differs from
   the square of the value at three. This is a control for general
   periodic readouts, outside the character class.

Build the construction and the separate [comparison](../../TDCSG/Continuation/PeriodicSeriesComparison.lean)
with Mathlib's `ZMod.LFunction` using

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG.Continuation.PeriodicSeries TDCSG.Continuation.PeriodicSeriesComparison
```

The comparison proves agreement for every finite residue readout on
$\mathbb C\setminus\{1\}$. Only that downstream module imports the
L-function construction for comparison.

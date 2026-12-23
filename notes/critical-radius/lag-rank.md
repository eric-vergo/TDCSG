# Monomial rank tests on physical switch orbits

Authors Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix an order $n$, an equal radius $r$, and a dimension $C+1$.
At each point $x$ of the plane use a copy of $\mathbb C^{C+1}$ with
the coordinate vector $v(x)=(1,x,\ldots,x^C)$. The matrix for
translation by $d$ has entries
$$
(U_d)_{ki}=\begin{cases}
\binom{k}{i}d^{k-i} & i\le k,\\
0 & i>k.
\end{cases}
$$
The binomial theorem gives $U_d v(y)=v(y+d)$. In particular
$U_{-x}v(y)=v(y-x)$, so a sample of pairs can be expressed using
the first point of each pair as the origin.
[Lean translation identity](../../TDCSG/CriticalRadius/LagRank.lean)

## Sampling a single orbit

For a single seed $p$, sample $C+1$ points $y_0,\ldots,y_C$ from its
orbit and use the rows $v(y_i-p)$. The determinant is
$\prod_{i<k}(y_k-y_i)$ by the Vandermonde formula. Thus some sample
gives an invertible matrix exactly when the orbit contains at least
$C+1$ points. The orbit of $p$ is infinite exactly when this holds
for every $C$, with $p$ fixed throughout. This criterion applies to
all $n,r,p$.
[Lean orbit criterion](../../TDCSG/CriticalRadius/LagRank.lean)

The [orbit cut tensor](../orbit-tensors.md) encodes the generator edges
of a finite window. Its cut rank measures how many independent
crossing bits the selected edges carry. The monomial vectors give a
second pointwise construction, with rank detecting the number of
distinct positions or distinct displacements represented by the rows.

## Sampling physical displacements along a walk

For an arbitrary sequence $t_i$ of complex points, fix a lag $j$ and
take any sample $s_0,\ldots,s_C$ of starting indices. Give row $i$
the vector $U_{-t_{s_i}}v(t_{s_i+j})$. Its Vandermonde parameter is
$t_{s_i+j}-t_{s_i}$. A sample has nonzero determinant exactly when
its $C+1$ displacements are distinct. All samples at lag $j$ have
zero determinant exactly when that lag has at most $C$ distinct
displacements.
[Lean lag criterion](../../TDCSG/CriticalRadius/LagRank.lean)

For a switch walk, use its physical evaluations $y_i=c_i+p-a_i$,
where $p$ is the phase, $a_i$ are the pulled-back centres, and $c_i$
are the physical disk centres. Activity at radius $r$ and the switch
equation put $y_{i+1}$ in the orbit of $y_i$, so every $y_i$ belongs
to the orbit of $y_0$. For a walk normalized by $a_0=c_0$, this orbit is
the orbit of $p$. The ranges of $(a_i)$ and $(y_i)$ are finite
or infinite together. Each can be reconstructed from the other with
the phase $p$ and the labels $c_i$, which take only two values.
[Physical evaluations in Lean](../../TDCSG/CriticalRadius/LagRank.lean)

The predicate `HasBoundedLagWalk n r` holds exactly when there is
one infinite-range switch walk and one dimension $C+1$ in which
every lag has only singular samples on its physical evaluations.
At nonzero order the same existence criterion holds if rank deficiency
is required on a set of lags of positive upper density. The
[lag displacement theorem](lag-walks.md) upgrades the positive
upper density bound to a uniform bound on the same walk, possibly
with a larger constant.

At a hypothetical transcendental critical radius, every infinite-range
switch walk has a full-rank sample for a density-one set of lags
in each fixed dimension. Explicitly, for any positive integer $K$,
all sufficiently long intervals $\{0,\ldots,N\}$ contain fewer than
$(N+1)/K$ lags at which all samples are singular. Otherwise the walk
would witness `HasBoundedLagWalk n (criticalRadius n)` and force
algebraicity. To obtain algebraicity by this route, one would need
to establish the fixed-dimension rank deficiency condition for an
infinite-range walk at the critical radius.
[Lean density consequence](../../TDCSG/CriticalRadius/LagRank.lean) ·
[Algebraicity from bounded lag walks](../../TDCSG/CriticalRadius/LagWalk.lean)

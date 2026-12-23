# Referee report on degree balance

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [degree construction](../../TDCSG/Continuation/DegreeBalance.lean)
and [arithmetic synthesis](../../TDCSG/Continuation/SeparationSynthesis.lean)
passed review. Fixing a ratio allows arbitrarily many simultaneous
ties. A numerical degree ceiling bounds their number. The equal-degree
example at levels 105 and 104 has **exactly one** interior tie.

## Quantifiers and controls

Write $P_N(r)=\sum_{j\ge1,\ \gcd(j,N)=1}r^j$ for the principal reading at
level $N$ and real weight $0<r<1$.

- The residue count concerns unrestricted affine words with orders
  greater than one. At lcm level $N>1$, the counts are precisely the
  divisors of $N/\Phi_N(1)$. At one rational weight in $(0,1)$ the
  principal reading permits every positive count supported on the primes
  of $N$. Supplying the degree recovers $N$. Requiring orders at least
  three would break the fixed-level statement. At level eight, $(2,8)$
  has count one. If both orders exceed two, they are divisible by four,
  giving count at least two.
- In `contrast_ratio`, $X\varphi(N)=Y\varphi(M)$ gives first-to-second
  degree ratio $Y/X$. Both counts must be positive, and the count
  on the side failing the golden test must be coprime to five. The
  levels and weights are chosen together. Golden words may depend
  on the placement bound. Sufficiently deep refinement preserves the
  two base levels’ finite tests and strict sample signs. As $r$ increases
  to one, $(1-r)P_N(r)\to\varphi(N)/N$, so unequal densities
  determine the comparison near one.
- In a fresh Lean check I used `refines_family` with two unit scales
  inside `unbounded_with`. For every $D,k$, bases 35 and 88 with cutoff
  25 admit equal degree above $D$, opposite golden tests, at least $k$
  distinct ties above $0.99$ and no rational interior tie.
  I also checked counts five and two with degree ratio $3/2$ and six
  ties above $0.999$.

## Numerical bounds

The [review script](../../scripts/reviews/DegreeBoundReview.lean) proves
`level_dvd_factorial`, `level_le_two_mul_sq` and `ties_of_bounded_degree`.
For $0<n$ with $\varphi(n)\le D$, every prime power dividing $n$ is at
most $2D$, so $n\mid(2D)!$. Multiplying $p\le(p-1)^2$ over odd prime
divisors and treating two separately gives $n\le2\varphi(n)^2$ via
Euler's product. Thus two inequivalent character rows at positive
levels with degrees at most $D$ have fewer than $4D^2$ distinct ties.
The optimal dependence on $D$ remains open. A next test is to count
principal ties for all pairs of degree-48 levels with distinct prime supports.

## One tie at equal degrees

Put $A_n(X)=\sum_{0\le i<n,\ \gcd(i+1,n)=1}X^i$ and
$P=A_{105}(1-X^{104})-A_{104}(1-X^{105})$.
The [period identity](../../TDCSG/Continuation/ExceptionalReadingBasic.lean)
gives $rP(r)=(1-r^{105})(1-r^{104})(P_{105}(r)-P_{104}(r))$.
For $Q(t)=(1+t)^{208}P(1/(1+t))$, the first period contributes
$$
\sum_{\substack{0\le i<n\\\gcd(i+1,n)=1}}
\left[\binom{208-i}{j}-\binom{n-1-i}{j}\right]
$$
to $[t^j]Q$ with $n=105$. Subtract the same expression with $n=104$.
This follows by expanding $(1+t)^{208-i}-(1+t)^{n-1-i}$.

Lean checks these integer signs in `transformed_signs`. They vanish
at 0 and 208, are negative at 1–31 and positive at 32–207.
Descartes' rule gives at most one positive root counting multiplicity.
The substitution maps the positive half-line bijectively onto $(0,1)$
with nonzero derivative. [Exact signs](../../TDCSG/Continuation/DegreeBalanceExample.lean)
at $4/5$ and $17/20$ give existence. Hence that tie is unique and simple.
The polynomial identification and uniqueness argument here are written.
For 105 and **22**, the [Lean certificate](../../scripts/reviews/PrimeReadingsReview.lean)
proves exactly two distinct ties, in $(0.88,0.89)$ and $(0.97,0.98)$.

## Replay

With the public continuation and cross-topic script imports built,
these checks passed. The printed axioms are subsets of `propext`,
`Classical.choice` and `Quot.sound`. This review covers arithmetic.
Pin geometry and full integration have separate checks.

~~~sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Continuation.DegreeBalance TDCSG.Continuation.SeparationSynthesis
for f in TDCSG/Continuation/{DegreeBalance,SeparationSynthesis}*.lean \
         scripts/*/{ExceptionalReading,PrimeReadingsReview,SeparationSynthesis,DegreeBalance,DegreeBoundReview}.lean
do
  lake env lean "$f" || exit
done
~~~

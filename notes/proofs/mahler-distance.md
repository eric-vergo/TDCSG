# Whole-row distance for Mahler sampling

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $b=a^h$, with $a\ge 2$ and $h>0$, and let $K$ be a
coefficient field embedded in $\mathbb C$. A finite menu $M$ consists
of pairs $(s,d)$ of nonnegative starts and positive strides. Assume the
good-stride condition of the relative field theorem for every reduced
stride $d/\gcd(h,d)$. At degree cap $D\ge1$, each row is one tuple of
$(h/\gcd(h,d))(D-\lfloor D/a\rfloor)$ complex samples. The inputs are
polynomials in $K[X]$ of degree at most $D$ and zero constant term. The
message is the vector of sums along $m,mb,mb^2,\ldots$, indexed by
positive $m$ with $b\nmid m$. The sample grouping formula makes the
record a function of this vector. [Relative field theorem](mahler-field.md) ·
[Row and message definitions](../../TDCSG/Continuation/MahlerDistance.lean)

## Distance and recovery

Write $C(T)$ for the size of the relative conjugacy closure of the
phases occurring in $T\subseteq M$. The exact minimum Hamming distance
between records of distinct total vectors is
$$
d_{\min}=|M|-\max\{\,|T|\mid T\subseteq M,\ C(T)<h,\ a^{C(T)}\le D\,\}.
$$
The empty subset qualifies since $C(\varnothing)=0$. If two records
with distinct vectors agree on $T$, the relative field theorem
forces the two displayed inequalities on $T$. This bounds the
agreement count. Conversely, a maximizing $T$ has an integral
obstruction obtained by lifting the polynomial over the relative
phase closure. Its degree is $a^{C(T)}$, its top chain total is one,
and all its samples on $T$ vanish, even on the full two-sided
progressions. Pair it with zero to attain the bound. The minimum can
be zero when distinct vectors share every observed row.
[Lower bound and attainment](../../TDCSG/Continuation/MahlerDistance.lean)

For known erasures keep the survivor menu $T$. Its rows determine
the totals exactly when $C(T)\ge h$ or $D<a^{C(T)}$.
Lean checks the fixed survivor criterion in `erasure_iff` and the
universal deletion bound in `erasure_budget_iff`. Together they say that
every pattern of at most $e$ known erasures is correctable exactly
when $e<d_{\min}$. With arbitrary unknown row replacements, the exact
universal condition is $2e<d_{\min}$, checked in `corruption_iff`.
The triangle inequality gives uniqueness below this bound. For two
records at distance $d\le e+f$,
choose $\min(e,d)$ of their differing rows where the receiver takes
the second record's tuple and use the first record everywhere else.
The same received record is within the respective budgets $e,f$.
Applying this construction to the integral witness and zero gives a
sharp ambiguity. The distance argument follows the classical coding
criterion. [Erasure and corruption theorems](../../TDCSG/Continuation/MahlerDistance.lean) ·
[R. W. Hamming, *Error Detecting and Error Correcting Codes*, §5](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x)

## Six primitive rows at base 512

For $a=2,\ h=9$ and $K=\mathbb Q(\zeta_3)$, take stride nine and
starts $1,2,4,5,7,8$. The six primitive phases fall into the triples
$\{1,4,7\}$ and $\{2,5,8\}$. Their minimal polynomials are the two
cubics $X^3-\zeta_3$ and $X^3-\zeta_3^2$, where
$\zeta_3=\zeta_9^3$ for the first observed phase $\zeta_9$.
Consequently a nonempty subset from one triple contributes three to
$C(T)$, and a subset meeting both contributes six. At cap seven the
largest blind subset is empty. At cap eight the largest blind subsets
are the full triples. Both records have four samples per row.

| Degree cap | Distance in rows | Arbitrary row replacements correctable |
|---:|---:|---:|
| 7 | 6 | 2 |
| 8 | 3 | 1 |

At degree eight, losing the rows at $2,5,8$ leaves only one phase
class and gives an ambiguity. Losing $5,7,8$ keeps $1,2,4$ and
recovers the totals at the same cost of three erasures. With unknown
row replacements the checks exhibit a received record at distance at
most one from one input and at most two from another with different
totals. [Phase and distance calculation](../../TDCSG/Continuation/MahlerDistance512.lean) ·
[Downstream checks](../../scripts/continuation/MahlerDistance.lean)

What if both kinds of loss occur? Allow $g$ known deletions. Give
two candidate explanations budgets of $e$ and $f$ replacements on
the surviving rows. They must agree on the totals for every received
record exactly when $g+e+f<d_{\min}$. Deleting rows can remove at most
$g$ disagreements, and deleting differing rows first attains this
reduction up to the distance. Thus one deletion and one unknown
replacement are correctable at cap seven and can give ambiguity at
cap eight. See [the independent Lean tests](../../scripts/reviews/MenuReview.lean),
`MenuReview.Rows.mixed_iff` and `one_of_each`.

The theorems concern the exact chain-total vector and treat a complete
row tuple as one coordinate. Distance in individual samples, stability
under small numerical perturbations, and recovery of the analytic
function are separate questions.

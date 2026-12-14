# Finite support needed for superposed codewords

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A qubit protected against every tenfold disk word needs **at least six
sites** when the radius is at least two and the sites lie in the closed
union. Five sites would give equality in a trace estimate. Equality
would force the code to contain every site state.

## The permutation model

Let a group $G$ permute a set $X$. One register has orthonormal basis
$\{e_x:x\in X\}$, with counting measure. An error sends $e_x$ to
$e_{gx}$ for one unknown $g\in G$. There are no erasures, extra phases
or restrictions on the word length. List $k$ distinct sites
$f_1,\ldots,f_k$ and take $d$ orthonormal logical columns of a complex
$k\times d$ matrix $C$. A column represents $\sum_i C_{ia}e_{f_i}$.
The columns may overlap, and zero rows are allowed. The lists of sites
before and after an error need not agree.

Write $H_q$ for the subgroup fixing $f_q$. An orbit under this subgroup
is called a suborbit. Assume that for every $i\ne q$, at least $n$
distinct sites occur among $h f_i$ as $h$ ranges over $H_q$. Count
all images, including those outside the listed sites.

**Theorem.** If $d,n\ge2$ and the code satisfies the exact
Knill–Laflamme equations for all errors in $G$, then
$$
n d(d-1)<k(k-1).
$$
[Definitions](../../TDCSG/Walls/SuborbitBasic.lean) ·
[KL.support_bound](../../TDCSG/Walls/Suborbit.lean)

Indeed let $K(g)_{ij}=[g f_j=f_i]$, where brackets denote the indicator.
For any errors $g,h$, the $(a,b)$ entry of $C^*K(g^{-1}h)C$ equals
$$
\sum_{i,j\,:\,g f_i=h f_j}\overline{C_{ia}}C_{jb}.
$$
This counts collisions at any output site. The equations require these
entries to vanish for $a\ne b$ and to have one common value for all
$a=b$. Since the relative errors range over the whole group, this is
equivalent to requiring $C^*K(g)C$ to be scalar for each $g$, as checked
in [kl_iff_pairs](../../TDCSG/Walls/Suborbit.lean). The theorem tests
these necessary equations for preserving all logical matrix entries.
It does not construct a decoder or assume a particular reference state.

## Exact averaging with finitely many permutations

Fix $q$ and write $u_B$ for the indicator vector of a subset $B$ of
the listed indices. Let $e_q$ now denote the $q$th coordinate vector
in $\mathbb C^k$. The [averaging lemma](../../TDCSG/Walls/SuborbitAverage.lean)
puts the matrix
$$
M_q=e_qe_q^*+\sum_B w_B u_Bu_B^*
$$
in the complex linear span of the $K(g)$. For each finite $H_q$ orbit
$O$ meeting the list other than $\{f_q\}$, take
$B=\{i:f_i\in O\}$ and $w_B=1/|O|$. The denominator counts the entire
orbit. All other weights are zero. Thus $\sum_{B\ni i} w_B$ is zero
at $q$ and at most $1/n$ elsewhere.

The [finite average construction](walls-suborbit-average.md) uses the
joint orbit of the listed sites with finite orbit. Its uniform measure
averages each of those columns exactly. A common left factor moves
every remaining image off the list by the finite coset covering lemma.

## Trace and equality

Scalar compression is linear, so $C^*M_q C=\alpha_q I_d$. Set
$s_q=\|C^* e_q\|^2$. Its sum over $q$ is $d$ by orthonormality.
The singleton term is a positive operator with largest eigenvalue
$s_q$, and every other block is positive. Thus $\alpha_q\ge s_q$.
Taking the trace after subtracting the singleton term gives
$$
(d-1)s_q
\le d\alpha_q-s_q
=\sum_B w_B\|C^*u_B\|^2
\le\sum_B w_B\|u_B\|^2
=\sum_i\sum_{B\ni i}w_B
\le\frac{k-1}{n}.
$$
Summing over $q$ yields $n d(d-1)\le k(k-1)$.

Suppose equality holds. Then all the inequalities are equalities
for every $q$. Put $R=I_k-CC^*$, the projection onto the orthogonal
complement of the code. For each block of positive weight,
$\|R u_B\|^2=\|u_B\|^2-\|C^*u_B\|^2=0$. The diagonal bounds are also
equalities, so
$$
\sum_B w_B u_B=\frac1n(\mathbf 1-e_q).
$$
Thus $R$ kills every $\mathbf 1-e_q$. Each column of $R$ therefore
equals the sum of all its columns. Since $k>1$, that sum vanishes,
so $R=0$. This gives $d=k$, impossible for $n>1$ and $d>1$.
The [trace proof](../../TDCSG/Walls/SuborbitTrace.lean) uses only
nonnegative weights and the diagonal bounds. It allows the blocks to
overlap.

## A code that passes both hypotheses

Take six sites split into two triples. Allow all permutations that
preserve the two triples separately. The two normalized indicators of
the triples are orthogonal and fixed by every error, so all relative
overlaps form the identity matrix. Fixing one site still permits two
images of each other site, using a transposition within its triple.
Thus $d=n=2$ and $k=6$ give a concrete instance of the group theorem.
The disk action has additional geometric constraints.

## Consequences for the disk action

[Conjugated turns](walls-phase-ten.md) give the required $n$ images
by powers of one stabilizer element for each ordered pair. The
[disk corollaries](../../TDCSG/Walls/Suborbit.lean) apply throughout
the closed union for admissible equal orders strictly above the
universal infinitude threshold, and at the exact endpoints for five,
seven and ten. At ten they also apply from $U_{10}$ provided **all**
listed sites are active. The point-code obstruction only needs one
active site. The [annulus corollaries](../../TDCSG/Walls/SpinKLAnnulus.lean)
apply throughout the closed union for $r\ge2$ whenever density is
attained at two. They apply to active supports at eight and twelve
for $r>U_n$.

| Order | Necessary inequality for $d=2$ | Minimum allowed by this test |
| --- | --- | --- |
| 5 | $k(k-1)>10$ | 4 |
| 7 | $k(k-1)>14$ | 5 |
| 8 | $k(k-1)>16$ | 5 |
| 10 | $k(k-1)>20$ | 6 |
| 12 | $k(k-1)>24$ | 6 |

The table gives necessary bounds on finite support. If every off-site
suborbit is infinite, the averaging proof gives $M_q=e_qe_q^*$, which
excludes every finite support at dimension at least two. The same
infinite-suborbit hypothesis also excludes arbitrary square-summable
codes. For admissible equal orders it holds throughout the closed
union at $r\ge100(\lceil4(T+10)\rceil+1)$, where $T$ is the universal
infinitude radius. The tenfold bound is $r\ge40$. At ten the existence
of a superposed code for $2\le r<40$ remains open.
[General infinite suborbits](walls-pair-general.md) ·
[Permutation equations](walls-permutation-kl.md)

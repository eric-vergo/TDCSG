# Rank-one cuts and sparse spectral tests on a prime polygon

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix an odd prime $p$ and $\zeta=e^{2\pi i/p}$. A law $w$ on $\mathbb Z/p$
has real nonnegative weights of sum one. Put
$$
 F_k=\sum_j w_j\zeta^{-jk},\qquad H_{ij}=F_{i-j}.
$$
The two indices of this tensor are Fourier modes. A cut keeps columns
in $S$ and rows in $S^c$. This differs from splitting a shared orbit bit
or a permutation wire. No disk path, rim convention or return order enters.

**Classification.** Two laws give the same corresponding principal minors
precisely in the following cases.

1. They differ by translation and possibly reflection.
2. After independent unit changes of index and translations, and allowing
   reflection, both have the same bands
   $F_0=1$, $F_k=cb^k$ for $1\le k<p$, with $c\ne0$, $|b|=1$ and
   $cb^p=\bar c$. Keep only nonnegative inverse transforms.

**Finite data.** Choose the square roots of $2p-1$ distinct rational primes
other than $p$ as intensities. Even for arbitrary real laws, either of the
following tests is equivalent to the classification.

* The values of $\det(I+\rho)$ agree at every chosen intensity.
* At each intensity the two coherent mixtures share some nonzero eigenvalue.
  It can vary from one reading to the next.

Here $\rho$ is the finite compression of the optical state specified below.
When at least two prime sites are occupied, the second test also covers
an unknown planar competitor with at most $q$ sites and algebraic
coordinates, using $p+q-1+(q-1)^2$ intensities. For $q\ge2$, almost
every tuple of $p+3q-4$ readings works for arbitrary real coordinates.
All results concern exact equalities.

**Proof status.** Lean proves the rank-one classification, its forward
spectral consequence, irreducibility of the generating determinant, and
two steps of the inverse without a cut. The rest of the classification,
optical reduction and sampling results below are written proofs. The
explicit finite tests use Lindemann–Weierstrass. The pinned Mathlib
checkout contains only its analytical part.

## From any rank-one cut to a progression

The [cut lemmas](../../TDCSG/Physics/PrimeTensorCut.lean) use the actual
matrix rank over a field. Let $r(S)=\operatorname{rank}H[S^c,S]$.
For arbitrary $H$ let $W(S)$ consist of vectors $v$ supported in $S$
whose image $Hv$ is supported there too. Restriction identifies this
subspace with the kernel of the cross block. Thus
$r(S)=|S|-\dim W(S)$. Intersections of these spaces correspond to
intersections of sets, and their sum is contained in the space for the
union. The dimension formula gives
$$
 r(S\cap T)+r(S\cup T)\le r(S)+r(T).
$$
For Hermitian $H$ the complementary rank agrees. See
[Oum, §2](https://arxiv.org/abs/2011.03205) for cut rank in graph theory.

A cut will mean rank one with at least two indices on each side.
A cut forces at least one nonzero off-diagonal band. Adding its index
generates all sites, so every nonempty proper subset has positive rank.
Choose a smallest cut side $S$. Translate it by the difference of two
of its elements to $T$. They meet, differ because a nonzero translation
generates the group, and have proper union since $2|S|\le p$.
Submodularity on $S,T$ and on $S,T^c$ forces $S\cap T$ and $S\setminus T$
to have rank one. Both have size less than $|S|$, so both are singletons.
Translating gives a pair $\{0,a\}$.
This is [pair_of_cut](../../TDCSG/Physics/PrimeTensorPair.lean).

The two columns on the remaining rows are $F_i$ and $F_{i-a}$.
Reflection $i\mapsto a-i$ swaps them up to conjugation. Thus neither
vanishes identically, and proportionality gives $F_i=bF_{i-a}$ with
$|b|=1$. Applying this in the order $a,2a,\ldots,(p-1)a$ gives
$F_{ka}=cb^k$, where $c=F_a/b\ne0$. The last term equals
$\overline{F_a}$, yielding $cb^p=\bar c$. Conversely the same recurrence
gives a cut at $\{0,a\}$ for $p\ge5$.

Order the indices by the least representatives of $i/a$ and divide out
the diagonal phases $b^{[i/a]}$. The lower and upper triangles are now
constant $c$ and $\bar c$. Thus every principal minor depends only on
its size. Arbitrary common row and column weights preserve equality of
characteristic polynomials for fixed $c$ and diagonal, by expansion in
principal minors. See [cut_iff and weighted_charpoly_eq](../../TDCSG/Physics/PrimeTensor.lean)
and the [pentagon construction](physics-blind-spectrum.md).
The three-site order admits no nontrivial cut.

For two matrices with cuts, the minors of sizes two and three are
$1-|c|^2$ and $1-3|c|^2+2|c|^2\Re c$. They fix $c$ up to conjugation.
Reflection aligns $c$ and the two phases then differ by a $p$th root of
unity, exactly a translation in the appropriate order. For real $c$ the
inverse transform is constant off one distinguished index. Otherwise,
in the displayed order,
$$
 p w_j=1-c+\frac{c-\bar c}{1-b\zeta^j}.
$$
All masses are distinct. Unit relabelings therefore give exactly
$(p-1)/2$ dihedral classes within the fiber. In particular two missing
sites rule out the nonreal ambiguity, whereas a single missing site
can occur by scaling any such law about the uniform law until the
smallest weight vanishes.

## The inverse without a cut

Here is a direct proof in the spirit of
[Loewy's theorem as summarized by Chatterjee, Ghosh, Gurjar and Raj](https://arxiv.org/abs/2410.01961).
We pivot on the original sparse matrix and differentiate the resulting
cofactor identity at a scalar diagonal. This avoids transporting cuts
through inversion.

Suppose $H,H'$ have equal corresponding principal minors and $H$ has
no cut. The two-site minors identify the uniform case and otherwise
a common nonzero band. Reindex both by the same unit to put that band
at one. For a diagonal $X$ of independent variables let
$D=\det(X+H)$ and $g=\operatorname{adj}(X+H)_{10}$. Principal minors
determine $D$. The two-index Jacobi identity gives
$$
 gg^*=(\partial_1 D)(\partial_0 D)-D\partial_1\partial_0 D,
$$
where the star conjugates coefficients only. Indeed differentiating
$\log D$ twice gives minus the product of the opposite inverse entries.
This identity holds in the rational function field.

Pivot the cofactor on $H_{10}$. Its top coefficient is $-H_{10}$ and
after division it is $\det(X_{\rm rest}+A)$ with
$$
 A_{kl}=H_{kl}-H_{k0}H_{1l}/H_{10},\qquad k,l\notin\{0,1\}.
$$
The directed graph $k\to l$ for nonzero $A_{kl}$ is strongly connected.
Otherwise a nonempty proper set of remaining rows has no outgoing edge.
Adjoining row one and leaving zero opposite yields a cross block equal
to the outer product $H_{k0}H_{1l}/H_{10}$. This contradicts the cut
hypothesis. For $p\ge5$, [pivot_outgoing](../../TDCSG/Physics/PrimeTensorInverse.lean)
uses the equivalent absence of a geometric progression. At $p=3$ the
remaining graph has just one vertex, so connectivity is automatic.

For clarity, a strongly connected matrix $A$ makes
$\det(X+A)$ irreducible over $\mathbb C$. Compare
[Al Ahmadieh on fibers of the principal minor map](https://doi.org/10.1016/j.jalgebra.2025.07.030).
Multiaffinity partitions the variables of any putative factorization.
Across two factors the mixed logarithmic derivative is zero, so the
product of the opposite inverse entries vanishes. Each entry is
nonzero as a rational function. Expand $(I+X^{-1}A)^{-1}X^{-1}$
as a formal series in inverse variables. A shortest directed path
contributes the monomial of its vertices, with nonzero signed product
of its edges. Every shortest path on that vertex set visits the vertices
in the order of their distances from the source, so there is no second
contribution. This directed argument is written. The connected
bidirectional case formalized below would not suffice for this pivot.

Consequently $g'g'^*=gg^*$ forces $g'$ proportional to $g$ or to $g^*$
by unique factorization and equal total degree. Transpose the competitor
if necessary. At every sufficiently large real $t$, putting $X=tI$
gives $R'_{10}=uR_{10}$ for $R=(tI+H)^{-1}$ and its counterpart, with
$u$ the same proportionality constant. In fact $g'/D=u g/D$ holds
before specialization. Differentiating in $X_k$ uses
$\partial_k R_{10}=-R_{1k}R_{k0}$ and shows that
$$
 R'_{1k}R'_{k0}/R'_{10}=R_{1k}R_{k0}/R_{10}.
$$
First and second logarithmic derivatives of $D$ also recover the diagonal
and all opposite-entry products of $R$.

These resolvents are dense for generic $t$. The eigenvalues of $H$ are
$p w_j$. Each nonzero displacement gives a rational function whose
residue at a pole is a nonzero multiple of a sum of $p$th roots over
a mass level set. No nonempty proper subset sums to zero by the
cyclotomic polynomial, and the law is nonuniform. Avoid finitely many
zeros for both matrices. Writing $v_k=R'_{k0}/R_{k0}$, we have
$v_k v_{-k}=1$, $v_0=1$ and $v_k v_{1-k}=v_1$. Thus
$v_{k+1}=v_1v_k$ and $v_1^p=1$. Lean proves this algebraic implication
in [character_of_pivot](../../TDCSG/Physics/PrimeTensorInverse.lean).
The character gives diagonal conjugacy, which survives inversion and
subtraction of $tI$. Fourier inversion gives the desired translation.

## A scalar determinant and one moving eigenvalue

At intensity $\lambda>0$ use coherent amplitudes
$\sqrt\lambda\,\zeta^{-j}$ with weights $w_j$. The normalized number
coordinates of a state at $z$ are
$e^{-\lambda|z|^2/2}(\sqrt\lambda z)^m/\sqrt{m!}$.
Grouping by $m\bmod p$ gives the compression
$\rho=D^{1/2}H D^{1/2}$, where
$$
 d_j=e^{-\lambda}\sum_{m\equiv j\pmod p}\frac{\lambda^m}{m!},
 \qquad X_k=\sum_j d_j\zeta^{jk}=e^{\lambda(\zeta^k-1)}.
$$
Every $d_j>0$ and $X_0=1$. For $1\le k<p$ the exponents
$\zeta^k-1$ are rationally independent. A relation yields a polynomial
of degree at most $p-1$ divisible by the cyclotomic polynomial and
vanishing at one. Thus the other $X_k$ serve as independent formal
coordinates on $\sum d_j=1$.

Write $P_H(u)=\det(I-H\operatorname{diag}(u))$.
Its coefficients are signed principal minors. For the determinant test
the restriction $P_H(-d)$ to the hyperplane already determines them.
Indeed in a difference of two such polynomials the constant terms cancel.
On each coordinate face supported on $S$ the lower terms cancel by
induction, leaving just the coefficient for $S$ times $\prod_{i\in S}d_i$,
which is nonzero at the uniform point of that face unless its coefficient
vanishes. This test uses one scalar per intensity. It makes no claim that
one copy of the state suffices to measure that scalar.

For the eigenvalue test we need irreducibility. Lean proves
[multiaffine, irreducible_generator and irreducible_circ](../../TDCSG/Physics/PrimeTensorPolynomial.lean).
A nonconstant factorization partitions the variables by additivity of
degree in each. Across factors the evaluations at $0,e_i,e_j,e_i+e_j$
must obey $P(0)P(e_i+e_j)=P(e_i)P(e_j)$. The difference is
$-H_{ij}H_{ji}$. Thus connected bidirectional support suffices over
any field on at least two sites. One nonzero band gives this for the
prime Hermitian circulant.

The degree of $P_H$ is $r=\operatorname{rank}H$ since $H$ is positive
semidefinite and some $r$ Gram vectors are independent. Homogenize to
$C_H(z,d)=z^rP_H(d/z)$, the characteristic polynomial after deleting
the forced zero roots. When the law is nonuniform this remains irreducible
since $z$ does not divide it. Change coordinates linearly to $X$ and set
$X_0=1$. Homogeneity preserves irreducibility under this dehomogenization
because $X_0$ does not divide the monic polynomial. Gauss's lemma gives
irreducibility over the field of rational functions in the free $X_k$.
For the uniform law the factors instead are $z-d_j$. None can equal the
monic polynomial of a nonuniform law, whose only degree-one possibility
is $z-1$.

A shared nonzero eigenvalue makes the resultant in $z$ of the two reduced
polynomials vanish. If it vanishes formally, irreducibility gives equality
unless both laws are uniform, when equality also holds. Rehomogenizing
recovers equal principal minors. Conversely the classification gives
equal spectra for every diagonal weight and hence both tests.

## Why fixed algebraic readings suffice for arbitrary real weights

Let $L$ be the field generated by the two lists of weights over
$\overline{\mathbb Q}$. Its transcendence degree is at most $2p-2$
because both lists sum to one. More generally consider a nonzero
polynomial in $d$ variables over a field of transcendence degree at most
$h$ over $\overline{\mathbb Q}$. It cannot vanish on $h+1$ blocks of
$d$ numbers which together are algebraically independent over
$\overline{\mathbb Q}$. Each vanishing would allow at most $d-1$ new
transcendental generators, giving
$h+(h+1)(d-1)<(h+1)d$. The argument applies to Laurent polynomials at
nonzero coordinates by clearing monomials.

Put $K=\mathbb Q(\zeta)$ and $\lambda_i=\sqrt{\ell_i}$ for distinct
rational primes $\ell_i\ne p$. Each new root is outside the field
generated by $K$ and the earlier roots. Indeed the rational square
classes of the $\ell_i$ are independent by prime factorization, and
the multiquadratic field has as its quadratic subfields exactly the
square roots of nonempty products, by the independent sign changes.
For an elementary induction, if the next root were in the earlier
field its line would be a common eigenspace for all sign changes,
hence spanned by one earlier squarefree product, impossible. The
intersection with the cyclic cyclotomic extension $K$ has exponent
at most two. Its only possible nontrivial value is the unique quadratic
subfield of $K$, ramified at $p$, whereas none of the products has
discriminant divisible by $p$. Here total ramification in $K$ follows
from the Eisenstein polynomial of $\zeta-1$. The intersection is trivial,
so the sign changes remain independent over $K$. In particular the
roots are linearly independent over $K$.

All numbers $\lambda_i(\zeta^k-1)$, $1\le k<p$, are therefore rationally
independent and algebraic. By
[Lindemann–Weierstrass](https://encyclopediaofmath.org/wiki/Lindemann_theorem)
their exponentials are jointly algebraically independent. Take $h=2p-2$,
$d=p-1$ and use either the determinant difference or the resultant.
This proves the fixed tests, simultaneously for all real laws. For
algebraic weights use $h=0$, so any one positive algebraic intensity
suffices. If the two laws together have at most $m$ occupied sites
counting both supports separately, $m-1$ of the fixed intensities
suffice. These are upper bounds. The proof gives no numerical tolerance.

## Unknown planar competitor

Suppose at least two sites of the prime law are occupied. Compare it
with a positive law on at most $q$ distinct planar points $z_i$ in the
same calibration. Its Gram entries are
$$
 \sqrt{w_i w_j}\,e^{\lambda b_{ij}},\qquad
 b_{ij}=\bar z_i z_j-(|z_i|^2+|z_j|^2)/2.
$$
The occupied Gram matrix is positive definite at positive intensity by
the first several number coordinates and the Vandermonde determinant.
Translation conjugates by diagonal phases. Rotation has no effect and
reflection transposes. Assume the coordinates can be made algebraic by
these motions. The weights remain arbitrary real numbers.

**Finite test.** If the two mixtures share a nonzero eigenvalue at each
of $p+q-1+(q-1)^2$ square roots as above, the competitor lies on a
congruent copy of the prime polygon and the classification applies.

Translate one competing atom to zero. Along with the $p-1$ prime
exponents, the exponents span a rational space $V$ of dimension
$d=p-1+m$ with $m\le(q-1)^2$. Indeed the extra generators can be taken
from the $q-1$ squared norms and the $(q-1)(q-2)$ ordered products
$\bar z_i z_j$ of distinct nonzero sites. Choose a rational basis
consisting of the prime exponents and $m$ further numbers $v_1,\ldots,v_m$.

Discard a reading $i$ if $\lambda_i V$ meets the span of **all** earlier
blocks nontrivially. At most $m$ readings are discarded. To see this, write
a witness for each discard as
$$
 (B_i+\lambda_i c_i)\,(1,v_1,\ldots,v_m)^T=0,
$$
compressing the prime coordinates into the first coordinate. Here $B_i$
has entries in $K(\lambda_1,\ldots,\lambda_{i-1})$, $c_i$ has entries
in $K$ and $c_i(1,v_1,\ldots,v_m)^T\ne0$. The previous witness rows
annihilate this column, so $c_i$ increases their rank. A square minor
witnessing that increase becomes a linear polynomial with nonzero slope
when the new row is replaced by $B_i+T c_i$. Its value at $\lambda_i$
cannot vanish since that root is outside the earlier field. All witness
rows are therefore independent, and their common nonzero kernel bounds
their number by $m$. This argument allows the unknown coordinates to
depend on the entire fixed list of intensities.

At least $p+q-1$ blocks remain. Use a lattice basis of the group generated
by the exponents, adding the half squared distance with negative sign
for an equal prime pair if needed. This does not increase the rational
span. At the retained readings all basis exponentials are jointly
algebraically independent by Lindemann–Weierstrass. The coefficients of
the resultant in the lattice variables have transcendence degree at
most $p+q-2$, since adjoining square roots of masses is algebraic.
The block argument forces a formal common factor. The following steps
explain why a formal common factor is enough even with this larger group.

### Persistence of the prime factor

Use symbols $[b]$ with $[b][c]=[b+c]$ in the group algebra over
$\mathbb C$. This is a Laurent polynomial ring since the group is finitely
generated and torsion free. The prime characteristic polynomial is
the polynomial in the independent $X_k=[\zeta^k-1]$ above. The occupied
site formula gives the same polynomial, either by Fourier basis change
or by substituting all intensities and using independence of distinct
exponentials. Extend the prime exponents to a rational basis and clear
denominators. Thus it suffices to prove persistence of irreducibility
under $X_k=Y_k^N$ for a common positive integer $N$, since adding
independent variables preserves irreducibility.

Exclude the uniform law and the equally weighted pair for now. The
monic factors over $\mathbb C(Y)$ have polynomial coefficients by
integral closure. Independent multiplications by $N$th roots of unity
permute the irreducible factors transitively, since an orbit product is
invariant and the base polynomial is irreducible. The factors have
multiplicity one by separability. If there are several, some single
coordinate generator moves one and hence all by commutativity.
Setting that coordinate to zero makes the factors identical along
each cycle. Every root is then multiple under any further specialization.
Instead set all other coordinates to one. In the occupied matrix only
one directed displacement band has been erased. For at least three
sites the matrix has positive diagonal and positive square, since
any missing arrow can pass through a third site. Perron–Frobenius
gives a simple root. For two unequal masses the matrix is rank one
or triangular with distinct diagonal, also giving a simple root.

Thus the prime polynomial divides the competitor's polynomial. Monic
division permits specialization at every positive intensity. Extra
roots would be positive although both traces are one, so the full
spectra agree. Their second traces identify all squared distances, by
independence of exponentials and positivity. Their third traces give
the sums of squared sides of every ordered triangle, from minus twice
the real parts of its exponents. The nonzero squared chords
$2-\zeta^k-\zeta^{-k}$ for $1\le k\le(p-1)/2$ are rationally independent
by the same cyclotomic argument. Every triple of distinct competing
sites therefore has the side multiset of a prime triangle. In particular
all such triangles have circumradius one.

Place three sites $a,b,c$ on the unit circle about zero. A fourth
site $d$ off that circle would have distance one from all three alternate
centers $a+b,a+c,b+c$. Thus $d=a+b+c$ by uniqueness of the circumcenter.
Then $|d-a|^2+|b-c|^2=4$, impossible for two chords of an odd polygon
since their cosines would be opposite. All sites lie on the same circle,
and their chords from a fixed site place them on its prime polygon.
Two sites need only their single chord. Equality of spectra now gives
the fixed-polygon classification.

### The linear factors

For the uniform prime law the common factor gives an eigenvalue $d_j$.
For the equal pair it gives $(1\pm[u])/2$ where $u$ is minus half the
squared separation. Multiply the symbols by a unitary character of
the group to send the selected eigenvalue to $d_0$ or $(1+[u])/2$.
Indeed prescribe the Fourier phases on the independent prime exponents
or a sign on $u$, and extend by taking roots on a lattice basis in
Smith normal form. At intensity zero the twisted competing matrix has
eigenvalue one. Complete a unit eigenvector to an orthonormal basis.
The squared Frobenius norm is the sum of the squared norms of the
images of these basis vectors. It equals one since the twist preserves
entry magnitudes. The first vector accounts for the entire sum, so
the matrix is the orthogonal projection onto its span. Its diagonal
entries are the masses, hence its phases are ratios of the eigenvector
phases. Thus twisting only conjugates the competitor at every intensity,
and the indicated eigenvalue is largest near zero by positivity and
trace one.
For a pair, further twist by every character trivial on $u$. The triangle
phase stays one, so $b_{ij}+b_{jk}+b_{ki}\in\mathbb Z u$ by character
separation on the quotient. Its imaginary part is twice signed area,
forcing collinearity.

Center the competitor at its mean and write $a=E|z|^2$. The leading
eigenvalue has derivative $-a$ at zero, squeezed between the vacuum
probability $E e^{-\lambda|z|^2}$ and the square root of the purity,
both $1-a\lambda+O(\lambda^2)$. For the uniform input
$d_0=e^{-\lambda}(1+O(\lambda^p))$. Thus $a=1$ and the vacuum
bound gives $E|z|^4\le1$, forcing unit radii. The vector of square
roots of the masses has Rayleigh quotient
$e^{-\lambda}\sum_{n\ge0}\lambda^n|Ez^n|^2/n!$, so $Ez^n=0$ for
$1\le n<p$. As $\lambda\to\infty$ the matrix tends to the diagonal
of masses and $d_0\to1/p$, so some mass is $1/p$. Rotate that atom
to one. The expectation of $|1+z+\cdots+z^{p-1}|^2$ is $p$, already
accounted for by that atom. All other sites are $p$th roots, and
Fourier inversion gives uniformity.

For the equal pair rotate the line to the real axis. The derivative
gives $u=-2a$. The target quadratic coefficient is $a^2$. In number
coordinates the normalized probe proportional to
$|0\rangle+(a\lambda/\sqrt2)|2\rangle$ gives a lower bound
$$
 \frac{E[e^{-\lambda z^2}(1+a\lambda^2 z^2/2)^2]}{1+a^2\lambda^2/2}
 =1-a\lambda+\tfrac12(Ez^4+a^2)\lambda^2+O(\lambda^3).
$$
Thus $Ez^4\le a^2$, forcing $z^2=a$ almost surely. Centering forces
equal masses with the required separation.

### A generic test without algebraicity

With no algebraicity hypothesis on coordinates, almost every tuple of
$p+3q-4$ positive intensities works simultaneously for all these
comparisons when $q\ge2$. Indeed fix support sizes and occupied prime
labels. After fixing the first competing site at zero and the second
on the positive real axis there are at most
$(p-1)+(q-1)+(2q-3)=p+3q-5$ real parameters, on open coordinate
domains. A singleton competitor cannot share a nonzero root since the
prime state has rank at least two. For each configuration the resultant
is real analytic in intensity and jointly real analytic in all variables.
If it is identically zero, independence of exponentials gives the same
formal factor and the planar proof applies. Otherwise each of its zeros
has finite multiplicity. At an incidence of several readings, apply
the implicit function theorem separately to the derivative of order
one less than each multiplicity. For that fixed multiplicity tuple the
possible readings lie locally in the image of a smooth map from the
parameter domain. Countably many charts and multiplicity tuples suffice.
These images have measure zero when the number of readings exceeds
the dimension. This is a generic existence proof, with no explicit
algebraic choices supplied in this generality. Compare the experiment
count in [Sontag's analytic identification theorem](https://arxiv.org/abs/math/0111135).

## Checks and questions

Run the [downstream client](../../scripts/physics/PrimeTensor.lean) from the project root.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.PrimeTensorInverse TDCSG.Physics.PrimeTensorPolynomial TDCSG.Physics.BlindSpectrum
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/physics/PrimeTensor.lean
```

The client checks the actual pentagon cuts $\{0,1\}$ and $\{0,3\}$,
prints axioms and tests all Hermitian lists with diagonal 12 and every
independent complex band having real and imaginary parts in
$\{-1,0,1\}$. It finds 14 of 81 lists with cuts at five sites and
20 of 729 at seven. The independent rectangle, pair and geometric
tests agree throughout. Constant absolute values fail already with
upper input list $F_1=1,F_2=i$ at five sites. For nine sites take
$F_3=i,F_6=-i$, all other off-diagonal entries one. The three-site
class $\{0,3,6\}$ gives a cut, yet no pair works. The diagonal 12
gives strict diagonal dominance in all these controls, so division
by 12 produces genuine Fourier Gram matrices of positive laws.

The next formal step is irreducibility for a strongly connected directed
pivot. A bidirectional test misses a directed cycle. For experiments,
determine the least number of deterministic readings at five sites and
look for collisions below it. The count from transcendence degree does
not address conditioning, and a phase reference or a marked detector
is still needed to resolve the nonreal exceptional family.

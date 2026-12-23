# Two positive pentagon laws with identical coherent spectra

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## Five sites

Label the sites by $j\in\mathbb Z/5$, let $\zeta=e^{2\pi i/5}$, and use
$F_k(p)=\sum_j p_j\zeta^{-jk}$. Write $H(p)_{rs}=F_{r-s}(p)$.
There are strictly positive real algebraic probabilities $p,q$, unrelated
by any rotation or reflection of the pentagon, such that
$$
 \det(xI-D^{1/2}H(p)D^{1/2})=\det(xI-D^{1/2}H(q)D^{1/2})
$$
for every common nonnegative diagonal $D$. Zero diagonal entries are allowed.

Take $F_0=1$ and $F_k=(i/10)(-1)^k$ for $1\le k\le4$.
The order is odd, so $F_{5-k}=\bar F_k$. Fourier inversion gives real masses
summing to one, with $|5p_j-1|\le4/10$. To compute the masses exactly,
put $z_j=-\zeta^j$. Since $z_j^5=-1$,
$$
 5p_j=1+\frac{i}{10}\frac{1+z_j}{1-z_j}
      =1+\frac1{10}\tan(\pi j/5).
$$
In particular the geometric-sum ratio is injective on these five arguments.
Write $u=\sqrt{5-2\sqrt5}$ and $v=\sqrt{5+2\sqrt5}$. Using
$\cos(2\pi/5)=(\sqrt5-1)/4$ in the half-angle formula and then doubling the
angle gives $\tan(\pi/5)=u$ and $\tan(2\pi/5)=v$. Thus the actual pair is
$$
 \begin{aligned}
 p&=\tfrac15\mathbf 1+\tfrac1{50}(0,u,v,-v,-u),\\
 q&=\tfrac15\mathbf 1+\tfrac1{50}(0,-v,u,-u,v).
 \end{aligned}
$$
The second law is $q_j=p_{3j}$, the pushforward by vertex doubling.
Distinct masses force the aligning permutation. It fixes zero and sends
one to three when expressed as $q_j=p_{3j}$. Neither dihedral permutation
fixing zero does so. The least dihedral $\ell^1$ distance is exactly
$(u+v)/25$, about $0.152169$. Computing each distance in units of $1/50$
gives $(4v,2u+4v,2u+2v,2u+2v,2u+4v)$ for $j\mapsto j+h$ and
$(4v,2u+2v,2u+4v,2u+4v,2u+2v)$ for $j\mapsto h-j$, in shift order.

## Constant triangles and the characteristic polynomial

Let $U$ have diagonal $(-1)^r$, using $0\le r<5$. The matrix $U^{-1}H(p)U$
has diagonal one, every entry below the diagonal $i/10$, and every entry
above it $-i/10$. Indeed the raw difference $r-s$ needs an added five
exactly above the diagonal, which reverses the sign. On any principal
subset $S$, the same conjugation restricts to $S$. After sorting the retained
indices, the resulting matrix depends only on $|S|$. The formula
$F_k(q)=F_{2k}(p)$ permutes both Fourier indices of $H(p)$ by doubling.
Thus all corresponding principal minors agree. If $D=\operatorname{diag}(d_r)$,
the principal minor on $S$ acquires the factor $\prod_{r\in S}d_r$.
The coefficient of $x^{5-|S|}$ is the signed sum over subsets of that size,
so the entire polynomial agrees for every $D$.

The same criterion works over a field for arbitrary constant diagonal,
lower triangle, and upper triangle. The two matrices may use different
orders and different invertible diagonal conjugations. A common row scaling
$a$ and column scaling $b$ multiplies each minor by $\prod_{r\in S}a_rb_r$.
This includes the degenerate scalings and uses no Hermiticity assumption.
A stronger converse for arbitrary diagonal weights also holds. Comparing
the squarefree monomials in each characteristic coefficient recovers all
corresponding principal minors.

For a cyclic alphabet of any size $N$, take $F_0=1$ and $F_k=cb^k$ for
$1\le k<N$, with $|b|=1$ and $cb^N=\bar c$. Diagonal conjugation by the
powers of $b$ leaves the constants $c$ and $\bar c$ in the two triangles.
Retain the parameters that yield nonnegative inverse transforms. Every
unit relabeling has the same weighted characteristic polynomials. For
$0<|c|<1/(N-1)$ positivity follows by the Fourier bound. If $c$ is nonreal,
then $b^N\ne1$, and summing gives
$Np_j=1-c+(c-\bar c)/(1-b\zeta^j)$. The masses are distinct, so any
unit other than $\pm1$ gives a different dihedral orbit. A real $c\ne0$
reduces to a single distinguished vertex on a constant background.

## Coherent states and observable data

For a single centered optical mode, put a coherent state of amplitude
$\sqrt\lambda\,\zeta^{-j}$ at each site and prepare it with probability $p_j$.
In the photon number basis the amplitude at $m$ is
$e^{-\lambda/2}\lambda^{m/2}\zeta^{-jm}/\sqrt{m!}$. Group the terms with
$m\equiv r\pmod5$ into the vector $v_r$ at $j=0$. The vectors are pairwise
orthogonal because they have disjoint number supports. Their squared norms
are $d_r=e^{-\lambda}\sum_{m\equiv r}\lambda^m/m!$. Each $d_r$ is positive
at positive intensity. In the orthonormal family $v_r/\sqrt{d_r}$, the state
at site $j$ has coordinates $\sqrt{d_r}\zeta^{-jr}$. Hence the mixture
$\rho=\sum_j p_j|\alpha_j\rangle\langle\alpha_j|$ has compressed matrix
$D^{1/2}H(p)D^{1/2}$ and acts by zero on the orthogonal complement.
At zero intensity both mixtures are the vacuum. The proof works for any
common square-summable number envelope in place of the coherent radial
coefficients, using only the residues with nonzero squared norm.
[Glauber](https://doi.org/10.1103/PhysRev.131.2766) ·
[Number-basis expansion and Poisson law, §2.2](https://ora.ox.ac.uk/objects/uuid%3Aac2e77d1-7d9f-4a9d-b16c-115d1d9d264e/files/mee47386864f3174818259877c0a12ade#page=42)

A cyclic permutation $C_k$ of $k$ independently prepared copies has
expectation $\operatorname{tr}(\rho^k)$ on $\rho^{\otimes k}$ by contracting
the repeated indices. The Hermitian part $(C_k+C_k^*)/2$ has the same
expectation. This gives a measurement protocol for the first five power
sums, which determine the characteristic polynomial of the five-dimensional
compression by Newton's identities. The equalities therefore apply to
this protocol for every intensity. A fixed phase reference
permits the observable $i(|1\rangle\langle0|-|0\rangle\langle1|)$ on modes
zero and one. Its expectation is twice the imaginary part of the $(1,0)$
entry, which has opposite signs because $F_1(p)=-i/10$ and $F_1(q)=i/10$.
A detector of the photon number alone measures the common radial number
probabilities. The marked-character comparison uses a separate
choice of site calibration. It is an example of adding data to the spectral
measurement. [Marked characters](holonomy-spin-germ.md) ·
[Controlled phase readout](physics-loop-selector.md)

The [signed interpolation](holonomy-spin-germ.md) takes the
**positive** exponent for its modes. For the same site labels its
mode $k$ is our $F_{-k}$. Our $p$ is therefore its law at
$t=-5/2,\epsilon=1/10$. At $t=5/2$ one gets the reflection of $p$.
Neither the radial histogram about site zero nor the spectrum detects
the doubling here. Both laws have mass $1/5$ at zero and total mass
$2/5$ on each opposite pair about zero. A calibrated
[second-disk test](walls-marked-mean.md) isolating label one reads
$p_1$ versus $p_3$, differing by $(u+v)/50$.

The state preparation assumes a source able to sample the declared positive
law. Equal-visit finite lists yield rational masses. For rational laws
approaching $p$ and $q$, the loss of a uniform inverse already follows in
the metric $\sup_{\lambda\ge0}\|\operatorname{spec}(\rho_1(\lambda))-
\operatorname{spec}(\rho_2(\lambda))\|_1$ for decreasing, zero-padded spectra.
At each intensity, changing a law by $\delta$ changes the mixture by trace
norm at most $\|\delta\|_1$, since each rank-one state has trace norm one.
For self-adjoint $A,B$ with $A-B=T_+-T_-$, the common upper bound
$B+T_+=A+T_-$ dominates their eigenvalues coordinatewise by min-max.
Summing the two differences bounds the sorted spectral difference by
$\operatorname{tr}(T_++T_-)$. This estimate is uniform in intensity.
Rational approximants consequently approach one another in spectral
observation while their dihedral distance approaches $(u+v)/25$.
This does not decide injectivity on rational laws.

## Classification and limits

At odd prime order, equality of the physical coherent spectra at every
intensity implies equality of the corresponding minors. The finite Fourier
coordinates of $d$ are $1$ and $e^{\lambda(\zeta^k-1)}$ for $1\le k<N$
(up to reversing the frequencies). The nonzero exponents are rationally
independent. A rational dependence would give a degree at most $N-1$
polynomial vanishing at both $\zeta$ and $1$, which cannot be a nonzero
multiple of $1+X+\cdots+X^{N-1}$. Distinct monomials of the nonconstant
coordinates therefore have distinct exponential rates, which are linearly
independent as functions of intensity. Each homogeneous characteristic
coefficient is consequently determined on $\sum_r d_r=1$, and homogeneity
then recovers its polynomial on all diagonals.

For algebraic site probabilities and a single positive algebraic
intensity, the differences of the two characteristic coefficients
expand into linear combinations of these exponentials with algebraic
coefficients. Lindemann–Weierstrass gives linear independence over
the algebraic numbers at this intensity. The same argument then
recovers the minors.
[Lindemann–Weierstrass theorem](https://encyclopediaofmath.org/wiki/Lindemann_theorem)

The cut branch of the written classification agrees with the construction.
For a nonuniform prime-order Hermitian circulant, any nonzero band generates
the whole cycle. The rank of a cross block is symmetric under complement
and submodular. To see the latter, subtract from the cardinality of a
subset the dimension of the space of supported vectors whose images stay
in the subset. Intersections of those spaces give the intersection's space,
and the sum lies in the union's space. Take a smallest side of a rank-one
cut with both sides of size at least two. A nonzero translate can be chosen
to overlap it, and cannot coincide since the order is prime. Submodularity
on the pair and on one set and the other's complement makes the
intersection and both differences have rank one. The union is proper
because the side has size at most $(N-1)/2$. Minimality forces the
intersection and differences to be singletons, giving a two-row cut.
Place the cut at $\{0,1\}$ by an affine index change. Neither row is zero
on the complement, since a lone off-diagonal neighbour would violate
Hermitian band symmetry. Proportional rows give a nonzero ratio between
all consecutive nonzero bands, yielding the geometric family. A two-row minor is $1-|c|^2$.
A three-row minor is $1-3|c|^2+2|c|^2\Re c$, so together they
recover $|c|$ and $\Re c$. After reflection aligns $c$,
the remaining choices of $b$ differ by an $N$th root of unity and produce
translations. For nonreal $c$ the distinct masses yield $(N-1)/2$ classes
under separate affine relabelings. The complementary no-cut branch uses
diagonal similarity up to transpose for irreducible matrices.
On a nonzero band, ratios of successive
diagonal entries are constant and their product round the cycle
is one. This gives a translation of the law, with transpose adding
a reflection. At order three, if $F_1\ne0$, the coefficients already
have the geometric form with $b=\bar F_1/F_1$ and $c=F_1/b$.
The same two minor sizes then give
recovery up to the triangle's dihedral symmetries.
[Loewy's no-cut theorem](https://www.sciencedirect.com/science/article/pii/0024379586900157) ·
[Chatterjee, Ghosh, Gurjar and Raj](https://arxiv.org/abs/2410.01961)

The pentagon result avoids any use of uniqueness theorems for Fourier
magnitudes or triple correlations. Agreement of unweighted eigenvalues
would only verify the experiment with equal mode weights. Even equal two-
and three-row minors alone need an argument before they can control the
higher orders. Here the entire ordered triangle gives the larger minors
at once. Fourier phases known through a reference do recover the full law
by inversion. The source literature establishes the principal-minor and
coherent-state tools. Priority for the particular optical collision remains
unchecked. Composite orders are a next test for the necessity direction,
since relations among the physical intensity exponents can break its first
step.

## Verification

The Lean files prove the general matrix criterion, Fourier outer-product
entries, and the positive, normalized, real algebraic pentagon collision.
They also prove inequality of the phase-sensitive entry for positive mode
weights. The infinite number-basis compression, rational inverse failure,
radical simplification, and prime converse and classification above are
written arguments. The script checks the characteristic coefficients of
$10H\operatorname{diag}(d)$ by exact Gaussian integer arithmetic and tests
unit reindexings and cyclic shifts of the modes and of three diagonals,
including $d=(0,1,2,3,5)$. By the weighted minor formula those coefficients
also apply to $10D^{1/2}HD^{1/2}$. It also checks the dihedral distance
coefficient lists using the exact radical expressions.
[Matrix criterion](../../TDCSG/Physics/BlindSpectrumMatrix.lean) ·
[Pentagon laws](../../TDCSG/Physics/BlindSpectrum.lean) ·
[Exact checks](../../scripts/physics/BlindSpectrum.lean)

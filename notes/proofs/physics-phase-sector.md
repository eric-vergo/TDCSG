# Which periodic readouts give a single L-function?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix a positive period $q$, a nonzero complex readout $a$ on the residues
and $U=(\mathbb Z/q)^\times$. Form the rectangular matrix $A_{u,n}=a(un)$
with rows indexed by $U$ and columns by **all** residues. Write
$F_a(s)=\sum_{n\ge1}a(n)n^{-s}$ on $\Re s>1$.

**$A$ has rank one exactly when $F_a=P L_\chi$ for an ordinary finite
Dirichlet polynomial and a Dirichlet character of any positive modulus.**
For a finite test, fix $r$ with $a(r)\ne0$. Check
$a(un)a(r)=a(ur)a(n)$ for each $u,n$. To recover the character on $U$
take $\psi(u)=a(ur)/a(r)$. If $a(1)=1$, the stronger rank test with
every residue as a row index detects complete multiplicativity.

The [Lean entry point](../../TDCSG/Physics/PhaseSector.lean) uses
namespace `TDCSG.Physics.PhaseSector`. The tests are
[`phase_rank_one_iff_minors` and `table_rank_one_iff`](../../TDCSG/Physics/PhaseSectorRank.lean).
Proportionality to the identity row forces the scalars to multiply
under composition, giving a unique character with $a(un)=\psi(u)a(n)$.

## The sharp support bound

Write $f$ for the conductor of $\psi$ and $\chi$ for its inducing
primitive character. [`eigen_iff_represents`](../../TDCSG/Physics/PhaseSectorBlock.lean)
proves that covariance is equivalent to the unique expression
$$
 a(n)=\sum_{d\mid n}p_d\chi(n/d)\quad(n\ge1),\qquad
 p_d=0\quad(d\nmid q/f).
$$
The convention is $p_0=0$. Every choice on the allowed divisors
occurs by `eigen_block` and `block_represents`. In particular, at full
conductor only a scalar multiple of the primitive character remains.

Every residue is a unit times a divisor $d$ of $q$. If $a(d)\ne0$,
the kernel of unit reduction modulo $q/d$ fixes $d$ and therefore
lies in the kernel of $\psi$. This forces $f\mid q/d$. Thus the
allowed divisor values alone determine the readout. To interpolate
them, invert convolution with $\chi$ in the arithmetic function ring.
It is invertible because $\chi(1)=1$. Discard all coefficients outside
the allowed set. The answers there are unchanged since every divisor
of an allowed index is allowed. Each remaining term
$[d\mid n]\chi(n/d)$ has period $q$ and the required covariance,
so agreement extends to all residues.

Conversely suppose a finite polynomial supported on positive indices
$S$ works with any character. Lift each $u$ to a positive representative
$k$ coprime to $q\prod_{d\in S}d$ using surjectivity on units. Then
$d\mid kn$ iff $d\mid n$ for every supported $d$. The translated
convolution therefore acquires the common factor $\chi(k)$.
This proves necessity without any restriction on the supplied modulus.

[`phase_rank_one_iff_product`](../../TDCSG/Physics/PhaseSectorSeries.lean)
uses absolute convergence for multiplication and uniqueness of
Dirichlet series for the converse. `Represents.cleared_eq` gives
$(s-1)F_a=P(s)(s-1)L_\chi$ everywhere after removing the singularities,
including the residue identity at one. It uses the
[periodic continuation](holonomy-periodic-series.md) directly.

## Rank, entanglement and controls

For $P_u|n\rangle=|un\rangle$, apply controlled $P_{u^{-1}}$ to the
coefficient vector with a uniform register of units. Equivalently use
$P_u$ and relabel the control by inversion. The resulting amplitudes
are $A_{u,n}/(\sqrt{|U|}\,\|a\|_2)$. This is a choice of experiment
on the [phase readout](physics-orbit-determinants.md).

[Fourier averaging](../../TDCSG/Physics/PhaseSectorMixture.lean) gives
$$
 a_\psi(n)=|U|^{-1}\sum_{v\in U}\psi(v)a(v^{-1}n),\qquad
 A_{u,n}=\sum_\psi\psi(u)a_\psi(n).
$$
The $a_\psi$ are pairwise orthogonal, each with its own unique primitive
block. The columns span exactly the waves $u\mapsto\psi(u)$ for
$a_\psi\ne0$. Thus `phase_rank` counts the contributing blocks.
The waves form a basis. In `trace_reduced` and `reduced_wave`,
$AA^*/(|U|\,\|a\|_2^2)$ has trace one and eigenvalue
$\|a_\psi\|_2^2/\|a\|_2^2$ on the corresponding wave. These eigenvalues
are the squared Schmidt coefficients of this state.

* `phase_rank_delta` gives maximum rank $|U|$ for the indicator of one.
  This is two modulo three.
* `signedThird_control` gives rank one for $1-2[3\mid n]$. The
  all-residue test fails and the continued series vanishes at
  $\log 2/\log 3\in(1/2,1)$. Here the factor $1-2\cdot3^{-s}$ already
  explains the zero.

The primitive spaces are those in [Saias and Weingartner, Theorem 1(ii)](https://arxiv.org/pdf/0807.0783).
Their **external** Theorem 2 implies that rank above one yields at
least $cT$ distinct zeros in each fixed strip
$1/2<\sigma_1<\Re s<\sigma_2<1+\eta(a)$ with $|\Im s|\le T$ for
sufficiently large $T$, with $c>0$ depending on the series and strip.
Lean proves the matrix and series tests. The zero count and the
physical preparation of this state are outside those proofs.

Build with

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.PhaseSector
```

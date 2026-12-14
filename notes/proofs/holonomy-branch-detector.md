# One loop forces constant branch fidelity to be one

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let a loop based at $x$ continue a nonzero analytic vector germ $f$ to $g$
in a finite-dimensional complex inner product space $E$. Suppose on a
neighbourhood of $x$ that
$$
 |\langle f(z),g(z)\rangle|^2=c\big(\|f(z)\|\|g(z)\|\big)^2 .
$$
Then **$c=1$**. The two vectors span the same complex line wherever
they are nonzero there, by equality in Cauchy–Schwarz. No choice of a
holomorphic unit representative and no second traversal are required.

Import [BranchDetector](../../TDCSG/Continuation/BranchDetector.lean).
In `TDCSG.Continuation.AnalyticPath.BranchDetector`, `rigidity` proves the
local statement for nonzero values at $x$. `rigidity_germ` needs only the
terminal germ to be nonzero. If either vector vanishes at $x$, the ray
statement holds on a punctured neighbourhood. Isolated zeros allow moving
the base point slightly, approaching $x$ in a common analytic disk,
traversing the original loop and returning along the approach in reverse.

## What the loop supplies

[Polarization](../../TDCSG/Continuation/BranchDetectorPolarization.lean)
defines `Along` by requiring the ordinary [scalar lift](holonomy-bridge.md)
for every complex linear reading of the two vectors along the same path.
By `along_iff_coord`, the coordinates in any single finite basis suffice.
For a constant-coefficient polynomial $p$, vanishing of $p(f)$ as a germ
implies vanishing of $p(g)$ by sums, products and uniqueness of lifts.

If $\langle F(z),G(z)\rangle=0$ for analytic vectors on a disk,
differentiate along $1$ and $i$. Combining the two equations cancels
the term from the conjugate-linear slot. Thus
$\langle F(z),G'(z)\rangle=0$ and the calculation iterates.
At any fixed $y$ every derivative of $\langle F(y),G(z)\rangle$ vanishes
at $y$. Analytic uniqueness gives zero throughout the disk.
Applying this with $F=g,G=f$ and $y=x$ lets us continue the single
reading $\langle g(x),f\rangle$ around the loop. It would give
$\|g(x)\|^2=0$. This proves `not_orthogonal` for nonzero $g(x)$.

## Why a second lift is unnecessary

For $0<c<1$, set $F=f\otimes g$ and $G=(\mathrm{swap}-cI)F$.
Polarization gives `swap_compression` on the complex span $S$ of the
local tensors. Whenever $u\otimes v,a\otimes b\in S$,
$$
 \langle u,b\rangle\langle v,a\rangle
 = c\langle u,a\rangle\langle v,b\rangle .
$$
In particular, if $u\ne0$, no nonzero $v$ in its fibre is orthogonal to $u$.

The [successor lemma](../../TDCSG/Continuation/BranchDetectorChain.lean)
works with this fibre condition alone. Let $X$ consist of all nonzero
solutions of the homogeneous polynomial equations of $f$ as a germ.
It contains $f(x)$. For each $v\in X$, choose a linear form $\ell(v)=1$.
Writing $\pi$ for the quotient by $S$, the map
$$
 y\longmapsto(\langle v,y\rangle,\pi(v\otimes y))
$$
is injective. Choose a linear left inverse $R$ and put
$$
 B(u)y=R(\ell(u)\langle v,y\rangle,\pi(u\otimes y)),\qquad q=R(1,0).
$$
Then $B(v)=I$ and $B(f)g=a q$ for a scalar function $a$.
With $D=\det B$ and $P=\operatorname{adj}(B)q$, the
[adjugate formula](../../TDCSG/Continuation/BranchDetectorAdjugate.lean)
gives $D(f)g=aP(f)$, with $P$ homogeneous of degree $\dim E-1$.

Here $D(v)=1$, so $D(f)$ cannot vanish as a germ. Wherever $D(f)\ne0$
near $x$, both $a$ and $q$ must be nonzero and $P(f)$ is proportional
to $g$. For each defining polynomial $p$ of $X$, the homogeneous
expression $D(u)p(P(u))$ vanishes on $f$ as a germ and hence at $v$.
The same applies to each coordinate of $D(u)\pi(u\otimes P(u))$.
Thus $P(v)=q\in X$ and $v\otimes q\in S$. Including $D$ clears out
singular inputs without choosing any common generic point.

Iterate **this algebraic successor** and normalize to obtain unit
vectors $u_i$ with $u_i\otimes u_{i+1}\in S$. These are formal
incidences. They need not be values of successive analytic lifts.
Writing $a_{ij}=|\langle u_i,u_j\rangle|$, we have
$$
 a_{i,j+1}a_{i+1,j}=c\,a_{ij}a_{i+1,j+1}.
$$
The [Gram estimate](../../TDCSG/Continuation/BranchDetectorGram.lean)
starts with diagonal $1$ and adjacent $\sqrt c$. Induction on the gap
gives positive entries with $a_{i,j+1}\le\sqrt c\,a_{ij}$ for $j\ge i$.
So all off-diagonal entries are at most $\sqrt c<1$. A convergent
subsequence on the compact unit sphere would force some of them to
approach one.

## Controls and scope

The [checked examples](../../TDCSG/Continuation/BranchDetectorExamples.lean)
use a square-root loop at one. The scalar sign change preserves the ray.
The paired readings $(1,\pm\sqrt z)$ have fidelity
$((1-|z|)/(1+|z|))^2$. Orthogonality along the unit circle is compatible
with the obstruction on every open neighbourhood.

In infinite dimension, take $w=\lambda\log z$ and the vector
$(w^n/\sqrt{n!})_{n\ge0}$ in $\ell^2$. This written example converges
locally uniformly in norm by the exponential series. Its kernel is
$\exp(\bar w u)$, hence a single turn gives constant fidelity
$\exp(-4\pi^2|\lambda|^2)$. The compact-chain obstruction still holds,
but these normalized translates have no convergent subsequence.
The theorem gives no quantitative lower bound on variation and makes
no claim about non-Hermitian pairings or recovery from noisy data.

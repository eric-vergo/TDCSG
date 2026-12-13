# Gaussian and angular averages of cut ranks

Eric Vergo and OpenAI GPT-6.3 Astra

[The Gaussian formula](../../TDCSG/Tensor/Gaussian.lean) identifies two
integrals for every finite tensor placed in the plane. For a nonzero
tensor $T$, put $L(U)=\log_2\operatorname{rank}(T_{U\mid U^c})$,
where the matrix groups the indices on each side of the cut.
Write $A(g)=\int_{\mathbb R}L(\{j:g\cdot z_j>h\})\,dh$. Then

$$
\frac{\sqrt{2\pi}}2\int_{\mathbb C}
  \frac{e^{-\lVert g\rVert^2/2}}{2\pi} A(g)\,dg
= \frac12\int_0^\pi A((\cos t,\sin t))\,dt .
$$

The [statement](../../TDCSG/Tensor/GaussianCut.lean) includes integrability
at each inner integral and of the weighted outer integrand. Area is
Lebesgue measure on the complex plane. The equality also holds formally
for the zero tensor with Lean's convention $\log 0=0$. This convention
does not encode a zero tensor's spectral value.

## Proof

1. For scores $f_j=g\cdot z_j$, a proper cut $U$ occurs on precisely
   $[\max_{j\notin U} f_j,\min_{j\in U} f_j)$, empty for reversed or
   equal endpoints. Trivial cuts contribute zero. Summing these
   [interval contributions](../../TDCSG/Tensor/GaussianThreshold.lean)
   proves continuity of $A$ in the scores.
2. Reversing the direction complements a cut after negating the
   threshold, except at finitely many scores. Complementary flattenings
   have equal rank by transposition and reindexing. Thus the angular
   integrand is periodic with period $\pi$. For $r>0$ the substitution
   $h\mapsto h/r$ gives $A(rg)=rA(g)$.
3. [Polar integration](../../TDCSG/Tensor/GaussianPolar.lean) supplies
   the Jacobian $r$. The radial integral of $r^2 e^{-r^2/2}$ on the
   positive ray is $\sqrt{2\pi}/2$ by the gamma integral. The two
   half-turns give equal contributions, yielding the factor $1/2$.
   The density itself integrates to one. To verify integrability even
   when the angular average vanishes, add and then subtract the radial
   function $\lVert g\rVert$ inside the weighted integral. Both resulting
   integrals are nonzero and hence integrable under Lean's definition.

## Shared labels and translated codes

For shared indices the [angular computation](../../TDCSG/Tensor/Cut.lean)
therefore evaluates the Gaussian average too. For a subgroup $C$ of a
finite product of abelian groups, [the code specialization](../../TDCSG/Tensor/GaussianCode.lean)
computes the integrand on its complex indicator tensor from
$|\pi_U C|\,|\pi_{U^c} C|/|C|$, also for every coset. In particular
translation leaves the integral unchanged.

The [abelian code theorem in the preprint](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6481-L6525)
also equates this integral to every ordinary spectral system, in arbitrary
dimension. The integral identities here are planar and do not prove that
spectral identification. An angular cut average alone need not satisfy
the required sum bound.

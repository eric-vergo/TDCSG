# The paired cotangent expansion and the spin functional equation

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The normalized lower imaginary spin reading has two expansions. Mellin
integration of the exponential expansion gives the inverse-character
Dirichlet series. Integration of the paired rational expansion gives
the original character at the reflected exponent. Lean proves their
equality on the common strip directly for ordinary partial-sum limits.
A separate comparison identifies those limits with Mathlib's Dirichlet
L-functions and extends the equations in entire form.

## From residues to ordered partial sums

Let $N>1$, let $\chi$ be primitive modulo $N$, and write
$r_\chi(-1)=N^{-1}\sum_j\chi(j)e^{-2\pi i j/N}$. For $u>0$ the
measurement and continuation in [SpinGerm](holonomy-spin-germ.md)
give
$$
 R_\chi(u) = r_\chi(-1)\sum_{n\ge1}\chi^{-1}(n)e^{-2\pi n u/N}
 = -\frac{i}{2N}\sum_{j=0}^{N-1}\chi(j)
     \cot\!\left(\frac{\pi(j-iu)}{N}\right).
$$
The negative-exponent Gauss factor is $\chi(-1)$ times the usual
positive-exponent Gauss sum, divided by $N$. On nonunits both the
inverse and the conjugate character vanish. On units they agree
because character values are roots of unity.

For each residue write $d_j(k)=(j+Nk-iu)^{-1}$. A symmetric cutoff
at offsets $-M,\ldots,M$ gives the finite sum
$$
 \sum_j\chi(j)\Bigl(d_j(0)+\sum_{k=1}^M[d_j(k)+d_j(-k)]\Bigr)
 =
 \sum_{n=0}^{NM-1}
   \left(\frac{\chi(n)}{n-iu}+\frac{\chi(-n)}{-n-iu}\right)
 +\sum_j\chi(j)d_j(M).
$$
For the negative terms the change of residue $j\mapsto-j$ sends
the nonzero representative $j$ to $N-j$. The zero class contributes
zero. The paired sum therefore accounts for offsets $-M$ through
$M-1$, and the remaining offset is the displayed boundary block.
Its norm is at most $N/(NM)$ for $M>0$. At an arbitrary cutoff $K$
one removes $K\bmod N$ terms to get the cutoff $N\lfloor K/N\rfloor$.
For $\lfloor K/N\rfloor>0$ their total norm is at most
$2(K\bmod N)/(N\lfloor K/N\rfloor)$. These estimates use
$|\chi(j)|\le1$ and the real parts of the denominators.
[The finite identity and both error bounds](../../TDCSG/Continuation/CotangentSpectrum.lean)

Mathlib's cotangent expansion at each $(j-iu)/N$ and the two bounds
give the limit along all natural cutoffs. Pairing yields
$$
 R_\chi(u)=
 \begin{cases}
 \displaystyle\frac{u}{\pi}\sum_{n\ge1}\frac{\chi(n)}{n^2+u^2},
    & \chi(-1)=1,\\[4pt]
 \displaystyle-\frac{i}{\pi}\sum_{n\ge1}\frac{n\chi(n)}{n^2+u^2},
    & \chi(-1)=-1 .
 \end{cases}
$$
Lean proves `even_hasSum` by comparison with $n^{-2}$. The odd
limit uses natural partial sums. On $n=Nk+1$ its unnormalized
summand has absolute value $n/(n^2+u^2)\ge
[(1+u^2)N(k+1)]^{-1}$, so `not_summable_oddTerm` rules out an
unordered sum in the complex plane.
[Cotangent partial fractions](https://dlmf.nist.gov/4.22.E3)

## Two Mellin evaluations

The sum of the character over each full period is zero. Any ordinary
partial sum of the character has norm at most $N$. Abel summation
with the decreasing exponential weights therefore bounds each
truncated exponential kernel by $Ne^{-\lambda u}$, where
$\lambda=2\pi/N$. This bound is integrable against $u^{\sigma-1}$
for every $\sigma=\Re s>0$. The one-term change of variables
$v=\lambda n u$ gives $(\lambda n)^{-s}\Gamma(s)$. Dominated
convergence proves that the ordered Dirichlet series converges
to `ordinaryL`, the thermal Mellin integral divided by
$\lambda^{-s}\Gamma(s)$. This establishes the meaning of
`ordinaryL` independently of a Dirichlet functional equation
or analytic continuation of a Dirichlet series.
[Exponential estimates and ordinary convergence](../../TDCSG/Continuation/CotangentSpectrumMellin.lean)

For the rational side set $q_n=(n+u)^{-1}$ for $n\ge1$.
For either sign,
$$
 \frac1{|n\pm iu|}\le 2q_n,\qquad
 \left|\frac1{n+1\pm iu}-\frac1{n\pm iu}\right|
 \le4 q_nq_{n+1}=4(q_n-q_{n+1}).
$$
Indeed $|n\pm iu|\ge\max(n,u)\ge(n+u)/2$, and subtracting the
reciprocals leaves a unit numerator. Abel summation thus bounds
each one-sign truncated sum by $4N/(1+u)$ and the paired sum
before its constant $-i/(2\pi)$ by $8N/(1+u)$. This gives a common
integrable majorant for $0<\sigma<1$ and works for either parity
without choosing the location of a maximum of the odd weight.
[Uniform rational bound](../../TDCSG/Continuation/CotangentSpectrumRational.lean)

The substitution $t=x/(1-x)$ maps $(0,1)$ onto $(0,\infty)$.
Its derivative is $(1-x)^{-2}$. Against $t^{b-1}/(1+t)$ it gives
$x^{b-1}(1-x)^{-b}$. The beta integral and Gamma reflection evaluate
this as $\pi/\sin(\pi b)$ for $0<\Re b<1$. The square substitution
then yields
$$
 \int_0^\infty\frac{t^{b-1}}{1+t^2}\,dt
   = \frac{\pi}{2\sin(\pi b/2)}
 \qquad (0<\Re b<2).
$$
Lean proves both changes of variable and integrability. For the
even kernel use $u=nt$ and $b=s+1$. For the odd kernel use
$u=nt$ and $b=s$. In each case the individual factor left under
the ordinary Dirichlet sum is $\chi(n)n^{s-1}$. The finite integrals
converge by the rational majorant. Combining this with the
exponential evaluation gives the following equation for the
ordinary series $L_{\mathrm{ord}}$ throughout $0<\Re s<1$.
$$
 r_\chi(-1)\left(\frac{N}{2\pi}\right)^s
 \Gamma(s)L_{\mathrm{ord}}(s,\chi^{-1})
 =
 \begin{cases}
  \displaystyle\frac{L_{\mathrm{ord}}(1-s,\chi)}{2\cos(\pi s/2)},
    & \chi(-1)=1,\\[6pt]
  \displaystyle-\frac{iL_{\mathrm{ord}}(1-s,\chi)}{2\sin(\pi s/2)},
    & \chi(-1)=-1 .
 \end{cases}
$$
[Lean beta integrals](../../TDCSG/Continuation/CotangentSpectrumBeta.lean) ·
[Euler's beta integral](https://dlmf.nist.gov/5.12.E3) ·
[Gamma reflection](https://dlmf.nist.gov/5.5.E3)

**Written consequence.** The common-strip equations themselves give an
entire continuation before the Mathlib comparison. Keep
$L_{\mathrm{ord}}(w,\chi)$ on $\Re w>0$. On $\Re w<1$ use
$$
 c_\chi(w)r_\chi(-1)\lambda^{-(1-w)}\Gamma(1-w)
 L_{\mathrm{ord}}(1-w,\chi^{-1}),
$$
where $c_\chi(w)=2\cos(\pi(1-w)/2)$ in the even case and
$c_\chi(w)=2i\sin(\pi(1-w)/2)$ in the odd case. This expression
is holomorphic there since $\Re(1-w)>0$. On the overlap the
two formulas agree by the common-strip equations. The open half-planes
cover $\mathbb C$, so the formulas glue to an entire function.
This particular gluing argument is written.

The comparison module uses holomorphy and equality with the absolutely
convergent Dirichlet series on $\Re s>1$ to identify `ordinaryL`
with Mathlib's `DirichletCharacter.LFunction`. It then multiplies the
common-strip equations by their trigonometric denominators and by
$1/\Gamma(s)$ and uses the identity theorem on two entire functions.
For example the even conclusion for every $s$ is
$$
 (2\cos(\pi s/2))r_\chi(-1)\left(\frac{N}{2\pi}\right)^s
 L(s,\chi^{-1})=\frac{L(1-s,\chi)}{\Gamma(s)}.
$$
At the poles of Gamma the right side uses its entire reciprocal.
The odd conclusion has $2\sin(\pi s/2)$ on the left and an
additional $-i$ on the right. The ordinary proof is in the lower
modules, while the comparison imports Mathlib's continuation and uses
its differentiability theorem. The comparison consequently shares
Mathlib's theta-based construction. An independent Lean export of
the ordinary limit theorem and both ordinary equations found no
Jacobi theta, Hurwitz, zeta, `WeakFEPair` or Mathlib L-function
declarations in their transitive dependencies.
[Comparison and entire equations](../../TDCSG/Continuation/CotangentSpectrumEquation.lean) ·
[Classical functional equation](https://dlmf.nist.gov/25.15.E5)

## Five-site checks and scope

The quartic detector has values $(0,1,i,-i,-1)$ on the residues
$0,1,2,3,4$. Its square gives the even quadratic detector
$(0,1,-1,-1,1)$. Lean checks primitivity, the actual signed sample
at time $2$, the odd ordered limit, the even unordered sum, and
specializations of the common-strip and entire equations. At
time $2$ the two marked readings are $-i\epsilon$ and $-\epsilon$.
These are controls on the arithmetic channel of the marked site
weights. The optical spectrum alone does not supply that channel.
[Downstream test](../../scripts/continuation/CotangentSpectrum.lean)

A separate floating-point check compared the five-site cotangent
sum, the first 1,000 exponential terms and the first 20,001
positive rational terms at $u=1/4,1,4$. The exponential and
cotangent values differed by at most $6\cdot10^{-17}$ in both
parities. Against the cotangent value the odd rational discrepancy
was about $7.12\cdot10^{-6}$ and the even discrepancy at most
$3.2\cdot10^{-9}$. An independent replay using a different
summation order found the same rational discrepancies and a
maximum exponential discrepancy below $7\cdot10^{-17}$. At $u=1$ the quartic value was
$0.0434091863784-0.119623687329i$ and the quadratic value was
$0.0838366011926$. These finite-precision checks do not certify
analytic convergence. The Lean bounds and dominated convergence
do that independently.

Two tempting shortcuts fail. Taking `HasSum` for the odd series
loses the required order. Integrating the individual absolute
values fails in the common strip, even for the even rational
kernel, which is absolutely summable at each fixed $u$. The
integrated absolute values have the scale
$|\chi(n)|n^{\sigma-1}$, which has divergent sum for $\sigma>0$.
The uniform estimates concern finite signed sums and retain
their cancellation.

Franke derives related cotangent expansions and functional equations
for generalized Eisenstein data. The distinguishing input here is
the shared disk readout with its fixed sign and scale, followed by
the explicit conversion from residue cutoffs to ordinary cutoffs.
The construction requires the marked character weights and the
interpolation conventions of the spin reading. It does not give
an operator whose spectrum is a list of L-function zeros.
[Franke, Lemma 2.7 and Proposition 2.10](https://doi.org/10.1007/s40993-021-00250-4)

A next arithmetic control is the lift to level six of the odd
character modulo three. Its negative Fourier table is not proportional
to the inverse table, so the expected relation is a table transform
rather than a scalar Gauss factor. A next physical control is to
produce an intermediate-time marked probability law from an explicit
disk observation. Integer turns and the canonical Fourier
interpolation alone do not determine such an observation rule.

From the repository root, the public-import build and test are

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Continuation.CotangentSpectrumEquation
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/CotangentSpectrum.lean
```

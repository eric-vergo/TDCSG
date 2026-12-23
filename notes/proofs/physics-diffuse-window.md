# What one occupation bit hides

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For **any** $n\ge1$ distinct radii above the first fivefold critical radius,
there is an $n$-dimensional complex subspace on which every individual
occupation projection compresses to a scalar. This holds at every physical
input $z$, with the same subspace for all $z$. With two radii, learning
the radius and the occupation at the origin together can reveal a logical
basis letter. Either reading alone hides it.

## Physical register

Write $R=\operatorname{criticalRadius}(5)$ and let $K_r$ be the
[closed seed sublevel](../../TDCSG/Walls/OrbitMeterBase.lean),
$W_r=\mathbf 1_{K_r}$ and $A_r=|K_r|$. For $r>R$ the window is compact
and contains the ball about zero of radius $r-R$. Thus $0<A_r<\infty$
even when the window does not fill the two disks.

The [space and projections](../../TDCSG/Physics/DiffuseWindowSpace.lean) are
$$
H=\bigoplus_i L^2(\mathbb C,d^2x),\qquad
(P_z f)_i(x)=W_{r_i}(z-x)f_i(x).
$$
Here $x$ is a physical offset. A site with internal label $I(a)$ in the
weight-zero chart uses $z=2P(a)$, twice the physical projection.
`site_ae`, `site_idem` and `site_selfAdjoint` verify multiplication,
idempotence and self-adjointness.

## Two radii and a test for leakage

[exists_swapped](../../TDCSG/Physics/DiffuseWindowPair.lean) gives these
squared amplitudes for $r\ne s$. Rows index the logical letter, columns
the radius, and $t$ separates the closed supports within each column.
$$
\frac{1}{A_r+A_s}
\begin{pmatrix}
W_s(x)&W_r(x-t)\\
W_s(x-t)&W_r(x)
\end{pmatrix}.
$$
Both rows have sector probabilities $(A_s,A_r)/(A_r+A_s)$.
Each row's reading is the sum of $W_r*W_s$ at $z$ and $z-t$, divided by
$A_r+A_s$, by commutativity of convolution. Disjointness kills the
off-diagonal entries. At the origin, symmetry and nesting give
$$
0<p(0)=\frac{A_{\min(r,s)}}{A_r+A_s}<1.
$$
For the encoding isometry $V$ and sector projection $Q_i$,
[Code.sector_compress and Swapped.joint_compress](../../TDCSG/Physics/DiffuseWindow.lean)
give
$$
V^*Q_iV=\pi_i I,\qquad
V^*Q_i P_0 V=p(0)|i\rangle\langle i|.
$$
Thus the occupied outcome occurs with positive probability and the
sector then reads the logical basis coordinate.

## Any finite dimension

[common_density](../../TDCSG/Physics/DiffuseWindowFinite.lean) starts with
$\max(0,1-|x|)$ and convolves it with all windows. Write $F$ for that
function and $g_i$ for the convolution omitting window $i$.
The continuous factor gives $W_{r_i}*g_i=F$ pointwise, including at
exceptional inputs. Each $g_i$ has compact support and positive integral.
For $M=\sum_i\int g_i$, [assemble](../../TDCSG/Physics/DiffuseWindowBasic.lean)
uses amplitudes
$$
a_{ki}(x)=\sqrt{g_i(x-t_{k+i})/M}
$$
with addition modulo $n$. Separate the translates by more than the
diameter of every support. Changing $k$ permutes the summands of
$p(z)=\sum_j F(z-t_j)/M$. The sector probabilities $\pi_i$ satisfy
$\pi_i A_{r_i}=\int F/M$. This is `exists_continuous`.

[Code.encoder and Code.adjoint_compress](../../TDCSG/Physics/DiffuseWindowEncoder.lean)
verify $V^*P_zV=p(z)I$ on the whole complex logical space.
`Code.integral_profile` gives $\int p=\sum_i\pi_i A_{r_i}>0$.

## Scope

[Li and Boyle, Section III B](https://arxiv.org/pdf/2311.13040#page=3)
use distinguishable tilings, spatial tensor factors and superposition
over Euclidean motions. Here offsets carry area measure.
`Code.not_counting` proves that along an injective chart no sector
amplitude agrees even almost everywhere with the coefficients of an
$\ell^2$ vector on patterns. Such coefficients have countable support.
For a related distinction between hidden quantum information and visible
sector labels, see [Batle and Bednorz, Theorem 10](https://arxiv.org/pdf/2607.15326#page=9).

These theorems concern a single specified occupation test. Copying its
bit to an environment leaves the receiver with the original register
dephased between the two outcomes. A spatial deletion model needs a
separate identification of the surviving data and a recovery argument.
Products of tests at different sites also need separate analysis.

[Lean controls](../../scripts/physics/DiffuseWindow.lean) check an explicit
three-radius family, strict fluctuation at the origin, joint leakage,
the repeated-radius exclusion and the counting-space obstruction.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/physics/DiffuseWindow.lean
~~~

# Recovering summable occupation mixtures

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Single-site occupations determine all summable complex coefficients
of distinct translated fivefold charts.** Infinitely many charts may
share a radius. If $S_i$ are the translated internal samples and
$\sum_i |c_i|<\infty$, then
$$
\left(\forall p\in\mathbb C,\quad \sum_i c_i\mathbf1_{S_i}(p)=0\right)
\quad\Longrightarrow\quad \forall i,\ c_i=0.
$$
[MaskSpectrum.eq_zero_of_chart](../../TDCSG/Walls/MaskSpectrum.lean)
allows any seeds in their closed windows, chart indices, translations
and radii $r_i>R$, where $R$ is the first fivefold critical radius.

For physical windows, `eq_zero_of_reading` needs only the weight-zero
labels and distinct radius-offset pairs. With repeated pairs,
`slice_zero_of_continuous` recovers zero total at each pair whenever
the mixture agrees with a continuous function on a dense set.
The [boundary jumps](walls-arc-tomography.md) isolate each radius,
leaving a finite convolution to invert.

## Why the mask cancels

For a nonempty finite $A\subset\mathbb C$ put
$B_Ac(z)=\sum_{a\in A}c(z-a)$. [cancel](../../TDCSG/Walls/MaskSpectrumBasic.lean)
proves $B_Ac=0\Rightarrow c=0$ for summable $c$ on the discrete plane.
Fix $x$ and an additive $p:\mathbb C\to\mathbb R$. Reindexing gives
$$
\left(\sum_{a\in A}e^{itp(a)}\right)
\left(\sum_z c(z)e^{itp(z-x)}\right)=0.
$$
The second factor is continuous in $t$. If nonzero at $1$, it forces
the analytic first factor to vanish on an interval, contradicting its
value $|A|$ at zero.

To remove $y\ne x$, take $q(z)=\pi\operatorname{Re}(z/(y-x))$.
Multiply $c(z)$ by $(1+e^{iq(z-x)})/2$. This preserves $c(x)$, kills
$c(y)$ and averages two vanishing character sums at $p$ and $p+q$.
Iterate over arbitrary finite sets. The original absolute values
dominate every product, so the sums tend to $c(x)$ and remain zero.

The [abstract of Edgar and Rosenblatt](https://openalex.org/W2014214627)
gives a general translation-independence theorem encompassing this
discrete case. Compact subgroups of the discrete plane are finite,
hence trivial. The Lean proof is self-contained. The
[area model](physics-diffuse-window.md) uses a different measure.

## Stability and its limits

With $\sum_z|c(z)|\le M$, [finite_tests](../../TDCSG/Walls/MaskSpectrumStability.lean)
controls $|c(x)|$ below any prescribed $d>0$ from sufficiently small
$|B_Ac|$ on a fixed finite set translated by $x$. All finite mass
constraints and $|c(0)|\ge d$ define a closed subset of a product of
compact disks. Nonzero mask readings cover it by open sets with positive
thresholds. A finite subcover suffices.

At and above a fixed cutoff $t>R$, the masks come from one finite menu.
`uniform_slice` and `uniform_chart` give a common tolerance controlling
every total or chart coefficient at radii $\ge t$. Other rows may approach
$R$. Uniform physical error $\epsilon$ against a continuous background
gives mask error at most $2\epsilon$. The finite tests concern convolution
values. Extracting a jump still uses dense observations.

The [Lean controls](../../scripts/walls/MaskSpectrum.lean) give a sharp bound
for any two distinct centres. If $|B_Ac|\le\epsilon$, then
$|c(x)|^2\le M\epsilon$ (`pair_bound`). Along their difference, adjacent
magnitudes differ by at most $\epsilon$. Sum the resulting linear lower
bounds out to $\lfloor |c(x)|/\epsilon\rfloor$ on both sides when
$\epsilon>0$. For $A=\{0,1\}$, alternating tents
$(-1)^k\max(N-|k|,0)$ on the integers have peak $N$, mass $N^2$ and
error at most one (`sharp`). Normalizing leaves unit total variation
with arbitrarily small error. The full alternating line is bounded,
nonsummable and invisible.

Run `lake build TDCSG.Walls` and `lake env lean scripts/walls/MaskSpectrum.lean`.
The next test is an explicit tolerance for masks with three or more
centres and its dependence on their additive relations.

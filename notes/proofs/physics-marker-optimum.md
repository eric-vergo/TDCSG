# The best joint decoder for the ten-column code

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On the [reflected 27 rows](physics-single-swap.md), a marker measurement
followed by conditional correction attains the minimum over **all** finite
complete joint decoders on the [original encoder](../../TDCSG/Physics/MarkerRateCode.lean).
The loss is entanglement infidelity on the maximally mixed logical input.
For normalized complex route amplitudes $a_r$ and unit pure markers $z_r$
in any finite register, put
$$
p_r=|a_r|^2,\qquad h=|\langle z_0,z_1\rangle|,\qquad
t=\sqrt{1-4p_0p_1h^2},\qquad q=(1-t)/2.
$$
[MarkerOptimum.isLeast](../../TDCSG/Physics/MarkerOptimumFixed.lean)
gives the minimum $9(1-t)/100=9q/50$. Measuring the marker first costs
nothing extra if the test is optimal. This includes absent routes, orthogonal
markers and coincident rays.

## Joint decoder bound

For a receiver isometry $S$ and a logical projection $P$ of trace $k$,
let $M_i(x)$ be the output of decoder branch $i$ on $SP$ tagged by $x$.
Completeness gives $\sum_i M_i(x)^*M_i(x)=\|x\|^2P$.
Since $M_iP=M_i$, Cauchy–Schwarz on the entries gives
$|\operatorname{tr} M_i|^2\le k\|M_i\|_F^2$.
Thus the [vector of traces](../../TDCSG/Physics/MarkerOptimumTraces.lean)
has norm at most $k\|x\|$. Leakage to other logical modes is allowed.

[Align the phases](../../TDCSG/Physics/MarkerOptimumBasic.lean) of
$x=\sqrt{p_0}z_0$ and $y=\sqrt{p_1}z_1$ to make the inner product real
and nonnegative. Write $U=x+y$, $V=x-y$. Then $\|U\|\|V\|=t$.
In the second erased sector, the two routes give trace maps $W+T$ and
$W-T$, with $\|W\|\le m$ and $\|T\|\le n$. The cross term in
$\|Wx+Tx\|^2+\|Wy-Ty\|^2$ equals
$\operatorname{Re}(\langle WU,TV\rangle+\langle WV,TU\rangle)\le2mnt$.
If the first sector has trace maps of norm at most $l$ on either route,
[joint_lower_of_traces](../../TDCSG/Physics/MarkerOptimumLower.lean)
bounds the total squared trace score by $l^2+m^2+n^2+2mnt$.
[The fixed code](../../TDCSG/Physics/MarkerOptimumJoint.lean)
has $(l,m,n)=(10,9,1)/\sqrt2$.

## Attainment and changing the encoder

Order the weighted markers so $x$ has larger or equal norm. Test the ray
through $\|V\|U+\|U\|V$, guessing the first route on a hit. For a unit
vector $w$ on that ray, twice the difference of the two weighted hit
probabilities equals $t+p_0-p_1$ in this ordering. If $U$ or $V$ vanishes,
any unit $w$ works. [optimal_ray](../../TDCSG/Physics/MarkerOptimumRay.lean)
uses a frame resolving the identity on the full register and gives error $q$.
The joint converse and [guess_infidelity](../../TDCSG/Physics/MarkerRateFrame.lean)
then prove `guess_lower` for every finite rank-one measurement and guess rule.

For [two adjustable modes](physics-marker-tilt.md) take real amplitudes
$u^2+v^2=b^2+c^2=1$. Now $d=1/\sqrt2$ and
$$
l=8d+|b|+|u|,\qquad m=8d+|c|,\qquad n=|v|.
$$
[isLeast_both](../../TDCSG/Physics/MarkerOptimum.lean) gives the attained
minimum $1-(l^2+m^2+n^2+2mnt)/100$. The same marker test suffices with
[sign correction](../../TDCSG/Physics/MarkerOptimumModes.lean) conditional
on the decoded sector. The identity for the trace score holds for arbitrary
real coefficients. The two unit-circle constraints make the encoder isometric.

With $b=c=d$, `isLeast_single` optimizes over $u,v$ and the decoder
together. Its loss $L(q)=9(1-\sqrt{1-2q+2q^2})/50$ is strictly below the
fixed minimum when $p_0p_1h^2>0$. Then `improvement` gives an attainable
two-mode loss strictly below $L(q)$. For $s=p_0p_1h^2$, `leading` gives
$9s/50\le L(q)\le 9q/50$ and $q-s=q^2\le4s^2$. The fixed and one-mode minima
share the coefficient $9p_0p_1/50$ of $h^2$. The optimum over arbitrary
isometric encoders remains open.

The [checks](../../scripts/physics/MarkerOptimum.lean) include fair routes with
marker inner product $3i/5$ giving minimum $9/500$, a one-dimensional
register with a phase difference, and a signed code where omitting the
absolute values gives the wrong joint optimum.

For the binary discrimination formula see [Herzog and Bergou, Eq. 27 at
$d=1$](https://arxiv.org/pdf/quant-ph/0403124#page=4). For general
fixed-encoder recovery by semidefinite programming see [Fletcher, Shor
and Win](https://arxiv.org/abs/quant-ph/0606035). Both the decoder
bound and attaining discrimination test here are proved in Lean.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG.Physics.MarkerOptimum
caffeinate -i lake env lean scripts/physics/MarkerOptimum.lean
~~~

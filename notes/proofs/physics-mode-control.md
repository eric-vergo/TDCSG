# The optimal two-mode encoder and joint decoder

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Keep the first eight columns of the [reflected 27-row code](physics-marker-tilt.md)
fixed. Vary the two real unit pairs $(u,v)$ and $(b,c)$ on the difference
and sum of the last two columns. Allow **any complete finite joint decoder**
on the marker and all 27 receiver rows. The loss is entanglement infidelity
for the maximally mixed ten-dimensional input.

For route probabilities $p_0,p_1$ and unit pure markers with absolute
overlap $h$, put $s=p_0p_1h^2$, $q=(1-\sqrt{1-4s})/2$, $r=1-2q$ and
$K=8\sqrt{1/2}$. The [fixed-pair decoder theorem](physics-marker-optimum.md)
reduces the minimum to $1-F/100$ evaluated at the four absolute amplitudes,
where
$$
F=(K+b+u)^2+(1-q)(K+c+v)^2+q(K+c-v)^2.
$$

## An exact specification

[ModeControl.Best](../../TDCSG/Physics/ModeControlBasic.lean) requires two
unit vectors and multipliers $\mu,\nu\ge K-1$ satisfying
$$
\mu(u,v)=(K+b,r(K+c)),\qquad \nu(b,c)=(K+u,K+rv).
$$
For the scalar problem on $0\le q\le1$, [existsUnique_best and best_iff](../../TDCSG/Physics/ModeControlMaximum.lean)
prove that exactly one quadruple solves these equations and that they
characterize the maximum. Compactness gives existence of a maximum. Fix
either unit vector and optimize the remaining linear form by normalization.

For physical markers $q\le1/2$. Now $u,b,c>0$ and $v\ge0$. Also
$(\mu\nu-1)(b-c)=4q(1-q)(K+c)$, so $b>c$ whenever $q>0$.
[isLeast_family and attain_iff](../../TDCSG/Physics/ModeControl.lean)
give the attained minimum over the entire family and all optimizing
amplitudes, up to independent signs. A marker test with sector and sign
correction suffices. No uniqueness of the decoder is required.

Write $e$ for this minimum and $L(q)=9(1-\sqrt{1-2q+2q^2})/50$ for
the optimized one-mode loss. The same file proves in `Best.single_gap` and
`leading`
$$
\frac{q^2}{1000}\le L(q)-e\le\frac{23q^2}{100},
\qquad |e-9s/50|\le s^2/5 .
$$
Thus optimizing the second mode gives a strict improvement of fourth
order in overlap at fixed positive priors. For the lower bound on the
gain, one symmetric update suffices. For the upper bound evaluate the
residual at equal amplitudes with $\mu=9-8q$ and $\nu=9-q$.

## Computation and checks

[residual and Best.gap](../../TDCSG/Physics/ModeControlBasic.lean)
certify a proposed unit quadruple $w$. Let $R$ contain the four right
sides minus left sides of the multiplier equations. For any competitor
$w+D$, the difference in score is at most
$2R\cdot D-(K-2)\lVert D\rVert^2$. Completing squares bounds any possible
gain by $\lVert R\rVert^2/(K-2)$. When $R=0$, the loss in score is at
least $(K-2)\lVert D\rVert^2$. The physical version `joint_gap` applies this
penalty to absolute amplitudes and divides it by 100.

[step_bound and Best.tendsto](../../TDCSG/Physics/ModeControlIteration.lean)
justify alternating normalization of the two right sides. Start from any
unit $(b,c)$. Normalize the first vector, then use the resulting $(u,v)$
to normalize the second. Each update contracts Euclidean distance by a
factor at most $1/(K-1)$, so each full step has factor at most
$1/(K-1)^2$. Both pairs converge.

The [Lean checks](../../scripts/physics/ModeControl.lean) cover deterministic
scalar tests $q=0,1$, orthogonal markers, signs and the tie $q=1/2$.
At the tie $(u,v)=(1,0)$ and $(b,c)$ is proportional to $(K+1,K)$.
For fair routes and markers $(1,0),(3i/5,4/5)$, the error is $q=1/10$.
`certificate` uses rational unit pairs with squared residual below
$3\cdot10^{-17}$. The theorem `complex_pair` certifies
$$
0.016958223116560597 < e < 0.016958223116560598 .
$$

For context, [Fletcher, Shor and Win](https://arxiv.org/abs/quant-ph/0606035)
optimize recovery at fixed encoding, and [Reimpell and Werner](https://arxiv.org/abs/quant-ph/0307138)
study iterative adaptation of encoding and recovery. The convergence proof
here uses the particular two-mode equations. The optimum over arbitrary
isometric encoders remains open. One test is to move weight from an early
column into a vacant reflection-fixed row and compare with this minimum.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG.Physics.ModeControl
caffeinate -i lake env lean scripts/physics/ModeControl.lean
~~~

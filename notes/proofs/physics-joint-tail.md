# Two erased registers and one encoder

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A qutrit stored in three qubits can leave the first qubit in a
prescribed basis state, or the second in a prescribed basis state.
Each prescription separately costs zero, yet any single encoder
pays at least $2/3$ in combined error by the basis estimate.
Even choosing both erased states freely costs more than $0.81$ by
the [qubit purity estimate](physics-qutrit-gap.md).
The general bound $3-\sqrt{1+8c/K}$ depends only on the logical
dimension $K$ and the dimension $c$ retained by both cuts.

## Model and spectral tests

Encode a $K$-dimensional input isometrically into $ABC$, with a
maximally entangled reference $I$ of dimension $K$. The two known
erasures lose $A$ or $B$ respectively. Both retain $C$ of dimension
$c$. There is no motion, extra channel or decoder in this test.
Write $D_A$ for the full marginal on $AI$, $T_A=σ⊗1_I/K$ for a
prescribed product target, and $e_A=‖D_A-T_A‖_1$ for the **unhalved**
trace norm. Define $D_B,T_B,e_B$ similarly with erased state $τ$.
Both targets are positive with trace one. Put $E=e_A+e_B$ and $q=c/K$.

Let $L_s$ be the sum of the largest $s$ eigenvalues, including
multiplicities. [measurement and spectral](../../TDCSG/Physics/JointTailBasic.lean)
prove, for any rank-$t$ projection $J$ specified by a subset of a
unitary basis on $B$,

$$
E/2 ≥ \operatorname{tr}(Jτ)-L_{tc}(T_A),
\qquad E/2 ≥ L_t(τ)-L_{tc}(T_A).
$$

The mass measured on $B$ differs from its target by at most $e_B/2$.
As a substate of $D_A$ it has rank at most $tc$, since only the
selected $B$ labels and the $c$ common survivors remain. The
[one-cut rank estimate](physics-memory-tail.md) and the positive
remainder bound this mass by $L_{tc}(T_A)+e_A/2$. This uses the same
encoder on both cuts and retains every reference entry.

Taking $t=1$ in both directions gives
$E≥2(1-q)\max(‖σ‖_{\rm op},‖τ‖_{\rm op})$ by `operator_bound`.
For basis targets [separate and basis_bound](../../TDCSG/Physics/JointTail.lean)
give the strict separation whenever
$c<K≤c\min(\dim A,\dim B)$. An injection of the logical labels into
one cut's survivors realizes that cut's zero tail, even on
off-diagonal entries. At $K=c$ a common injection into $C$ works for both.

## Iterating a threshold

For $F_σ(s)=\sum_i(λ_i(σ)-s)_+$ and $s≥0$, measure all eigenvalues of
$τ$ above $qs$. The head of $T_A$ is at most $tqs+F_σ(s)$ since
$F_{T_A}(s/K)=F_σ(s)$. Thus $F_τ(qs)≤F_σ(s)+E/2$ and conversely
with the cuts exchanged. Starting at the larger operator norm $s$,
both excesses vanish. At $q^m s$ they are bounded by $mE/2$.
The state on the smaller register, of dimension $d$, has excess at
least $1-dq^m s$. For $q<1$ this gives, at every integer $m≥0$,

$$
2 ≤ E\left(m+\frac{dq^m}{1-q}\right).
$$

[transfer, power_bound and log_bound](../../TDCSG/Physics/JointTailPower.lean)
include the choice $m=⌈\log d/(-\log q)⌉$ when $0<q<1$.
For the qutrit $m=2$, $q=2/3$, $d=2$ give $E≥3/7$.

## A bound independent of the erased dimensions

[Purification](../../TDCSG/Physics/JointTailPurify.lean) gives
$E≥4-2\sqrt{2+2q}$. Write $X$ for the normalized encoder array
reshaped on each cut. On the first cut choose a rectangular
contraction $U$ with $XU^*=\sqrt{D_A}$. The comparison
$Y=\sqrt{T_A}U$ has Frobenius norm at most one and
$\Re⟨X,Y⟩≥1-e_A/2$ by the
[finite Powers–Størmer inequality](../../TDCSG/Physics/JointTailPurifyBasic.lean).
Construct $Z$ on the other cut in the same way. Move each local square
root to the opposite contraction. In matrix coordinates the right
factor uses the transpose. Each transferred array has squared norm
at most $c/K$, hence [cross](../../TDCSG/Physics/JointTailPurifyOverlap.lean)
gives $\Re⟨Y,Z⟩≤q$. Now $2-E/2≤‖Y+Z‖≤\sqrt{2+2q}$.

## Reducing the squared norm

For $q<1$, [clip_bound](../../TDCSG/Physics/JointTailClip.lean) strengthens
the dimension-independent estimate to

$$
E ≥ 3-\sqrt{1+8q}.
$$

On either cut write $D=XX^*$, $T=R^2$ with $R≥0$, and
$δ=‖D-T‖_1/2$. For the positive and negative parts $P,Q$ of $D-T$,
put $U=D+Q=T+P$ and take the Hermitian generalized inverse $G$ on
its support. [Clip.comparison](../../TDCSG/Physics/JointTailClipBasic.lean)
uses $L=RGX$, $Y=RL$. From $GTG≤G$ and $X^*GX≤1$ it follows that
$L$ is a contraction. Thus the same cross estimate applies.

The identity $UGX=X$ gives $X-Y=PGX$. Since $UGP=P$ and $PQ=0$,

$$
\Re⟨X,X-Y⟩=\Re\operatorname{tr}(DGP)=\operatorname{tr}P=δ,
\qquad
‖X-Y‖^2=\operatorname{tr}(PGDGP)≤\operatorname{tr}(PGP)≤δ.
$$

Hence $\Re⟨X,Y⟩=1-δ$ and $‖Y‖^2≤1-δ$. Using these comparisons
on both cuts gives $u=2-E/2≤‖Y+Z‖≤\sqrt{u+2q}$. Solving the
quadratic for $u≥0$ proves the claim, which also holds for $u<0$.
All steps allow singular targets.

## Context and replay

See [Grassl, Huber and Winter](https://arxiv.org/abs/2010.07902) on
entropic Singleton bounds and [Powers and Størmer](https://doi.org/10.1007/BF01645492)
on the square-root estimate. The common-dimension factor $c/K$
also appears in the decoder projector argument of
[Kondra et al., Lemma S4](https://arxiv.org/pdf/2608.01308#page=14)
and the privacy tests of
[Wilde, Lemma 4.3](https://arxiv.org/pdf/2611.32395#page=23).
Those results bound overlaps of pulled-back tests. Here the Lean
proof transfers the two local square roots directly between rectangular
arrays. It needs neither a decoder nor a recovery theorem. The
Powers–Størmer estimate enters the first purification bound.
The stronger bound instead uses the generalized inverse and the
positive and negative parts. Both proofs use the shared overlap estimate.
There is no claim of priority, of sharpness for common encoders, or
of a decoder guarantee for arbitrary inputs. A next test is the
exact minimum over qutrit encoders. For reflected routes, the
physical environment must retain the route in a common isometric model
before assigning a shared survivor dimension.

The [checks](../../scripts/physics/JointTail.lean) include a complex phase
distinguishing transpose from adjoint, separate exact encoders,
a simultaneous zero at the boundary and public axiom checks.

~~~sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build TDCSG.Physics.JointTail TDCSG.Physics.JointTailClip
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean scripts/physics/JointTail.lean
~~~

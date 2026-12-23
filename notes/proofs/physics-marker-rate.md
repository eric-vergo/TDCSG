# How a route marker changes the recovery error

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On the [reflected 27 rows](physics-single-swap.md), encode ten logical
dimensions by an arbitrary complex isometry. Route $r$ has probability
$p_r=|a_r|^2$ and appends a unit vector $v_r$ to the packed output.
Write $p_*=\min(p_0,p_1)$ and $h=|\langle v_0,v_1\rangle|$.
The decoder can act jointly on both registers, with any finite number
of branches and trace preservation on the full space.

[MarkerRate.bounds](../../TDCSG/Physics/MarkerRate.lean) proves that
the infimum of entanglement infidelity on the maximally mixed input obeys
$$
\frac{p_*h^2}{14400}\le \inf\delta\le\frac9{50}p_*h^2.
$$
Both bounds include zero route probabilities and $h=0,1$.
With both routes present, `zero_iff` characterizes vanishing infimum
by orthogonality. The [script](../../scripts/physics/MarkerRate.lean) also checks
the [earlier bounds](referee-report-cost-flags.md#error-at-dimension-ten).

## Lower bound

For erased bit one let $F,G$ be the two **unweighted** loss matrices
after encoding. The [mass inequality](../../TDCSG/Physics/MarkerRateMass.lean)
gives $\|F\|_F^2+\|G\|_F^2\ge1$. Every row outside $00$ occurs at
least once, and the nine rows inside have mass at most one each.
[Both signs](../../TDCSG/Physics/MarkerRateLower.lean) $F\pm G$ have
rank at most nine. Fixing the last diagonal pair breaks the single
representative certificate.

Let $M^0=M-\operatorname{tr}(M)I/K$. For $B$ of rank below $K$,
[the rank estimate](../../TDCSG/Physics/MarkerRateRank.lean) applied to
$B^*B$ gives $\|B\|_F^4\le K(K-1)\|(B^*B)^0\|_F^2$.
Combining both signs by the parallelogram identity costs a factor two
against the sum of the four squared centered Gram norms.

Stack the decoded matrices of each branch as $X_i$, with $i$ the
route. Replacing each block by its trace times $I/K$ gives $C_i$.
Both stacks are [contractions](../../TDCSG/Physics/MarkerRateContraction.lean).
Put $e_i=\|X_i-C_i\|_F^2$. By [decoder completeness](../../TDCSG/Physics/MarkerRateGram.lean)
the mixed Gram is multiplied by $\langle v_i,v_j\rangle$.
Subtracting $C_i^*C_j$ and centering gives
$$
h^2\|(B_i^*B_j)^0\|_F^2\le2(e_i+e_j),\qquad (B_0,B_1)=(F,G).
$$
The four bounds sum to $8(e_0+e_1)$. The weighted defects across
both bits sum to $K\delta$. Thus `lower_of_signed_rank` has factor
$16K^2(K-1)$ and the squared mass deficit of the opposite diagonal.

## Guessing the route first

[The explicit encoder](../../TDCSG/Physics/MarkerRateCode.lean) puts
half the mass of each column on each erased bit. Two orthogonal
receiver images carry the message. Only the true route in the second
image exchanges columns eight and nine, numbered from zero.
[Conditional correction](../../TDCSG/Physics/MarkerRateGuess.lean)
on a wrong guess therefore scores $(10^2+8^2)/2=82$ out of 100.
For any rank-one measurement resolving the identity on the marker
space and any guess rule, [guess_infidelity](../../TDCSG/Physics/MarkerRateFrame.lean)
gives **exactly** $9q/50$ for guess error $q$.
[Testing the more probable marker](../../TDCSG/Physics/MarkerRateUpper.lean)
gives $q=p_*h^2$.

With fair routes and markers $(1,0)$ and $(3i/5,4/5)$, that test
gives $\delta=81/2500$. The ray $((9+3i)/10,(-1+3i)/10)$ gives
$q=1/10$ and $\delta=9/500$, a strict improvement. Both procedures
measure the marker first.

## Next test for the fixed encoder

`SignTest` and `FixedOptimum` in the [script](../../scripts/physics/MarkerRate.lean)
are staged propositions. `rotated_sign` checks the first on the complex
pair. Write $H=p_0v_0v_0^*-p_1v_1v_1^*$ and
$t=\sqrt{1-4p_0p_1h^2}$. For $t>0$ test the self-adjoint involution
$J=(2H-(p_0-p_1)I)/t$ on the marker span, extended by identity.
Resolve $(I\pm J)/2$ into rank-one outcomes. The predicted error is
$9(1-t)/100$. Test $t=0$ separately with a constant guess.

For the joint converse, work in the $9+1$ eigenspaces of the logical
swap. In the second image of the code, insert each eigenvector before
the decoder isometry and project back onto it afterwards. The nine
contractions for the positive modes sum to $W$. The negative mode gives $Z$.
Test the cross term against $JH\ge0$ to prove
$p_0\|(W+Z)v_0\|^2+p_1\|(W-Z)v_1\|^2\le82+18t$.
This step would compare all joint decoders on that encoder. The
sharp coefficient over variable encoders, the worst-case trace
distance and quantitative pruning on the larger crop remain separate.

For related settings see [Knill and Laflamme on recovery](https://arxiv.org/abs/quant-ph/9604034),
[Fanizza, Kianvash and Giovannetti on nonorthogonal flags](https://arxiv.org/abs/1911.01977)
and [Herzog and Bergou, Eq. 3, on binary discrimination](https://arxiv.org/pdf/quant-ph/0403124#page=2).

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.MarkerRate
lake env lean scripts/physics/MarkerRate.lean
~~~

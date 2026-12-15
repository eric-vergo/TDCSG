# A qutrit in three qubits

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For one isometry from a qutrit into three qubits, the [two erased-reference
errors](physics-joint-tail.md) obey

$$
x+y\;≥\;u=\frac{\sqrt{401}-3}{21}\;>\;\frac{81}{100}.
$$

The [Lean theorems](../../TDCSG/Physics/QutritGap.lean) are
`JointTail.qutrit_root` and `qutrit_gap`. They imply the strict
[$2/3$ test](referee-report-joint-tail.md#stronger-qutrit-test-written-argument)
by a different argument. The exact minimum remains open.

## Model

An isometry $V:I→ABC$ acts on half of a maximally entangled input.
The erasures lose $A$ or $B$, with $C$ kept on both cuts. For $K=|I|$,
let $D_A$ be the marginal on the erased qubit and the full reference,
$M_A=\operatorname{tr}_I D_A$, and $T_A=σ⊗1_I/K$. Write
$x=‖D_A-T_A‖_1$ and $a=\operatorname{tr}M_A^2$ for the **unhalved**
trace error and the actual erased output purity. Define $D_B,M_B,T_B,y,b$
likewise with target $τ$. Both targets are arbitrary positive matrices of
trace one. There is no motion or extra channel. The estimate concerns
decoupling on this reference input. It makes no assertion about a
decoder's fidelity on all inputs.

## How the cuts constrain one another

The [purity argument](../../TDCSG/Physics/QutritGapPurity.lean) starts
in arbitrary finite dimensions. Put $c=|C|>0$ and $q=c/K$.
`purity_transfer` and `joint_purity` give

$$
\frac b c ≤ \frac a K + \frac{x^2}{2},
\qquad
2(1-q^2)\frac a c ≤ qx^2+y^2.
$$

The complementary marginal on $BC$ has purity $\operatorname{tr}D_A^2$
by cycling the two rectangular Gram factors. Tracing out $C$ multiplies
purity by at most $c$. To see the transfer, use the square identity

$$
\operatorname{tr}(D_A-T_A)^2
=\operatorname{tr}D_A^2-\frac a K+\frac{\operatorname{tr}(M_A-σ)^2}{K}.
$$

Its left side is at most $x^2/2$ because the positive and negative
parts each have trace $x/2$. Interchanging the cuts eliminates $b$.
The same square identity applied to the complementary marginal with
its own reduced state gives the partial trace estimate.

For the qutrit, `qubit_transfer` gives a second inequality. Write
$D_B-T_B=P-Q$ with orthogonal positive parts of trace $t=y/2$.
Then $\operatorname{tr}Q^2≤\operatorname{tr}(QT_B)$ by positivity of
$\operatorname{tr}(QD_B)$. Put $L=\operatorname{tr}_I Q$ and
$R=L-t1_B/2$. Expanding the nonnegative sum

$$
\operatorname{tr}(M_B-τ+R/2)^2+
\tfrac13\operatorname{tr}(M_B-1_B/2-3R/2)^2
$$

and using $\operatorname{tr}L^2≤t^2$ bounds
$\operatorname{tr}(Lτ)-\operatorname{tr}(M_B-τ)^2$
by $b/3-1/6+t/2+t^2/2$. Apply the square identity on the second
cut, with $\operatorname{tr}(QT_B)=\operatorname{tr}(Lτ)/3$.
Combining the result with $b≤2a/3+x^2$ gives `qutrit_joint`,

$$
a-\tfrac89 b+\tfrac19 ≤ \tfrac7{12}y^2+\tfrac16y,
\qquad
\tfrac{11}{27}a+\tfrac19 ≤ \tfrac89 x^2+\tfrac7{12}y^2+\tfrac16 y.
$$

## Why the smaller error cannot hide in a mixed target

Order the cuts so $x≤y$. If $λ$ is the smaller eigenvalue of $σ$,
then $D_A$ has rank at most four in dimension six. Each missing
direction costs at least $2λ/3$ by `rank_min_bound`. Thus $λ≤3x/4$.
The mass of $M_A$ in the corresponding eigenvector is at most
$λ+x/2≤5x/4$ by `erased_ray_le`. The two diagonal squares alone give
`qubit_purity`,

$$
a≥1-5x/2+25x^2/8\quad (x≤2/5).
$$

If $x+y<u$, then $x<u/2<41/100$. Substitute $y<u-x$ into
`qutrit_joint`, using the displayed purity bound up to $2/5$ and
$a≥1/2$ above it. The left side minus the resulting upper bound is
concave on each interval. At zero it vanishes by
$7u^2/12+u/6=14/27$. At $2/5$ and $41/100$ it is positive, a
contradiction. A next test is to bound $b$ more tightly when $x$ is
small by using the rank of the part selected by one direction on $B$.

## Context and replay

For the Hilbert–Schmidt estimate under partial trace see
[Rastegin, equation (3.7)](https://arxiv.org/pdf/1202.3853#page=4).
For the maximally entangled input in an exact Singleton bound see
[Grassl, Huber and Winter, Section II](https://arxiv.org/pdf/2010.07902#page=2).
The Lean proof derives its inequalities directly. The
[checks](../../scripts/QutritGap.lean) include a nonreal transpose
test, an exact first cut with unrestricted second target and the case
$K=c$. The printed axioms are `propext`, `Classical.choice` and `Quot.sound`.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.QutritGap
lake env lean scripts/QutritGap.lean
~~~

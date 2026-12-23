# Referee report on the perfect qutrit cut

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The sharp one-perfect-cut boundary and the unique fixed-encoder optimizer
check. `JointTail.err` is the **unhalved** trace norm of the erased output
and the full three-dimensional reference, at the normalized maximally
entangled input. Its comparator is $\sigma\otimes I_3/3$. The two errors
use one isometry into three qubits and two positive semidefinite trace-one
targets. `other` exchanges the first two outputs. These claims concern
reference decoupling. A worst-input decoding guarantee requires a different
argument. [Error definition](../../TDCSG/Physics/JointTailBasic.lean)

`Perfect.second_pure` forces the perfect-cut target to be pure, since its
reference product has rank at most four. `factor` retains the entire
opposite marginal, `exists_frame` chooses Schmidt coordinates for the
missing line, and `Frame.difference` uses the transpose on the input
reference index. The scaled test has square $L^2I$ and pairing $L(1+L)$,
where $L^2=5+8st$. `trace_test` and `product_iff` give equality only at the
stated target. The frame in `envelope` is chosen before all first-cut
targets. The global optimum $(1+\sqrt5)/3$ requires $st=0$ and that target.
`packed_isometry`, `packed_perfect`, and `packed_optimum` realize each
Schmidt pair. `qutrit_perfect_other` exchanges the cuts and
`qutrit_perfect_isLeast` includes attainment. [Proof note](physics-qutrit-perfect.md)

I replayed both author scripts and checked both public import paths. Fresh
examples from `TDCSG.Physics.QutritPerfect` recovered the pure optimizers
at both product orientations, strict suboptimality of the wrong pure
target, the exchanged bound, and the balanced value $4/3$ uniquely at
$I_2/2$. The scripts also checked the suboptimal marginal with first weight
$2/3$, a complex coherent competitor, and first weight $106/175$ at
$(s,t)=(3/5,4/5)$. The listed core declarations and block checks use only
`propext`, `Classical.choice`, and `Quot.sound`.

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build +TDCSG.Physics.QutritPerfect
lake env lean TDCSG/Physics/QutritPerfect.lean
lake env lean scripts/physics/QutritBlocks.lean
lake env lean scripts/physics/QutritPerfect.lean
```

The current routing distinguishes the exact boundary from the open
global two-cut minimum. `qutrit_root` gives a lower bound for the sum in
that wider domain. The role now specifies the fixed tracial reference and
the older map discussion points to the full proof. The sharp pure-cut
result also supplies an endpoint for the proposed linear stability
bound. Exact hidden-route recovery concerns every logical matrix unit,
so its dimension counts require separate estimates.
[Routing](../planning/research-agents.md) · [Synthesis](separation-synthesis.md)

## Check of the proposed split family

The two `QutritSplit` propositions in the author script typecheck. I
proved the split isometry and the scalar inequalities in scratch Lean.
Here is a written check of the remaining norm and uniqueness argument.
For $b=\sigma_{11}$, the first scaled difference has a pair on
$(0,2),(1,1)$ with diagonal $b,u^2-b$ and off-diagonal $u$. The other
four diagonal entries at $(0,0),(0,1),(1,0),(1,2)$ are
$b,b-u^2,-b,-b$. Let $g=\sqrt{u^4+4u^2}$. Test the pair with
$\begin{pmatrix}-u^2&2u\\2u&u^2\end{pmatrix}/g$ and the singletons with
signs $+,-,-,-$. The test squares to one. Its trace pairing is
$u^2+g+2b(1-u^2/g)$, independent of the target coherence. It is strictly
above $u^2+g$ for $b>0$. At $b=0$, positivity forces the off-diagonal
entries of $\sigma$ to vanish. The pair then has eigenvalues of opposite
sign with gap $g$, and the only nonzero singleton is $-u^2$. This gives
the unique optimum $(u^2+g)/3$. Exchanging $u,v$ gives the second optimum.
Each is below the one-perfect-cut value in the strict interior, and their
sum exceeds it by $z\sqrt{z^2+4}>\sqrt5\,z^2$ for $0<z<1$, applied to
$z=u,v$. This verifies the proposed comparisons for this family by a
written norm argument. A next test is to formalize the witness and try
encoders in which two columns vary coherently.

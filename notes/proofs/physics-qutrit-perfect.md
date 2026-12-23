# The cost of a perfect erasure cut

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a qutrit encoded isometrically into qubits $ABC$, suppose erasing
$B$ leaves it exactly decoupled from the maximally entangled reference.
The least possible error on $A$ is
$$
\boxed{\frac{1+\sqrt5}{3}}.
$$
[Lean](../../TDCSG/Physics/QutritPerfect.lean) proves the lower bound in
`JointTail.qutrit_perfect`, the exchanged bound in `qutrit_perfect_other`
and attainment in `qutrit_perfect_isLeast`. The same encoder serves both
cuts. Both targets are arbitrary density matrices. As in the
[two-cut model](physics-joint-tail.md), error is the **unhalved** trace
norm of the erased-reference difference from the target tensored with
$I_3/3$. This tests a single reference input. It gives no decoder or
uniform fidelity guarantee.

## What fixes the optimum

[Perfect.factor](../../TDCSG/Physics/QutritPerfectFactor.lean) removes
the fixed ray of $B$ without changing any first-cut reference entry.
The remaining three-plane in $AC$ misses one line. Choose a unit normal
$s|00\rangle+t|11\rangle$ in [Schmidt bases](../../TDCSG/Physics/QutritPerfectSchmidt.lean),
where $s,t≥0$ and $s^2+t^2=1$.
[Perfect.envelope](../../TDCSG/Physics/QutritPerfectBound.lean) chooses
these coordinates before quantifying over the first target. In these
coordinates the exact minimum and unique minimizing density are
$$
x_* = \frac{1+\sqrt{5+8st}}3,
\qquad
σ_* = \operatorname{diag}(u,1-u),
\qquad 2u=t^2+\frac{t}{s+t}.
$$
Global equality requires $st=0$ and this target. At $s=0,t=1$ the
columns $001,100,000$ in $ABC$ order attain equality with both erased
targets $|0\rangle\langle0|$. The family `Perfect.packed_optimum` realizes
the whole curve.

## How Lean checks the norm

[Frame.difference](../../TDCSG/Physics/QutritPerfectPlane.lean) carries
three times the physical difference to the
[two blocks](physics-qutrit-gap.md#if-one-cut-is-perfect), using the
transpose of the input basis change on the reference. Put $h=s+t$,
$L=\sqrt{1+4h^2}$ and write $H$ for the
[scaled test](../../TDCSG/Physics/QutritPerfectBlocks.lean) with $H^2=L^2I$.
Its trace pairing with the scaled difference $Δ$ is $L(1+L)$.
[trace_test](../../TDCSG/Physics/QutritPerfectTest.lean) bounds this
by $3Lx$, with equality exactly when $HΔ$ is positive semidefinite.
Hermiticity then forces commutation. Two entries of the commutator
determine both the off-diagonal zero and $u$.

For sufficiency the [positivity certificate](../../TDCSG/Physics/QutritPerfectTarget.lean)
writes $2HΔ$ at the optimizer as $Z(LI+H)Z^*$ plus a diagonal remainder,
where $Z=\operatorname{diag}(s,0,t,0,t,s)$. In each active pair the
remainder is $zL(L-hz)/h$ on both entries, for $z=s$ or $t$. The unused
entries contribute $2Lu,2L(1-u)$. All terms stay nonnegative at the
endpoints. For background see Watrous on the
[Schmidt decomposition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.double.pdf#page=20)
and [trace-norm duality, Eq. 1.182](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=42).

## Tests and open question

The [Lean checks](../../scripts/physics/QutritPerfect.lean) disprove choosing the
actual erased marginal as the optimal target. In the product example its
first weight is $2/3$, strictly suboptimal. A nonreal pure competitor
also fails. At $(3/5,4/5)$ the unique first weight is $106/175$.
At $s=t$ only $I_2/2$ attains $4/3$.

Whether **two positive errors** can attain or beat the one-perfect-cut
optimum remains open. The [purity bound](physics-qutrit-gap.md) still applies.
Two proposed tests are typechecked as propositions only in the script.
For $u,v>0$ with $u^2+v^2=1$, use columns
$|001\rangle,u|100\rangle+v|010\rangle,|000\rangle$.
`QutritSplit.test` proposes errors $f(u),f(v)$ at the two zero-bit targets,
where $f(z)=(z^2+z\sqrt{z^2+4})/3$. It asks whether each falls below
the perfect-cut threshold while their sum stays above.
`QutritSplit.freeTargets` asks whether this sum is minimal for that
encoder, uniquely at the two zero-bit targets.
The [written proof](referee-report-perfect.md#check-of-the-proposed-split-family)
uses a signed test on the active pair and four other signs chosen to
penalize moving the target. It gives the proposed errors and their
unique minimizers, with sum strictly above the perfect-cut optimum
in the interior. Test the effect of moving two columns together.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.QutritPerfect
lake env lean scripts/physics/QutritPerfect.lean
lake env lean scripts/physics/QutritBlocks.lean
~~~

The audited theorems use only `propext`, `Classical.choice` and `Quot.sound`.

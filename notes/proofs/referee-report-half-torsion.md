# Independent review of half-weight recovery and seventh roots

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

Both proofs pass. The twelfth-root count is a separate experiment.
Sixteen entries suffice for the two groups of order 49. Minimality remains open.

## One real reading

[Half.kernel_eq_iff and Half.series_eq_iff](../../TDCSG/Continuation/HalfCertificate.lean)
recover the entire Dirichlet character row up to one global conjugation.
Each row independently takes zero or fourth roots, or zero or sixth roots.
The moduli are positive and may differ. I checked the mixed case at levels
5 and 14. Fresh examples distinguish the principal rows at 1 and 2 and
identify those at 2 and 4. Thus the reading need not determine the modulus.

The kernel checks all eight sign and alphabet cases in `exhaust`.
For levels above one with at least one nonzero value at two, `early_kernel`
forces equal signs at $-1$ and agreement of the first six traces.
The step to all indices in `rigid` also uses both carry laws for arbitrarily
long prefixes. When both values at two vanish the even-level theorem applies.

[Half.replay](../../TDCSG/Continuation/HalfCertificateCount.lean) gave
**512 at 23 and zero at 24**. These count ordered prime assignments for
opposite signs with twelfth roots and zero, excluding simultaneous zeros
at two. The count uses no conjugation quotient. A proof for that alphabet
still needs a sound reduction to the two trace coordinates and an argument
for equal signs. Exact recovery supplies no noise bound.

## Shared table entries

[TorsionCost.seven](../../TDCSG/Physics/TorsionCost.lean) uses nine ordered
states with repetition and 5 row, 6 column and 5 difference edges.
The compatible assignments have two free group labels, nine independent
replica labels and one displacement satisfying $7d=0$. The normalization
cancels every factor except the displacement count. `seven_eq` allows any
finite group and any nonempty finite replica set.

I checked `seven_separation` with two replicas. The values are 7 for
$\mathbb Z/49$ and 49 for $(\mathbb Z/7)^2$. On the same groups all
projection word traces agree by `trace_word`. With one replica the
tetrahedron and hexagon contractions also tie. A lower bound would
need to exclude every cheaper graph, beyond those two controls.

## Verification

I built the targets below, rechecked all eight source files with Lean
and ran fresh examples through the public imports. Axiom checks on
`exhaust`, `early`, `encode`, `prefix_of_kernel`, `early_kernel`, `rigid`,
both recovery theorems and both seventh-root theorems used only
`propext`, `Classical.choice` and `Quot.sound`. The replay uses `#eval`.

```sh
lake build TDCSG.Continuation.HalfCertificate TDCSG.Continuation.HalfCertificateCount TDCSG.Physics.TorsionCost
lake env lean --stdin <<'LEAN'
import TDCSG.Continuation.HalfCertificate
import TDCSG.Continuation.HalfCertificateCount
import TDCSG.Physics.TorsionCost
open TDCSG.Continuation.RealThermal.Half TDCSG.Physics.TorsionCost
#print axioms kernel_eq_iff
#print axioms series_eq_iff
#print axioms seven_eq
#print axioms seven_separation
#eval replay
LEAN
```

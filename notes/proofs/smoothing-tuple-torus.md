# Forward torus closure and simultaneous twists

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Import `TDCSG.Smoothing.TupleTorusMotion`. A finite turn vector
$a$ is measured in revolutions. A phase vector $b$ lies in the closure
of the nonnegative multiples of $a$ modulo one exactly when
$k\cdot b\in\mathbb Z$ for every integer vector $k$ with
$k\cdot a\in\mathbb Z$.

## Lean results

- `UnitAddTorus.mem_closure_range_nsmul_iff` gives the criterion in
  characters. `mem_closure_range_nsmul_coe_real_iff` uses real
  representatives. The proof identifies the forward and integer closures
  by compact recurrence. It integrates the difference of a test function
  and its translate over the closed cyclic subgroup. Translation by the
  generator handles each nontrivial restricted character, and uniform
  density of the Fourier span extends the identity to all continuous
  tests. A continuous function separating two distinct cosets then
  forces the target to lie in the subgroup.
- `closure_range_iterate_twist` gives the exact closed orbit of a common
  repeated twist, including rational and resonant turn vectors. With
  continuous profiles injective on the positive ray, if the seeds are
  off one center and their turns there are rationally independent together
  with one, the closed orbit contains a whole product of circles.
  `denseRange_forwardWord_of_left_no_relation` and
  `denseRange_forwardWord_of_right_no_relation` apply product
  propagation. `denseRange_forwardWord_of_mem_closure` also applies
  when independence is established at a tuple in the closed forward orbit.
- `exists_twist_orbit_curve_of_notMem_turn_span` gives a continuous
  curve through the current tuple that sweeps one coordinate's circle
  and fixes any selected coordinates whose turns, together with one,
  do not rationally span the moving turn. The proof takes a rational
  linear functional on the quotient by that span. The irrational-turn
  corollary takes the selected set empty. `mapsTo_twist_neg_of_isClosed`
  gives inverse invariance of any closed set that is forward invariant.

The torus criterion is the cyclic case of the classical closed-subgroup
form of Kronecker's theorem. The Lean proof uses Mathlib's Fourier
density theorem and compact recurrence in place of a Lie group
classification. [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Kronecker_theorem) · [Meinrenken, *Lie Groups and Lie Algebras*, Theorem 9.3](https://www.math.utoronto.ca/~mein/teaching/LectureNotes/lie.pdf#page=60)

## Checks

```sh
LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file lake build TDCSG.Smoothing.TupleTorusMotion
LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file lake env lean scripts/smoothing/TupleTorus.lean
```

The script checks that the resonant vector $(\sqrt2,2\sqrt2)$ can approach
every point $(s,2s)$ modulo one and misses $(0,1/2)$. It checks continuous
angular motion of one seed with another fixed at an integer turn.
For the actual squared-radius logistic profile
$f(r)=1/(2(1+\exp(r^2)))$, it checks the fixed seeds
$r_a=\sqrt{\log(4/a-1)}$ for $a=\sqrt2,\sqrt3$. Their turns are $a/8$.
One common word reaches any pair of prescribed open balls from those
seeds. The axiom checks report `propext`, `Classical.choice` and
`Quot.sound`.

## Remaining steps for arbitrary distinct tuples

Formalize the compact projection argument that combines two angular
curves and Baire category to avoid rational-turn fibers. Then formalize
the pair alignment obstruction under a change of center and the
higher-order finite differences on integer relations. Irrational access
from every seed for the logistic family still uses the written
determinant argument. These steps are in the
[finite configuration proof](smoothing-tuples.md). The density results
here give existence of a common word without a word-length bound.

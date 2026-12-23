# Independent review of the pure-marker and two-mode minima

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The two proof notes and §5.13 of the physics synthesis agree with the
Lean statements. For the reflected 27-row table and the maximally mixed
input of logical dimension ten, `MarkerOptimum.isLeast` gives the fixed
encoder minimum $9q/50$. Here $q=(1-\sqrt{1-4s})/2$ and $s=p_0p_1h^2$,
where $h$ is the absolute overlap of the two unit pure markers and $p_r$
is the squared norm of the normalized route amplitude. The hypotheses
allow zero priors and the full overlap range. [`physics-marker-optimum.md`](physics-marker-optimum.md), [`physics.md`](../physics.md#513-when-do-orbit-counts-give-the-exact-dimension)

The decoder branches are arbitrary complex matrices from the full marker
and receiver to the logical output. Their only decoder constraint is
$\sum_i d_i^*d_i=1$. `traces_le` controls the traces even when individual
decoder branches mix logical modes. `joint_both_lower` uses that bound
on the projections of traces $8,1,1$ and treats the signed change in
the second erased sector via `signed_score`. `optimal_ray` and
`isLeast_both` attain the bound with a marker measurement followed by
sector-dependent correction, including correction of the signs of the
real amplitudes. `isLeast_single` gives the exact one-mode minimum $L(q)$.
[`MarkerOptimumJoint.lean`](../../TDCSG/Physics/MarkerOptimumJoint.lean), [`MarkerOptimum.lean`](../../TDCSG/Physics/MarkerOptimum.lean)

`ModeControl.isLeast_family` optimizes the two signed real unit pairs
with the first eight columns fixed. `existsUnique_best` certifies the
scalar maximum for $0\le q\le 1$. Physical marker error is in $[0,1/2]$,
where `attain_iff` gives the unique optimizing absolute amplitudes.
`joint_gap` charges squared amplitude distance with factor $(K-2)/100$,
for $K=8/\sqrt{2}$. `step_bound` gives factor $(K-1)^{-4}$ for squared
Euclidean distances per full update from unit pairs, and
`Best.iterate_bound` and `Best.tendsto` give the finite-step and limit
claims. The verified bounds are $q^2/1000\le L(q)-e\le23q^2/100$ and
$|e-9s/50|\le s^2/5$, where $e$ is the two-mode optimum. At $q=1/10$
the certificate gives the stated interval of width $10^{-18}$.
[`physics-mode-control.md`](physics-mode-control.md), [`ModeControl.lean`](../../TDCSG/Physics/ModeControl.lean)

Fresh controls through `import TDCSG` show that every finite index type
can be reindexed into the universe used by `costs`. Doubling an attaining
decoder's Kraus matrices gives negative formal infidelity, demonstrating
the role of completeness. The controls characterize zero error and the
half-error tie, and show that the optimizing second antisymmetric entry
vanishes exactly at the tie. They also derive the two-sided bound
$s^2/1000\le L(q)-e\le 23s^2/25$ on the physical gain.
[`MarkerControlReview.lean`](../../scripts/reviews/MarkerControlReview.lean)

The exact minimum and its leading coefficient over all isometric encoders
remain open. `MarkerRate.bounds` gives the wider class bounds. The new
control `vacant_row_encoder` verifies that packing logical weight into
reflection-fixed row 4 gives an isometry outside the two-mode family.
A comparison of its error, or that of a rotation of a column into row 4,
with the certified two-mode minimum would test whether the wider class
improves it. The same reindexing test applies to other finite recovery
models that package decoder branches in a fixed universe.
[`MarkerRate.lean`](../../TDCSG/Physics/MarkerRate.lean), [`MarkerControlReview.lean`](../../scripts/reviews/MarkerControlReview.lean)

The review rebuilt the twelve target modules and both public imports in
an isolated output directory, and ran the existing scripts and fresh
controls against those artifacts. The reported axioms were `propext`,
`Classical.choice` and `Quot.sound`.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/physics/MarkerOptimum.lean
caffeinate -i lake env lean scripts/physics/ModeControl.lean
caffeinate -i lake env lean scripts/reviews/MarkerControlReview.lean
~~~

# Independent checks of three-tap masks and maximal fivefold tables

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The quadratic estimate and the switch classification pass the Lean and written checks under their stated hypotheses. The [independent script](../../scripts/reviews/SensorReview.lean) uses the aggregate `TDCSG` import.

## Three-tap masks

`MaskRight.bound` gives the constant $32(2+\sqrt2)$ for magnitudes $u,u,\sqrt2u$ at arbitrary phases when at least two locations differ. The criterion uses a nonzero displacement to construct a bounded primitive. Its smoothing estimate still allows some of the other steps to have zero displacement. `MaskRight.mask_bound` uses three distinct locations because its mask is a sum over a set. `MaskRight.power_iff` establishes sharpness among natural exponents at mass budget one. The fixed obstruction has finite support and fixes the phases and positions before the proposed linear constant. [Proof article](mask-right.md) · [Lean](../../TDCSG/Walls/MaskRight.lean)

`noncollinear_zero_residual` forces a summable signal to vanish for arbitrary permitted phases at $0,1,i$ when the common smaller magnitude is one and the residual is zero. `coincident_zero_residual` checks the need for location separation with an exactly unit-mass atom. `repeated_no_linear_bound` places both unit weights at $1$ and the larger weight at $0$. The sum of the two unit weights is $\sqrt2$, so an adjacent difference supplies the obstruction even with only two locations.

The unit atom in the specialist script proves the lower bound $1/\sqrt2$ on the uniform quadratic constant. The optimal constant remains open. The proposed extension to all strict triangles still needs a cutoff bound for the inverse kernel on the translation orbit, including multiplicities when different lattice addresses give the same point. The cited inverse-kernel asymptotic treats a single simple zero locally. [Dimers and amoebae, Lemma 4.4 and §4.4.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p06.pdf#page=21)

## Maximal fivefold tables

`SwitchTable.installed_iff` classifies ordered injective tables on the prescribed $2m$ packets for $m>0$, a common radius at least the fivefold necklace radius and one disclosed erasure with arbitrarily large holes. The directed switch order from `center_switches` labels each edge by its coordinate and departing bit and already follows from the centers. `install` works throughout every closed packet and permits repeated rows. The deletion theorem measures adjacent edges cyclically. [Proof article](switch-table.md) · [Lean](../../TDCSG/Walls/SwitchTable.lean)

`Table.install_and_lose` uses initial word $010$, coordinate order $012102$ and the nonempty erasure $\{0\}$. For every allowed radius it installs three distinct sites. Deleting coordinate two collapses exactly edges $2\to3$ and $5\to0$ among adjacent packets. Packets $1$ and $4$ then agree throughout, and their deleted readings differ. `Table.reordered_not_installed` exchanges rows $1$ and $3$ in the same injective table. The first edge now has multiple simultaneous flips, which rules out installation. `Table.installed_with_repeated_rows` checks that the order $001122$ can still be installed with three distinct sites even though it repeats row zero. The classification leaves the least crop radius and realization by exact affine cuts open.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in MaskRight SwitchTable SensorReview; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    scripts/*/"$script.lean"
done
```

Both specialist scripts and the independent checks pass in strict mode. The `#print axioms` commands in `MaskRight.lean` and `SensorReview.lean`, and the supplemental checks obtained by appending `#print axioms` for the eight `SwitchTableChecks` theorems and the switch classification lemmas, report only `propext`, `Classical.choice` and `Quot.sound`. The library build reports existing unused-tactic warnings in the unrelated Eight and Twelve modules.

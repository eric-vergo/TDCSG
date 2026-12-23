# Independent review of the linear crop and phased mask estimate

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Both results passed review. I read the definitions and proofs in the six
library files, rebuilt `TDCSG`, and checked
[`ScaleReview.lean`](../../scripts/reviews/ScaleReview.lean) through `import TDCSG`
before consulting the authors' scripts and notes. Both authors' scripts
then passed strict elaboration. The axiom checks reported only
`propext`, `Classical.choice` and `Quot.sound`.

## Direction 2. Crop size and registration

`LinearCrop.install`, `InstalledInCrop.depth_iff` and
`LinearCrop.common_table` hold at every fixed radius at or above the
fivefold necklace radius. The crop center is arbitrary and the entire
closed crop used by `install` must survive. The common table chooses
its stride before the crop and its list of sites before the lower cutoff
on the golden return starts. The chord margin absorbs physical rounding
and seed displacement, with the left disk excluded on all misses.
`crop_radius_ge_of_centers` needs only the center rows and permits rim
hits. Five bracketed columns force a pair using the same disk and
vertical sign. The two-plane norm bound then gives
$N\ge(2m+1)/6$ for $m\ge6$, independent of the crop center.
[`linear-crop.md`](linear-crop.md)

- `tolerance_bounds` shows that $m(r+1)\eta$ lies in $[1/288,1/192)$,
  with the lower endpoint attained at $m=1$. `two_packets_iff` checks
  exact contact for the first nonempty case. An unrestricted reader of
  the two closed packets exists precisely at radius less than $1/6$.
- `singleton_crop` realizes a hit and a miss with a single surviving
  point when the crop is centered on that site. The zero-radius example
  illustrates why a positive linear lower bound requires a size
  hypothesis. `six_columns` gives $N\ge13/6$ at the first size
  covered by the lower bound.
- `threshold_crop` installs all six distinct sites in a prescribed
  translated crop at the necklace radius. Erasing its entire
  complement leaves a depth-four reader valid for all permitted
  offsets, and depth three already fails on the twelve centers.
  `late_returns` obtains twelve distinct golden starts above any
  prescribed cutoff on a fixed installation.

The optimal constants and the least crop radius for arbitrary optimal
tables remain open. The upper constant uses existential rounding and
gives no evaluated sufficient crop radius at four. The next geometry
test is to weaken the table requirement to all readers attaining both
site and depth bounds, then see whether the five bracketed columns can
still be forced. For the common-table codes, the same selected bits
remain available under permitted seed offsets, so the established code
on those rows can use the registered crop wherever all its coordinates
survive. Physical erasure of encoded coordinates uses a different
hypothesis. [Common-table capacity](pattern-capacity.md)

## Direction 7. Phased translations and residual error

`MaskVariance.primitive` uses injectivity along an integer line with
one nonzero displacement. The phases have modulus one, so the
centering divides the mass bound by two. `smoothing` keeps a
difference through the variance estimate. `criterion` balances its
iteration cost against decay, including at zero error. The cubic
identity for the three readings satisfies the criterion with
$\delta=\varepsilon/u$ when their common modulus $u$ is positive.
`equal` gives $u|c(x)|^2\le16\varepsilon M$ even with one coincident
pair, provided the first two positions differ. `equal_bound` and
`power_iff` place the finite-mask estimate and sharp natural exponent
on three distinct taps. Exact recovery at positive modulus and zero
residual follows. The atom in the authors' script gives a uniform
constant lower bound of one, leaving the best constant between one and
sixteen. [Phased estimate](mask-variance.md) · [Cubic comparison](equal-walk.md)

- `phased_primitive_endpoints` uses a unit atom and a step with both
  displacement and phase equal to $i$. The bounded primitive must
  attain norm $1/2$ on one of two specified sites.
- `stationary_last_shift` checks the zero-error branch with the only
  nonzero displacement in the last position. `zero_shifts_obstruction`
  exhibits a unit-mass stationary atom with all shifts zero.
- `phased_repeated_tap` and `repeated_tap_estimate` realize an actual
  residual at positive mass with common modulus two and opposite
  phases on the repeated site. `unequal_tap_obstruction` uses the
  fixed coefficients $1,-2,1$ at $0,1,2$ to defeat every proposed
  quadratic constant. The authors' `unequal` control separately
  covers varying unequal strict triangles.

The proved exponent threshold is for natural powers at unit mass.
The error in the estimate is uniform over all translates and the
conclusion bounds each coefficient. A finite crop with unspecified
missing reads supplies no such uniform error bound. The map's
candidate quadratic argument at a fixed unequal triangle shape still
needs verification. Testing its phased factorization in Lean would
separate the fixed-angle problem from the known obstruction near
degeneracy.

The direction-specific role files agree with the source. The local
research map still lists the linear crop as a proposal and the main
direction 7 entry in the routing guide omits the new equal-modulus
bound.

## Replay

The library build succeeded and reported existing unused-tactic
warnings in `CriticalRadius/Eight.lean` and
`CriticalRadius/Twelve.lean`. Direct strict elaboration of the six
target modules and all three scripts succeeded. This review covers
elaboration, the proof interfaces and their axiom dependencies.
Standalone kernel replay and the project-wide test suite are handled
separately.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for src in TDCSG/Walls/LinearCrop{Geometry,,Lower}.lean \
  TDCSG/Walls/MaskVariance{Walk,Criterion,}.lean \
  scripts/*/{ScaleReview,LinearCrop,MaskVariance}.lean; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$src" || exit
done
```

# Independent review of the planar sweep

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The planar sweep and exact-menu transfer pass independent review.
`SweepRamsey.triples` keeps a common colour for completed increasing
triples and for the corresponding one- and two-slot ultrafilter conditions.
Each appended index meets a finite intersection of eventual conditions
and is greater than the preceding indices. In `OrbitSweep.exists_sweep`,
each homogeneous zero sign forces parallel separated secants. Six indices
then force a nonzero secant to be parallel to its image under multiplication
by $u$, contrary to $\det(v,uv)=|v|^2\operatorname{Im}u\ne0$. The block
argument uses two blocks of $2n$ points and one intervening index. The even
chords provide strict cuts for the odd pairs.
[Ramsey proof](../../TDCSG/Tensor/OrbitSweepRamsey.lean) · [Sweep proof](../../TDCSG/Tensor/OrbitSweep.lean)

`Sweep.movable` gives the exact set of visited words for any labelling at
positive width. For a cut that realizes a word, the projected signs of
the directed link differences give a prefix or its complement in the
slope order. Complementing the prefix preserves the word because each
bit occurs twice. Keeping the displayed sweep inequalities strict defines
one open neighborhood of the labelled placement, with a fixed affine
witness for each row throughout that neighborhood.
[Menu proof](../../TDCSG/Tensor/MovableCutSweep.lean)

The blind downstream checks under `import TDCSG` were frozen before consulting
the proof note or author script. `spacedTriples` allows any initial lower
bound and gap. `realMultiplierObstruction` prevents even a one-link sweep
on a preserved vertical line, and `noHorizontalSweep` rules out a two-link
exchange on a horizontal line. `emptySweep` and `noEmptyMenu` check the
zero-width boundary. `affineSameMenu` uses two intersecting lines and
the multiplier $2+3i$, of squared norm 13. It proves the same stable table
after any positive real scaling and complex translation. `repeatedRow`
checks a repeated visit and excludes the bitwise complement of the initial
word in a width-two example.
[Independent checks](../../scripts/reviews/OrbitSweepReview.lean)

The author checks `universal_iff`, `axes`, and `unbounded_colours` also pass.
They verify sharpness at every positive length, a single placement on the
two nonnegative integer axes that supports every labelling, and failure
for an infinite colouring by the final index. The proof note matches the
checked construction. The current research map still presents the
construction as a proposal and gives an earlier count. The proof selects
$\max(6,4n+1)$ homogeneous indices for $n$ links, hence $8m+1$ indices
at positive menu width $m$. This counts selected indices in an infinite
input sequence. A finite search bound and quantitative estimates for orbit
word costs and cut margins are outside the checked results. A next test is
to state a uniform sufficient size for a finite source set at a fixed width.
[Author checks](../../scripts/tensor/OrbitSweep.lean) · [Proof note](orbit-sweep.md) · [Research map](../planning/research-map.md)

The build passed with existing unused-tactic warnings in
`CriticalRadius.Eight` and `CriticalRadius.Twelve`. Both downstream scripts
passed the strict flags. Their printed axiom dependencies were limited to
`propext`, `Classical.choice`, and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in scripts/reviews/OrbitSweepReview.lean scripts/tensor/OrbitSweep.lean; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true "$script" || exit
done
```

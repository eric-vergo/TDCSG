# Referee report on dense forward orbits of radial twists

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Reviewed the twelve `TDCSG/Smoothing/` modules in `ea82ad5..4ae6dff` and
their export through `import TDCSG`. Every nonempty forward-invariant set
for the two normalized twists is dense if the turn profiles are continuous
on $\mathbb R$, injective on $(0,\infty)$, and satisfy
$0<|f(r)|,|g(r)|<1/2$ there. This covers opposite signs, both center seeds,
and nonzero limits at infinity. The logistic corollaries allow independent
radial coordinates, orders at least two, radii and positive widths.
[Article](../smoothing.md) · [Density theorems](../../TDCSG/Smoothing/Minimality.lean) ·
[Logistic profiles](../../TDCSG/Smoothing/Profiles.lean)

## Moment and window checks

A single twist preserves its radius and has inverse given by the opposite
signed turn. Its restriction to a finite set mapped into itself permutes
that set. At positive radius the first and second powers of the phase
differ from one by `SmallTurns`. Dividing a radial-weighted harmonic by
one minus the corresponding phase power produces a telescoping difference
under that permutation. At radius zero the harmonic vanishes. Expanding
$|u-1|^2$ and $|u-1|^4$ and applying the harmonics yields the two moment
identities. On a common finite invariant set the second moment differences
for the two centers sum to zero and also to twice the cardinality.
[Action](../../TDCSG/Smoothing/Basic.lean) · [Moments](../../TDCSG/Smoothing/Moments.lean)

For a cut at radius $R\ge1$, a pair counted on exactly one side has
$R-1<r\le R<s\le R+1$. Pairs counted on both sides cancel. The ratio of
fourth to second differences is $r^2+s^2$ for each remaining pair, and
the second difference is positive. If $N(R)$ counts pairs and $M(R)$ sums
their deficits $R^2-r^2$, this gives
$R(R-1)N(R)\le2M(R)\le R(R+1)N(R)$. A pair added at integer radius $j$
contributes at most $2j-1$ to $M_j-M_{j-1}$. Combining the increment and
lower bound gives

$$
(j^2-5j+2)M_j\le j(j-1)M_{j-1}.
$$

For $j\ge7$, multiplying the first coefficient by $j-2$ and subtracting
$(j-6)j(j-1)$ leaves $6j-4\ge0$. Nonnegativity of $M_j$ gives the recurrence
$(j-6)M_j\le(j-2)M_{j-1}$ without division by a possibly zero deficit.
The shifted fourth power majorant and the lower moment bound give
$N_j=O(j^2)$. Subtracting the upper moment bound at $j-1$ from the lower
one at $j$ gives $j(j-1)(N_j-N_{j-1})\le2(M_j-M_{j-1})$, so the unit
increment is $O(j)$. A finite fiber at a realized positive radius contains
at least $1/|f(r)|$ points, by repeating the forward generator and cancelling
once two iterates agree. Taking the shell ending at $\lceil r\rceil$ keeps
all those pairs in it even at integral radii. This yields the separate
$o(1/r)$ obstruction under `SmallTurns` alone.
[Growth](../../TDCSG/Smoothing/Growth.lean) · [Tail theorem](../../TDCSG/Smoothing/Tails.lean)

The general argument uses continuity and injectivity on the positive ray
to orient each profile as an increasing bounded function. Reversing a
sign for this estimate preserves the oscillation and leaves the actual
generator fixed. The total variation of their oriented sum on a far ray
can be made less than $1/D^2$. Divide $[10k^2-5,20k^2-5]$ into $k^2$
intervals of length ten. One interval has both oscillations below
$1/(Dk)^2$. A nonempty locally finite forward-invariant set has a point
of norm in $[j,j+2]$ for each $j$ beyond a chosen seed norm. Otherwise
the norm-$j$ cut would be finite and invariant, since one generator
preserves norm and the other can change it by at most two.
[Windows](../../TDCSG/Smoothing/Windows.lean) · [Visit lemma](../../TDCSG/Smoothing/NoEscape.lean)

At a visited window set $K=Dk$. If two realized radii at one center
carry at most $K$ points each, they have periods $n,m\le K$ and
$nm$ times their turn difference is an integer of magnitude less than
one. The profiles are injective there, so there is at most one such
radius per center. The initial left fiber contains at least three points.
Each right radius accounts for at most two of these points, so one right
fiber contains more than $K$ points. Switching back gives more than $K/2$
left radii. Discarding at most one small fiber leaves at least $K/4$ large
fibers for $K\ge6$. The radii lie in $[j-2,j+4]$, strictly inside the
counted shell $(j-5,j+5]$. The lower count $K^2/4$ conflicts with the
upper count $10C(j+5)$ as soon as $D^2>1000C$, since $j+5\le25k^2$.
The argument works with the profiles bounded away from zero.
[Shell lower bound](../../TDCSG/Smoothing/Shell.lean) ·
[Local finiteness contradiction](../../TDCSG/Smoothing/NoEscape.lean)

## Accumulation and propagation checks

In the closure of a forward-invariant set, compactness gives a bounded
accumulation point. If it equals one center, the opposite turn is a
continuous injection, moves the point off its old center and keeps a
positive distance from its own center. It therefore preserves accumulation
and gives a point off both centers. The two distances determine its real
part and squared imaginary part, so nearby distinct points vary in radius
at at least one center. At an irrational limiting turn, nonnegative powers
are dense on the relevant circle. For a rational limiting turn with
denominator $q>0$, nearby distinct radii give a nonzero difference
$\delta=q(f(r')-f(r))$ tending to zero. To approximate a target $t$,
the integer $m=\lfloor t/\delta\rfloor$ satisfies
$|m\delta-t|\le|\delta|$ for either sign of $\delta$. The corresponding
turn at radius $r'$ is $mqf(r')$ modulo integers. The closure of the
nonnegative powers contains all integer powers on a compact circle,
so these integer rotations belong to the closed forward-invariant set.
[Circle recurrence](../../TDCSG/Smoothing/Circle.lean) ·
[Accumulation proof](../../TDCSG/Smoothing/Density.lean)

For a circle of positive radius about a point other than the twist center,
each rational turn at positive radius occurs at no more than two circle
points. The possible point at the twist center adds only one exception.
The complement of a countable set in the circle is dense. Taking limits
therefore allows the entire circle to be rotated through every angle
about either twist center. When the two centers coincide for this step,
the circle maps to itself directly. The possible centers of contained
circles of that fixed radius form a closed set. A closest member to a
nonreal point must also minimize distance on each of its two rotation
circles. This puts it on the line from the target to each twist center.
The lines intersect at the target, and closedness supplies all real
points too. The proof gives the entire plane from one circle of any
positive radius.
[Propagation](../../TDCSG/Smoothing/Propagation.lean) ·
[Density guide](smoothing-density.md)

## Public verification

With Lean 4.36.0, `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=3 lake build TDCSG`
passed all 9,604 jobs, with the 20 existing unused-tactic warnings in
`CriticalRadius/Eight` and `CriticalRadius/Twelve`.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=3 lake test`
passed all 4,654 orbit-engine checks. PILean checked 16 animations with zero
errors and zero label gaps below three pixels. The test driver imports the
orbit engine and motion libraries directly. The smoothing API was exercised
separately through its public import.
[Test driver](../../TDCSGTests/Main.lean) · [Smoothing umbrella](../../TDCSG/Smoothing.lean)

Nineteen fresh examples with `import TDCSG` passed. They check the empty
word and a two-letter word, the inverse and iterates, signed integer
phases, exclusion of period two, a singleton center in the moment identity,
a fixed-width shell bound, the one-tail obstruction, circle propagation,
inverse rotation in a closed forward-invariant set, and the exact half
activation at the rim. Three logistic examples exercise opposite signs,
independent parameters and center seeds $0,1$, including order two.
A further example uses density to meet an arbitrarily small ball about
$7+11i$ from $0$. The nondecay example uses
$f(r)=1/8+1/(10+|r|)$ and $g(r)=-1/3+1/(10+|r|)$, with an explicit lower
bound on $|f|$ over the entire real line.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
|---|---:|---:|---:|---:|---:|
| `Basic` | 16 | 9 | 2 | 6 | 2 |
| `Circle` | 13 | 1 | 0 | 0 | 0 |
| `Density` | 3 | 0 | 0 | 0 | 0 |
| `Growth` | 5 | 0 | 0 | 0 | 0 |
| `Minimality` | 2 | 0 | 0 | 0 | 0 |
| `Moments` | 11 | 3 | 0 | 0 | 0 |
| `NoEscape` | 5 | 0 | 0 | 0 | 0 |
| `Profiles` | 7 | 1 | 0 | 0 | 0 |
| `Propagation` | 4 | 1 | 0 | 0 | 0 |
| `Shell` | 3 | 0 | 0 | 0 | 0 |
| `Tails` | 9 | 1 | 0 | 0 | 0 |
| `Windows` | 1 | 0 | 0 | 0 | 0 |
| Total | 79 | 16 | 2 | 6 | 2 |

The 105 public roots include generated declarations for `Reachable` and
equation and congruence lemmas. Each root matched its declaration kind
in leanexport 3.1.0 and appeared in the `#print axioms` inventory. The export
has 95,867,801 bytes and contains 14,407 theorems, 5,023 definitions,
646 inductive types, 724 constructors and 648 recursors. Both axiom
inventories contained only `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted the stream in the empty default kernel.

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this defining-module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Smoothing.Basic, `TDCSG.Smoothing.Circle, `TDCSG.Smoothing.Density,
    `TDCSG.Smoothing.Growth, `TDCSG.Smoothing.Minimality, `TDCSG.Smoothing.Moments,
    `TDCSG.Smoothing.NoEscape, `TDCSG.Smoothing.Profiles, `TDCSG.Smoothing.Propagation,
    `TDCSG.Smoothing.Shell, `TDCSG.Smoothing.Tails, `TDCSG.Smoothing.Windows].contains m
```

A public check combining independent signs and radial coordinates is

```lean
import TDCSG
open TDCSG.Smoothing

example (p : ℂ) : Dense (forwardOrbit (logisticTurns id (-1) 2 1 2)
    (logisticTurns (· ^ 2) 1 13 2 3) p) := by
  apply dense_forwardOrbit_logisticTurns p continuous_id (continuous_id.pow 2)
    Function.injective_id.injOn
  · intro a ha b hb e
    exact (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp e
  all_goals norm_num
```

The review covers density at fixed profiles. A quantitative comparison with
hard-disk dynamics still needs uniform replay estimates for words whose
length grows as the smoothing width decreases. At an off-rim finite hard
orbit, the order of vanishing of the activation at the two ends of its
logistic coordinate gives an explicit candidate for a first escape
estimate. [Hard-disk limit question](../smoothing.md#the-hard-disk-limit)

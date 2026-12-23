# Referee report on signed word reduction and fivefold descent

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [reduction](critical-spelling-reduction.md), [descent](walls-golden-descent.md)
and [pin conclusions](separation-synthesis.md#one-barrier-for-a-whole-crop)
agree with the checked statements. Two limits matter for interpreting the
results. A shorter spelling can admit new inputs with different spin.
The best finite barrier can separate an unreachable target.

## Signed blocks and compactness

[Reduces](../../TDCSG/CriticalRadius/SpellingReduction.lean) retains the
global map, literal totals, a subset of execution-prefix frames and all
formerly active inputs simultaneously at every radius. The lists execute
rightmost first. Even a zero exponent tests its disk. For a nonzero
translation both disk names survive loop removal, so `rebalance` can
restore the totals. A lone full turn spelling the identity has no such
guarantee.

I checked a strict enlargement in Lean. At orders $(2,2)$ the word
$A B^{-1} A^2$ reduces to $A^3 B^{-1}$. Both translate by $-4$ with
totals $(3,-1)$. Both are active from $1$ at radius two. From $3$ at
the same radius the original $A^2$ sits out, whereas the shortened word
is fully active. On `frame 3 1` their actual lifts give `frame (-1) 1`
and `frame (-1) (-1)` respectively. This tests the input restriction
in `Reduces.spin` directly.

For $m,n>1$, [`kernel_iff` and `ncard_residues`](../../TDCSG/CriticalRadius/SpellingReductionKernel.lean)
count unrestricted residues, without a common activation radius.
I checked $D(9,27)=3$, $D(9,18)=9$ and $D(5,5)=1$.
Counting the empty suffix gives the strict length bound $<BD$ for
$B$ distinct frames. Sharpness of that bound is separate.

For a feasible family closed under reduction, fixed irrational slope in
$(0,1)$ and lcm at least three, I derived
`(∃ L, BoundedFrames m n a S L) ↔ ∃ H, BoundedSize m n a S H`
from the [minimum theorems](../../TDCSG/CriticalRadius/SpellingReductionMinimum.lean).
For every feasible $r$ and every $s>r$, one qualifying pair at $s$
suffices. The finite choices after reduction are maps and active domains,
even with unbounded signed exponents. I also constructed a feasible golden
family at $(5,5)$ with a fixed finite frame set and totals $(5,-10)$ on
each word. `minimum_prime` gives one minimizing pair and base for all
phases. No bound for unrestricted sevenfold competitors follows.

## Descent and the pin

[`exact_five_iff_uniform_descent`](../../TDCSG/Walls/GoldenDescent.lean)
requires, for each nonzero seed, one bound below its norm valid for every
strict enlargement of its threshold. The endpoint can vary. Compact
intersection passes that bound to a limit point. Minimizing norm and
passing to the minimizer's own threshold then forces zero. Universal
exactness is open. The [critical chord example](../../TDCSG/Walls/GoldenDescentGeometry.lean)
shows the word infimum can hold without any word attaining it.

For $|h|\le1/1000$, write $p=y+h$, $a=\zeta^4h$ and $t=|v+h|$.
I checked descent to $a$ in the enlarged closure, exclusion from the
forty-site strict orbit at $t$, and the threshold formula. For every
unrestricted word ending within $1/16$ of zero from $a$, I extracted a
strict spelling of the same affine map there and closed access from
$p$ at exactly $t$. Conversely the unrestricted images are countable.
A fresh Lean proof picked a missing point on $[0,1/16]$ for every $h$.
Its price is infinite, yet a forward barrier at $t$ needs exactly forty
sites and no reverse barrier exists there. By `pin_suprema`, the reverse
supremum is the smaller seed threshold of the missing point.

In [`uniform_penrose`](../../TDCSG/Continuation/SeparationSynthesisPin.lean)
the crop radius precedes the cutoff. At each later scale the same
corner words after the 103-letter entrance and the same directed shifts
work for all $h$. The internal words are valid at $12/5<t$. I used
`penroseSide_rhombTiling` to obtain tiles meeting the singleton crop
$\{0\}$ on both sides, checked distinct scaled neighbours and exact entry
of all four vertices. `uniform_cyclotomic` also covers competing pairs.
A further test is to compare minimum costs and spin for an edge and an
unused pair of the same displacement, keeping selective idles separate.

## Replay

I built the eight modules, re-elaborated each source and ran both scripts
and fresh tests through public imports. The axiom checks returned only
`propext`, `Classical.choice` and `Quot.sound`. The permanent checks run with

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.CriticalRadius.SpellingReductionMinimum \
  TDCSG.Walls.GoldenDescentGeometry TDCSG.Continuation.SeparationSynthesisPin
for f in TDCSG/CriticalRadius/SpellingReduction*.lean TDCSG/Walls/GoldenDescent*.lean \
  TDCSG/Continuation/SeparationSynthesisPin.lean scripts/critical-radius/SpellingReduction.lean \
  scripts/walls/GoldenDescent.lean
do
  lake env lean "$f" || exit 1
done
```

# Independent review of the return gap

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

The [return bounds](critical-active-triples.md#how-much-of-a-gap-does-a-return-force)
pass review. The mixed exclusion concerns a triple drawn wholly
from one matching window. The bridge supplies a finite example on
an upper witness. Occurrence on a mixed critical ray remains open.

## The two counts

[Frame injectivity](../../TDCSG/CriticalRadius/MixedFrameGapRay.lean)
only separates sites here once the initial slopes agree. The control
in [ReturnGap.lean](../../scripts/critical-radius/ReturnGap.lean) turns about the
left centre and fixes that site while changing the frame.
With equal slopes and the same initial centre, the distance of the
sites is twice the modulus of the half-displacement $\Delta$ of the tests.

For $C$ changes of centre between those cuts, $\Delta$ is a sum of
$C$ signed roots of unity. Keeping the physical embedding and its
conjugate in the field norm gives $1\le |\Delta|^2 C^{\varphi(N)-2}$.
A common word of length $k+1$ gives $|\Delta|^2\le R^2-T_k^2$.
The [local count](../../TDCSG/CriticalRadius/ReturnGap.lean)
uses $L+1$ starts and can read through cut $s+L+k$. If $NP\le L$
for the observed word count $P$, a repeated word and slope have
$C\le L$. The [closed cover](../../TDCSG/CriticalRadius/ReturnGapComplexity.lean)
instead counts all words on that ray. The diameter bound needs no
slope information, so the cover has just one set per word.

## From six switches to 53 turns

I decoded the low octal digits of the first [certificate limb](../../TDCSG/CriticalRadius/SevenClosePair.lean)
and added one modulo seven for the [bridge rotation](../../TDCSG/CriticalRadius/RestrictedCycleSeven.lean).
The first 17 digits are $12321065431065432$. After 5 and 11 digits
the preceding direction is 1. The next six run lengths on alternating
right and left disks are $(12,6,12,6,12,5)$ and $(12,6,12,6,12,6)$.
Thus the first 53 symbols agree. Symbol 54 is right at the first
start and left at the second.

Counting clockwise fourteenth-turns, the first block advances the
slope by $12+12+12+12+12+10=70$ steps. Starting at exponent 2,
the outgoing exponents modulo 14 are $0,12,10,8,6,2$.
Taking inverses and using signs $-,+,-,+,-,+$ recovers
[bridgeReturn](../../TDCSG/CriticalRadius/ReturnGapSeven.lean)
as $\Delta$ in this registration. This identification uses the written
lift. The Lean exclusion takes the modulus equality as a hypothesis.

The two copies translate the tests by $2\Delta$. The common disk
for the first copy about $p-\Delta$ has squared radius at most
$R^2-|\Delta|^2$. The exact inequality
$(203/125)^2-(23/50)^2<(39/25)^2$ suffices to exclude a
sevenfold limit, whose required radius exceeds $1.621$.
The numerical embedding values play no part. The next test is to
bound the shortest equal-slope return lag as a function of $k$ on
a critical ray. This would give a lower bound on $F^2-T_k^2$.

## Verification

```sh
lake build TDCSG.CriticalRadius.ReturnGapSeven TDCSG.CriticalRadius.ActiveTripleSeven
lake env lean --run scripts/critical-radius/ReturnGap.lean
lake env lean scripts/critical-radius/ActiveTriple.lean
```

All passed. I also checked the three return modules directly and
used a fresh `import TDCSG` to specialize
`one_le_mul_switchCount_pow_of_return` at $(7,14)$ to $k=52$,
lag 53, $C=6$ and exponent four, and to check strictness at $(7,7)$.
Separate Lean checks verified the two run lengths, first mismatch,
outgoing exponents and alternating sum. Axiom checks on the public
return theorems used only `propext`, `Classical.choice` and `Quot.sound`.

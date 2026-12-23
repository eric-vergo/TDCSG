# What survives when a fivefold photograph fills in?

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

One extra occupied port is safe on the 191 training rows. Two can
make opposite labels indistinguishable. By depth 84 the old centres
have gained up to six ports each. Even retaining every old key
leaves nine of those centres with both labels. For one such pair,
the original 69 ports cannot show a marker at **any** stage
congruent to one modulo four. Two extra ports separate this pair.

![Two earlier keys inside one later row, and the effect of the addition budget](../figures/walls/19-golden-additions.svg)

## Which additions are safe?

Use the [frozen apparatus](walls-golden-transfer.md) with closed
interior disks at $\pm1$, order five, both signs, seed zero and
$r^2=3+\varphi+1/100$. Keep all distinct endpoints through signed
depth $n$ in the fixed chart $q=\varphi^6x/(1-\zeta)$.
The target is the prescribed four-window Penrose vertex decision
at $q=-1+2y$ with internal shift one. Freeze the 69 radius-one
offsets and labels from depth 67, crop radius eight. At each
occupied port read the registered exterior mark at observer 9,
stage 17, budget $2F_{19}$ switches. Neighbours may lie beyond
the scoring disk.

Represent a key $A$ by its occupied offsets paired with their
marker bits. Match $A$ to $C$ if $A\subseteq C$ and
$|C\setminus A|\le k$. Retain *all* matched labels. Return the
unique label if present, report **unseen** for none, and report
**conflict** for both. An absent target supplies no input.

[Lean](../../TDCSG/Walls/GoldenAdditions.lean) proves the sharp
criterion in `collision_iff` and `decoder_iff`. A rule correct on
every enlargement through budget $k$ exists precisely when every
opposite-label pair agreeing on the common occupied ports satisfies
$$
\max\{|A\setminus B|, |B\setminus A|\}>k.
$$
Their union is the smallest common enlargement. This uses the
[asymmetric distance of Grassl et al., §I](https://arxiv.org/pdf/1310.7536)
on compatible supports, with a label to recover and immutable
colours. Arbitrary enlargements need not be legal photographs.
At a retained centre, `persistence` gives the exact cost under
site inclusion as the increase in key size.

The [integer replay](../../scripts/walls/GoldenAdditions.lean) finds
1,051 compatible opposite-label training pairs. The minimum is
two, attained at $(-3,-2,0,0)$ and $(-3,-4,-2,0)$ in the basis
$1,\zeta,\zeta^2,\zeta^3$. Bare occupation has minimum zero.
These counts and the photographs below are executable evidence.

## A conflict that persists

Write $w$ for the sum of the four coefficients. In class one
($q\equiv1\pmod2$), the Penrose residue is
$s=(w(q)+1)/2\bmod5$. The registered exterior calculation starts
at $(q+3)/2$ and multiplies by $\varphi-1$ once per step.
Modulo five each step doubles the sum. At stage $4j+1$ there
are $4j+2$ steps, so the final sum is $4(s+1)\bmod5$. The two
exterior families require sum zero or four, excluding $s=1,2,3$.

Of the 69 offsets only nine are even in all coefficients, and
their half-sums modulo five lie in $\{0,1,4\}$. Thus a centre
with $s=2$ has no visible marker, even as new occupied ports
arrive. Lean proves this for any hardware satisfying the residue
condition in `blind_at`, and proves equality of the packed bare
and stage-17 words in `blind_word`. The replay checks the offset
condition on the actual hardware.

Take the positive centre $a=(-1,2,2,0)$ and the negative centre
$b=(-1,0,2,2)$. Both have residue two. The three ports of $a$
and the five of $b$ at depth 67 overlap in two. At depth 84 the
seven ports of $b$ contain both sets. With four additions both
labels match this row. Under unlimited additions the conflict
persists at every later depth. Lean's `permanent_conflict` takes
the inspected support inclusions and subsequent persistence as
hypotheses. The depth search itself is executable. Lean also checks
the two target values and opposite stage-18 central bits in
`phase_change`.

## Transfer scores

All scores below use the unchanged stage-17 inputs. The last
column is the minimum number of wrong answers for any deterministic
rule forced to label every photographed centre using its current
key, even with all current labels for training. It sums minority
counts over identical keys. Here $k=69$ permits every addition.

| Depth | Radius | Rows | Absent / targets | Unseen | Conflict | False + | False − | Minimum forced errors |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 67 | 8 | 191 | 53 / 61 | 0 | 9 | 0 | 0 | 0 |
| 67 | 12 | 433 | 128 / 143 | 30 | 19 | 5 | 0 | 2 |
| 84 | 12 | 773 | 117 / 143 | 98 | 58 | 6 | 0 | 3 |
| 100 | 16 | 1,685 | 186 / 244 | 223 | 129 | 20 | 5 | 22 |
| 134 | 8 | 845 | 32 / 61 | 127 | 65 | 16 | 1 | 3 |
| 134 | 20 | 5,593 | 188 / 389 | 872 | 442 | 80 | 21 | 69 |
| 168 | 24 | 11,401 | 236 / 554 | 2,015 | 914 | 187 | 34 | 138 |

At depth 84 the counts of old centres gaining one through six
ports are $4,12,28,69,52,26$. The six-addition rule has 122
unseen rows, 25 conflicts and nine errors among 773. All nine
errors are on new centres. Of 26 photographed targets, five are
unseen, five have conflicting labels, two receive a false negative
and fourteen are recovered. The safe one-addition rule has no
wrong matches there but leaves 709 rows unseen. At unchanged
depth and enlarged radius 12 even that rule makes two mistakes.

Requiring agreement also on the **stage-18 central bit** at
$k=6$ changes the depth-84 counts to 130 unseen, 19 conflicts
and four errors. This extra measurement separates the displayed
pair but costs recognition elsewhere.

## Two extra ports on the same orbit

At a class-one centre of residue two, a positive mark at stage
$4n+1$ requires an even offset of half-weight $2$ or $-2$ modulo
five. The [residue test](../../TDCSG/Walls/EvenMarkers.lean) leaves
33 reflected pairs in the radius-five bank. Represent each pair
by its member of half-weight $2$ modulo five. For the known
depth-84 conflict $a,b$, search the depth-67 training photograph
for a common occupied offset marked at $a$ and unmarked at $b$.
Two pairs qualify. Take the first representative in lexicographic
order, $p=(0,-2,-2,-2)$, and add $p,-p$ to the 69 ports.

**Lean.** The stage-17 mark is present at $a+p$ and absent at $b+p$.
Provided both neighbours are occupied in their respective photographs,
this single colour difference rules out the old positive key at the
negative observation for every addition budget. The
[four signed paths](../../TDCSG/Walls/EvenMarkersOrbit.lean) reach
$a,b,a+p,b+p$ in the physical coordinate system from one seed, zero,
within 67 letters each. At radius $\sqrt{3+\varphi+1/100}$ every
letter tests strictly inside its own disk. In the magnified chart,
`witness_crop` places both centres within radius eight and both
read sites within radius thirteen.

**Transfer from depth 67.** At depth 84 and crop radius 12, the 773
photographed centres have 773 distinct whole 1,391-bit occupation
strings. Adding the two ports raises the distinct marked keys from
562 to 671. The minimum errors for a lookup table trained and tested
on those same 773 rows fall from three to zero. Transferring the
earlier training labels gives a different result.

| Ports | Addition budget | Unseen rows | Conflicts | False + | False − | Conflicts on old centres |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 69 | 6 | 122 | 25 | 7 | 2 | 9 |
| 71 | 6 | 186 | 9 | 5 | 3 | 2 |
| 71 | 7 | 154 | 13 | 6 | 3 | 2 |

With the added ports the largest growth on an old row is seven.
At budget one both observers have zero conflicts and zero wrong
matches, but unseen rows increase from 709 to 728. The extra
information separates the two specified centres while reducing
coverage. The two ports cannot decide the 117 prescribed targets
missing from the photograph. These finite tests leave the existence
of a selected tiling in the full orbit open.

Compare each bank at the smallest budget retaining the same-centre
match for every old row. Arrows run from 69 ports to 71. The last
column counts distinct full 1,391-bit occupation words on the whole
crop. Both supplementary ports already belong to that bank.

| Depth | Radius | Budget | Unseen | Conflict | False + | False − | Full words |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 67 | 8 | 0 | 0 | 0 | 0 | 0 | 191 |
| 67 | 12 | 0 | 168 → 194 | 0 | 1 | 1 | 433 |
| 84 | 12 | 6 → 7 | 122 → 154 | 25 → 13 | 7 → 6 | 2 → 3 | 773 |
| 100 | 16 | 12 | 223 → 343 | 125 → 59 | 20 → 15 | 6 → 7 | 1,685 |
| 134 | 8 | 22 | 127 → 219 | 65 → 34 | 16 → 8 | 1 → 3 | 845 |
| 134 | 20 | 22 | 872 → 1,420 | 442 → 248 | 80 → 36 | 21 → 42 | 5,209 |
| 168 | 24 | 25 | 2,015 → 3,392 | 914 → 451 | 187 → 25 | 34 → 73 | 9,883 |

At depth 168, 162 fewer false positives come with 39 more false
negatives and 1,377 more unseen rows. The full register itself has
fewer distinct words than centres on the two largest crops.

## Reproduction and loss records

```sh
lake build TDCSG.Walls.GoldenAdditions TDCSG.Physics.LossCirculationData
lake env lean --run scripts/walls/GoldenAdditions.lean
lake env lean --run scripts/walls/GoldenAdditions.lean --rows 84 12
lake build TDCSG.Walls.EvenMarkersOrbit
lake env lean --run scripts/walls/EvenMarkers.lean
lake env lean --run scripts/walls/EvenMarkers.lean --rows 84 12
```

Both exports list absent targets first, then one tab-separated row
per photographed centre in lexicographic order. In `GoldenAdditions`,
`no` and `yes` give the least additions for each label, with 70 for
no match. In `EvenMarkers`, `baseNo` and `baseYes` use the same rule.
The 71-port columns `evenNo` and `evenYes` use 72 for no match.
The remaining registers come directly from
the [loss audit](physics-loss-circulation.md) via
`LossCirculation.Data.photograph`. They include the whole 1,391-bit
occupation word, both 22-bit losses, and both surviving occupation
and marker strings before deduplicating inputs. The extra stage-18
bit is confined to the comparison scores.

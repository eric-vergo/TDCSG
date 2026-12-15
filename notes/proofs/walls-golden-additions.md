# What survives when a fivefold photograph fills in?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

One extra occupied port is safe on the 191 training rows. Two can
make opposite labels indistinguishable. By depth 84 the old centres
have gained up to six ports each. Even retaining every old key
leaves nine of those centres with both labels. For one such pair,
the registered marker is arithmetically unable to help at **any**
stage congruent to one modulo four.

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

The [integer replay](../../scripts/GoldenAdditions.lean) finds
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
pair but costs recognition elsewhere. A next test is to supply a
pair of even offsets with half-sums $\pm2$ modulo five and measure
how many residue-two conflicts remain on held-out depths. The
experiment says nothing about a different seed, an ordered sampling
rule, or the existence of a selected tiling in the full orbit.

## Reproduction and loss records

```sh
lake build TDCSG.Walls.GoldenAdditions TDCSG.Physics.LossCirculationData
lake env lean --run scripts/GoldenAdditions.lean
lake env lean --run scripts/GoldenAdditions.lean --rows 84 12
```

The export lists absent targets first. Its tab-separated table has
one row per photographed centre in lexicographic order. The columns
`no` and `yes` are the least required additions for each label,
with 70 for no match. The remaining registers come directly from
the [loss audit](physics-loss-circulation.md) via
`LossCirculation.Data.photograph`. They include the whole 1,391-bit
occupation word, both 22-bit losses, and both surviving occupation
and marker strings before deduplicating inputs. The extra stage-18
bit is confined to the comparison scores.

# What two extra ports change on later fivefold photographs

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**All six crops had fewer conflicts and more unmatched rows** when
each bank used the least budget retaining every training centre.
This was the prediction fixed before scoring. At depth 93 and radius
13, conflicts fell from 78 to 38. Two of those 38 were new. The
budget had risen by one, enough for a positive training key to match
two previously correct negatives.

![Conflict changes and the eleven extra occupied ports behind one new match](../figures/walls/marker-holdout.svg)

## Frozen comparison

Use [the same apparatus](walls-golden-additions.md) at order five,
centres $\pm1$, seed zero and $r^2=3+\varphi+1/100$. Take all
distinct endpoints through signed word depth $n$ in either interior
disk. The search runs globally in both orientations. It crops only
the observations, in the fixed chart $q=\varphi^6x/(1-\zeta)$ with
$\zeta=\exp(2\pi i/5)$. The prescribed label is the four-window
vertex test at $q=-1+2y$ with internal shift one.

Freeze the 191 photographed centres at depth 67, radius eight, and
their labels. The 69 radius-one ports and the two extra ports
$\pm p$, $p=(0,-2,-2,-2)$ in the power basis, were fixed before
these tests. The earlier depth-84 conflict informed the choice.
At occupied ports use the stage-17 exterior mark at observer 9
with $2F_{19}$ switches. A radius-five collar covers the full bare
register even at the outermost centres.

## When a label can appear

[Lean](../../TDCSG/Walls/MarkerHoldout.lean) uses the actual
stage-17 keys, sets of occupied ports paired with their colours.
For disjoint banks $P,E$ let $d_P$ count the entries of the new
key absent from the source key in $P$, and likewise for $E$.

* `adds_union_iff` requires inclusion on **each** bank and
  $d_P+d_E\le k$. Hence at fixed budget a candidate label can only
  disappear (`matches_of_union`). Removing one of two labels can
  leave the wrong one.
* If occupied training ports persist, the least budget retaining
  all same-centre matches increases by at most $|E|$
  (`retains_union`). This budget is the largest same-centre
  charge. Other matches can still conflict.
* A newly admitted label needs a compatible source above the
  previous budget (`new_label`). For a rise from $k$ to $k+1$,
  `new_label_succ_iff` gives an exact test. Some source of that
  label must be included on $P$ with $d_P=k+1$, and its key on
  $E$ must equal the observed key there.
* `retention_counterexample` checks a transition from unmatched to
  conflict on sparse subsets of three reachable sites. The
  [signed paths](../../TDCSG/Walls/EvenMarkersOrbit.lean) use a
  single seed. These subsets omit other sites in the full photograph.
* `walk_strict` proves the closed test used by
  [the search](../../TDCSG/Walls/GoldenTransferData.lean) admits
  only strict hits. The squared norm of a cyclotomic displacement
  has integral coefficients in $1,\varphi$, excluding equality at
  $301/100+\varphi$.

## What the replay found

The tables are executable evidence. Each arrow compares 69 to 71
ports. The full bare word uses all 1,391 radius-five ports, including
both supplementary offsets. These words distinguish every row within
each crop. The last column sums the smaller label count at each
identical marked key, the error floor for a deterministic rule forced
to label every row with the current crop available for training.

| Depth | Radius | Rows | Missing / targets | Distinct bare words | Distinct marked keys | Forced errors |
|---:|---:|---:|---:|---:|---:|---:|
| 93 | 10 | 657 | 75 / 97 | 657 | 350 → 472 | 2 → 0 |
| 93 | 13 | 1,069 | 123 / 157 | 1,069 | 563 → 761 | 7 → 4 |
| 117 | 10 | 965 | 58 / 97 | 965 | 711 → 792 | 7 → 3 |
| 117 | 13 | 1,525 | 104 / 157 | 1,525 | 1,024 → 1,204 | 12 → 9 |
| 151 | 10 | 1,543 | 50 / 97 | 1,543 | 792 → 1,065 | 11 → 4 |
| 151 | 13 | 2,475 | 87 / 157 | 2,475 | 1,042 → 1,512 | 23 → 12 |

The next table uses only training labels. An absent target has no
row. Among observed rows, no label means unmatched, both labels
mean conflict, and a single wrong label counts as a false positive
or false negative. The last line per crop uses the least retention
budgets.

| Depth | Radius | Budget | Unmatched | Conflict | False + | False − |
|---:|---:|---:|---:|---:|---:|---:|
| 93 | 10 | 1 | 653 → 653 | 0 → 0 | 0 → 0 | 0 → 0 |
| 93 | 10 | 6 | 205 → 296 | 20 → 2 | 6 → 7 | 1 → 1 |
| 93 | 10 | 10 → 11 | 81 → 140 | 48 → 17 | 11 → 9 | 3 → 2 |
| 93 | 13 | 1 | 1,062 → 1,065 | 0 → 0 | 0 → 0 | 0 → 0 |
| 93 | 13 | 6 | 348 → 482 | 29 → 6 | 9 → 9 | 2 → 2 |
| 93 | 13 | 10 → 11 | 141 → 211 | 78 → 38 | 13 → 9 | 3 → 2 |
| 117 | 10 | 1 | 965 → 965 | 0 → 0 | 0 → 0 | 0 → 0 |
| 117 | 10 | 6 | 791 → 842 | 1 → 0 | 6 → 4 | 1 → 0 |
| 117 | 10 | 17 | 147 → 272 | 69 → 29 | 20 → 11 | 3 → 6 |
| 117 | 13 | 1 | 1,525 → 1,525 | 0 → 0 | 0 → 0 | 0 → 0 |
| 117 | 13 | 6 | 1,249 → 1,335 | 1 → 0 | 8 → 5 | 1 → 0 |
| 117 | 13 | 17 | 233 → 400 | 115 → 59 | 24 → 13 | 3 → 6 |
| 151 | 10 | 1 | 1,543 → 1,543 | 0 → 0 | 0 → 0 | 0 → 0 |
| 151 | 10 | 6 | 1,535 → 1,535 | 0 → 0 | 0 → 0 | 0 → 0 |
| 151 | 10 | 25 | 235 → 451 | 127 → 68 | 27 → 7 | 0 → 4 |
| 151 | 13 | 1 | 2,475 → 2,475 | 0 → 0 | 0 → 0 | 0 → 0 |
| 151 | 13 | 6 | 2,461 → 2,467 | 0 → 0 | 0 → 0 | 0 → 0 |
| 151 | 13 | 25 | 371 → 670 | 201 → 118 | 43 → 9 | 1 → 5 |

At depth 93 and radius 13 the new conflicts are
$\pm(5,8,4,0)$. Their minimum negative and positive charges
change from $(10,11)$ to $(11,11)$. The positive source
$(3,4,0,-2)$ shares eight occupied base ports with each test row
and needs eleven additions. Both extra ports are occupied and
unmarked in all three keys. Of the 42 conflicts cleared, 41
became correct negatives and one became a false negative.

At depth 151 and radius 13 all 34 disappearing false positives
became unmatched. Four conflicts became false negatives.
Even the one-addition rule gives no decisions at all at depths
117 and 151. The six crops are correlated observations of one
orbit. They establish no rule selecting a complete Penrose tiling.
A next test is whether annuli of newly reached sites continue to
supply compatible opposite-label sources near the retention budget.

## Reproduction

```sh
lake build TDCSG.Walls.MarkerHoldout TDCSG.Physics.LossCirculationData
lake env lean --run scripts/walls/MarkerHoldout.lean
lake env lean --run scripts/walls/MarkerHoldout.lean --changes 93 13
lake env lean --run scripts/walls/MarkerHoldout.lean --rows 93 13
lake env lean --run scripts/walls/MarkerHoldout.lean --check
```

The [replay](../../scripts/walls/MarkerHoldout.lean) prints every transition
count. For any table crop, `--changes` lists the exact centres changing
status at one or more comparisons. `U` means unmatched and `C` means
conflict. `FP`, `FN`, `TN` and `TP` give false and true classifications
by sign. `--rows` also lists absent targets, every unchanged row,
marked keys and the [loss registers](physics-loss-circulation.md).
The full bare string is column 16. Minimum charges 70 and 72 mean
no match in their respective banks. Use `--plate` to regenerate
the figure and `--check` for an exact comparison.

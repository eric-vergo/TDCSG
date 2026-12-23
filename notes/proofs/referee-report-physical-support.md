# Independent review of physical orbit support

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Pass.** The [construction](physical-support.md) realizes the union of the
two columns’ supports by exact difference tests in the orbit of zero.
The generators rotate closed disks clockwise about $-1$ and $1$, fixing
the exterior. Membership can use a different group element for each
point. The proof supplies positions and selected shifts. Coherent
amplitudes and the erasure decoder come from the separate
[repeated parity code](../../TDCSG/Tiling/TripleCode.lean).

I checked the lattice and perturbation estimates in `grid`,
`infinite_offsets` and `positions_of_offsets`. The inner margins are
36 and 44. At $r=680$ the infinite construction allows error 24, so
$0.9r+24+44=r$ and $1.1r-24>r+1$. For $m,n\ge3$ and $r\ge680$,
`prefixes_iff` and `all_copies_iff` give the same condition on the least
common multiple, even when the lists can change with the count.
`spacing_bound` rules out unbounded counts with fixed positive spacing.

## Independent tests

The [review script](../../scripts/reviews/PhysicalSupportReview.lean) uses
`import TDCSG.Tiling`. Its declarations are in `PhysicalSupportReview`.

- `matched` checks four copies at radius 680 for both $(3,6)$ and $(3,4)$.
  At some larger common count only $(3,4)$ succeeds. `bad_labelling`
  checks the order of choices. Assigning zero to the all-false row
  defeats every positive count, even with eight distinct orbit shifts.
- `exhaustive_iff` shows that every orbit reading is selected exactly
  when there is one copy. In `selected_loss` we erase the sites reading
  true on a selected shift. Only the all-false row allows recovery.
  Every nonempty such loss takes at least one entire bit class.
- `finite_menu` proves that **each** class in any simultaneous realization
  has arbitrarily close distinct copies agreeing on any prescribed finite
  menu of shifts. A further orbit shift separates them. The proof pairs
  the finite record with a ball in a finite cover and uses `separates`.
- `depth` fixes one fivefold realization at 680. Given any depth and
  positive tolerance, each class has a pair within that tolerance agreeing
  for all shifts reached from zero by signed disk words through that depth.
  Some longer word separates them. The pair may depend on the budget.

This depth concerns reaching the shift. Deciding membership of each
difference has a separate cost. A useful next test would bound the
least separating depth for a finite prefix at prescribed spacing.
The sufficient radii have no optimality claim.

## Verification

I rebuilt the four physical support modules and the public import
from source in a separate output directory. Both scripts passed.
The printed dependencies were confined to `propext`, `Classical.choice`
and `Quot.sound`. To reproduce the public checks, run

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tiling
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean scripts/tiling/PhysicalSupport.lean
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean scripts/reviews/PhysicalSupportReview.lean
```

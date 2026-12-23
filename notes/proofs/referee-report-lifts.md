# Referee report on hinge permutations and shared-square lifts

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## Track 6 · Strict hinges

The positional and relative-mask classifications agree with the definitions
and replays. A `Register` has an injective site map, a positive common
radius, no rim site and two full active cycles with exactly one common
site. `Register.exists_word_iff` also requires both orders to be at least
two. The commutator proof uses actual signed disk words, read rightmost
block first. It obtains all joint three-cycles and then the alternating
group. A generator is an odd permutation precisely when its cycle has even
length. The classification is conditional on the existence of the register.
[Register and word evaluation](../../TDCSG/Physics/HingeSpinBasic.lean) ·
[Positional proof](../../TDCSG/Physics/HingePositionGroup.lean)

`relative_masks` classifies which input signs a second actual word can
realize relative to a given word on every registered spin fibre. Appending
the mask word on the right makes it act first and preserves the reference
word's plane action everywhere. For necessity at two even orders, the
relative word `undo w ++ u` fixes the registered sites, and the product of
its first-line phases equals the sign of that identity permutation. The
construction costs four blocks for a pair through the joint and at most
eight for another pair. Removing one odd full-turn mask when needed leaves
an even mask, so the written bound of $4n+1$ correction blocks is valid
for $n$ sites. These bounds count signed powers.
[Phase product](../../TDCSG/Physics/HingeSpinParity.lean) ·
[Relative masks](../../TDCSG/Physics/HingePosition.lean)

### All actual word lifts on the registered fibres

The reachability theorem `relative_masks` starts with a prescribed mask.
The following written argument gives the converse comparison. On cycle
$b$ of length $n_b$, let $\alpha_b$
be the generator's active half-angle phase. It has unit norm and
$\alpha_b^{n_b}=-1$. Index this cycle by positive turns from the joint,
using exponents $0,\ldots,n_b-1$, and assign phase $\beta_i=\alpha_b^k$
at its $k$th site. The indexing exists because the active set is one orbit
of size $n_b$. Both assignments give $\beta_j=1$ at the joint, so they
define one phase at every site. Use the invertible fibre frame
$F_i=\operatorname{affineFrame}(z_i)\operatorname{diag}(\beta_i,\overline{\beta_i})$.

For an active step $i\mapsto i'$, the affine-frame identity makes the
coefficient on the first column $\alpha_b\beta_i/\beta_{i'}$. This is
$1$ except when the step returns to the joint, when it is $-1$. The
second column has the conjugate coefficient, hence the same sign. An
idle step fixes the point and both coordinates. Inverse steps reverse
these signed transports, so products carry $F_i$ to $F_{p(i)}$ times a
scalar sign. Two actual words with the same $p$ therefore differ by a
unique input mask on the full registered fibres. The signs are unique
because the frames are invertible and $1\ne-1$. Combined with
`relative_masks`, this gives $2^n$ distinct restrictions over each
attainable $p$ if an order is odd and $2^{n-1}$ at two even orders.
The frame argument uses the same matrix identity as the shared square.
[Affine-frame identity](../../TDCSG/Family/SpinMatrix.lean) ·
[Shared-square frame](../../TDCSG/Physics/SharedClockSpinBasic.lean)

The word restrictions can agree while the actions on the plane differ.
At orders $(2,2)$ and radius two the strict register has sites
$0,-2,2$. Writing $A,B$ for the left and right turns, $(AB)^3$ fixes all
three sites and their spin fibres. The three-step return makes two active
left turns and two active right turns from each site, giving total phase
$(-1)(-1)=1$. At $-1+3i/2$, each right turn is idle and each left turn
exchanges that point with $-1-3i/2$. Thus $(AB)^3$ and the empty word
give the same registered restriction and different plane actions.

The synthesis parity tests use distinct calibrated arithmetic levels.
At the lcm the entry at two is zero if either order is even. At the gcd
it is nonzero if either order is odd. An explaining character row can
have a different modulus, since the comparison uses prime support. Both
tests assume an existing geometric register and classify the actions
attainable there.
[Opening synthesis declarations](../../TDCSG/Continuation/OpeningSynthesis.lean)

## Track 7 · Six-site square

For orders $(4,2)$ and radius two, the left generator cycles four sites
and the right generator acts on two pairs. The two swap registrations
force the six-site image tuple $(1,0,3,2,5,4)$. `eval_spinChart` covers
both spin coordinates at arbitrary signed exponents. `relativeSpin_existsUnique`
compares all actual words with equal site permutations and proves the
mask even. In the twelve-label action, lifting a site permutation to both
sign layers contributes a square to its sign. The left generator adds
one bit reversal and the right adds two. Thus the signed permutation and
its positional projection have equal permutation signs at every length.
The cancellation of the positional part gives the parity constraint on
the relative mask.
[Signed action](../../TDCSG/Physics/SharedClockSpinBasic.lean) ·
[Relative comparison and optimal cost](../../TDCSG/Physics/SharedClockSpin.lean)

The five supports at indices $0,1,2,4,6$ are pulled back through suffixes
in multiplication order. The exclusive-or of supports $0,2,4$ is
$\{0,5\}$. In a downstream kernel check `spinTenMask` is injective on
`Fin 32`. Each word has ten blocks and the positional certificate rules
out fewer. This accounts for all actual word lifts over the shared
permutation on the register. Adding a full turn inside a block can increase
the individual turn count.
[Support and action certificates](../../TDCSG/Physics/SharedClockSpin.lean)

Independent breadth-first search on six labels and twelve signed labels
found 120 positional permutations and 3,840 signed permutations, with 32
lifts over each positional permutation. All 32 over the shared swap have
cost ten, and either square registration alone costs seven. The search
also checks both cost-nine axes. All 18 positional permutations of base
cost eight, nine or ten have all 32 lifts at their base cost. Of the 24
permutations of base cost seven, six have 32 lifts at that cost, four have
24 and fourteen have 16. Each permutation of base cost at most six has a
more expensive lift. These additional shortest-lift counts are finite
computational checks.

With distinct centres $c_A,c_B$, two distinct common sites $p,q$ on a
single active cycle of each generator give a discriminating test for
transport. The squared phases along the two single-disk paths from $p$
to $q$ are $(q-c_A)/(p-c_A)$ and $(q-c_B)/(p-c_B)$. They differ, since
equality would give $(q-p)(c_A-c_B)=0$. Such paths obstruct a site frame
with sign-only transports. Comparison over an entire permutation requires
agreement at every site. The square puts its two common labels on
distinct right cycles. The next test is a different register with two
words that agree at every site but have distinct squared phases.

## Reproduction

The targeted build, both main source checks and both author replays passed.
The hinge replay exercised $(4,3)$, $(3,3)$ and $(2,2)$, and the square
replay printed 32 distinct masks. Fresh checks through the two public
modules also exercised the mixed-order hinge, the odd–odd transposition
obstruction, the even–even singleton obstruction, the exact shared image
tuple, the negative full turn `[(false, -4)]` on both spin coordinates, the
all-six mask at ten, and injectivity of the 32 edits. The audited
declarations `mixed_cycle_mem_positionGroup`, `exists_word_iff`,
`phase_product`, `classification`, `relative_masks`, `eval_spinChart`,
`swaps_iff_run_ten`, `relativeSpin_existsUnique`, `relativeSpin_optimal`
and `card_range` report only `propext`, `Classical.choice` and `Quot.sound`.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.HingePosition TDCSG.Physics.SharedClockSpin
lake env lean TDCSG/Physics/HingePosition.lean
lake env lean TDCSG/Physics/SharedClockSpin.lean
lake env lean --run scripts/physics/HingePosition.lean
lake env lean scripts/physics/SharedClockSpin.lean
```

The graph search closes under a block because signed exponents reduce
modulo 8 and 4 for the two lifted generators, and modulo 4 and 2 for the
two positional generators. Residue zero represents an idle block that can
be dropped. To replay the counts, run the following with Python 3.

```python
from collections import Counter, deque
from itertools import product

def compose(left, right):
    return tuple(left[j] for j in right)

def powers(generator, order):
    identity = tuple(range(len(generator)))
    power = identity
    for _ in range(order):
        yield power
        power = compose(generator, power)
    assert power == identity

def distances(generators):
    identity = tuple(range(len(generators[0])))
    table = {identity: 0}
    queue = deque([identity])
    while queue:
        old = queue.popleft()
        for generator in generators:
            new = compose(generator, old)
            if new not in table:
                table[new] = table[old] + 1
                queue.append(new)
    return table

def lift(permutation, reversals):
    return tuple(2 * permutation[i] + (sign ^ (i in reversals))
                 for i, sign in product(range(6), range(2)))

left = (3, 0, 1, 2, 4, 5)
right = (4, 5, 2, 3, 0, 1)
positions = distances([*powers(left, 4), *powers(right, 2)])
lifts = distances([*powers(lift(left, {1}), 8),
                   *powers(lift(right, {4, 5}), 4)])
costs = {position: Counter() for position in positions}
for signed, cost in lifts.items():
    position = tuple(signed[2 * i] // 2 for i in range(6))
    costs[position][cost] += 1

assert len(positions) == 120 and len(lifts) == 3840
assert all(sum(cost.values()) == 32 for cost in costs.values())
target = (1, 0, 3, 2, 5, 4)
assert [p for p in positions if p[:4] == target[:4]] == [target]
assert costs[target] == Counter({10: 32})
for i in (0, 2):
    assert min(cost for p, cost in positions.items()
               if p[i:i + 2] == target[i:i + 2]) == 7

for reflection in range(4):
    square = tuple((reflection - i) % 4 for i in range(4))
    position, = (p for p in positions if p[:4] == square)
    assert costs[position] == Counter({9 + reflection % 2: 32})

for cost in range(11):
    counts = Counter(costs[p][cost] for p, base_cost in positions.items()
                     if base_cost == cost)
    print(cost, sorted(counts.items()))
```

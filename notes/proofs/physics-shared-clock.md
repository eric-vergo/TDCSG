# One swap at two registrations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At radius two, use a left quarter-turn and a right half-turn. Swapping
ticks 2 and 3 costs **seven signed powers** at either angle $-\pi/4$
or $3\pi/4$ alone. Requiring the same word at both angles costs
**ten**. In chronological order one shortest word is

$$L R L^3 R L R L^3 R L R.$$

Here $L$ subtracts one tick. The Lean list reads from right to left.
Only planar endpoints are prescribed. The count concerns signed blocks,
with no spin calibration or acquisition count attached.
See [single_costs, ten_spec and shared_cost](../../TDCSG/Physics/SharedClock.lean).

## Which registrations can share a word?

At level $p$ let $T$ be the possible shifts of the reference phase
$u$ by whole ticks, using $u\exp(-2\pi i s/p)$ at shift $s$.
For the pair request $(a,b)\mapsto(c,d)$ write $e=b-a$ and $f=d-c$.
At every shift we prescribe the following images on the same register.

$$a-s\mapsto c-s,\qquad b-s\mapsto d-s.$$

If $e=f$, a single left power suffices at radius at least one.
If $e\ne f$, a necessary condition at **every level and radius** is

$$T\cap(T+e)=T\cap(T+f)=\varnothing.$$

Shifts $s,s+e$ identify two inputs with different targets. Shifts
$s,s+f$ identify two targets with different inputs. Either contradicts
the disk permutation. See [shared_iff, translation and necessary](../../TDCSG/Physics/SharedClockBasic.lean).

On the radius-two square with $u=\exp(-\pi i/4)$ and distinct ticks in
each pair, the condition is also **sufficient** when $e\ne f$.

- A singleton uses the [seven-block construction](physics-thick-clock.md).
  The empty set imposes no condition.
- With two or more shifts, the two tests force exactly two opposite
  shifts $s,s+2$ and $f=-e$ with $e$ odd. The four prescriptions cover
  the main register and force the reflection $i\mapsto a+c-2s-i$.
  Its minimum is nine for $a+c$ even and ten for $a+c$ odd.

For instance, with shifts $0,2$, sending $(0,1)$ to $(0,3)$ costs
nine. Swapping $(2,3)$ costs ten. Shifts $0,1$ forbid this swap at
any length. See [square_iff, opposite_shifts and multiple_cost](../../TDCSG/Physics/SharedClock.lean).

## The finite certificate

At the reference angle the active ticks are 0 and 1. Label their
reflections 4 and 5. A left power fixes both bays, while $R$ exchanges
0 with 4 and 1 with 5. The second phase is shift 2. Its swap of
2 and 3 therefore exchanges 0 and 1 on the reference register.
[signed_step and eval_position](../../TDCSG/Physics/SharedClockGeometry.lean)
prove the correspondence on six distinct physical points for every
integer power and every word.

The [certificate](../../TDCSG/Physics/SharedClockTable.lean) indexes
permutations by the ordered images of 0, 1 and 2. Lean checks that the
remaining three images follow the table under each generator and that
the distance starts at zero and increases by at most one per block.
Each distinct triple other than the initial one has a step lowering its
distance by one. Reversing these steps realizes every row at its stated
cost. Thus exactly $6\cdot5\cdot4=120$ permutations are reachable.
The common swap forces triple $(1,0,3)$, of cost ten. For the second
angle alone, every triple $(1,0,z)$ with $z\ne0,1$ costs at least seven.
The first angle uses the exterior reversal bound.

Sufficiency for general widths and levels remains open here.
The reflection with triple $(1,0,3)$ exchanges the two bays.
[The spin calculation](physics-shared-clock-spin.md) gives all
32 possible relative sign patterns on these six sites at the
minimum cost of ten signed blocks.

## Replay

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.SharedClock
lake env lean scripts/physics/SharedClock.lean
```

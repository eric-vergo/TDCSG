# Independent review of two erasures and one survivor swap

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Both main Lean results pass.** I recompiled the five modules and
tested fresh examples through `TDCSG.Physics` before reading the guides.
The axiom checks for the main theorems, purity transfers, orbit bounds
and weighted constructions gave only `propext`, `Classical.choice` and `Quot.sound`.

## One shared qutrit encoder

[JointTail.qutrit_root](../../TDCSG/Physics/QutritGap.lean) uses the
same isometry on both cuts. The targets are arbitrary density matrices
tensored with the flat reference. The **unhalved** trace errors satisfy
$x+y\ge(\sqrt{401}-3)/21>0.81$. I checked the partial trace, including
the transpose of the complementary Gram matrix, and the two purity
estimates. In the target eigenbasis the smaller ray has mass at most
$3x/4+x/2$. The resulting purity bound requires $x\le2/5$.
My downstream test stored the three columns at $000,010,001$.
The first cut has zero error against the zero basis state. The other
error obeys the full lower bound for every density target. Allowing
different encoders would permit both single-cut errors to vanish.

The [perfect-cut optimum](physics-qutrit-gap.md#if-one-cut-is-perfect)
passes as a **written proof**. With $y=0$ the erased-reference rank
forces a pure erased state. The remaining three-plane has unit normal
with Schmidt coefficients $s,t$. Write $h=s+t$ and $L=\sqrt{5+8st}$.
Using the guide's ordered blocks I checked in Lean that the scaled
witness $LH$ pairs with $\Delta=3D_A-\sigma\otimes I$ to give
$L+1+4h(s+t)=L+L^2$. At equality the sign condition on nonzero
eigenvectors forces commutation. I checked both commutator entries
in Lean on the explicit six-by-two amplitude. They force
$\sigma_{01}=0$ and $2\sigma_{00}=t^2+t/h$ even at the endpoints.
The two block gaps $tL/h,sL/h$ dominate their respective traces and
the unused entries contribute one. Thus the unique optimum at fixed
normal costs $(1+L)/3$, ranging from $(1+\sqrt5)/3$ for a product
normal to $4/3$ for equal coefficients. The full reduction and
optimality proof remain to be formalized. The unrestricted minimum
is open. A useful next test is to project onto the leading erased
ray for small $y$ and bound the change when restoring an isometry.

## One hidden route

[SingleSwap.sharp_dimensions](../../TDCSG/Physics/SingleSwapExamples.lean)
holds for normalized nonzero route amplitudes. My test used $(4/5,3/5)$
and checked that dimension ten belongs to the fixed-pair set and is
excluded after exchanging rows 25 and 26. With the minus route absent,
rows 0 through 16 would already transmit dimension 17 on the plus
route. Decoder completeness and the hidden route matter.

The signed ranks concern **unweighted** branches $F,G$ for erased
label 1. I checked in Lean that the exchanged minor of $aF+bG$ has
determinant $a^2-b^2$.
Both weighted signs at the test amplitudes have determinant $7/25$,
giving rank ten with the eight one-sided pairs. Dividing out the
amplitudes restores the rank-nine argument. On the two diagonal cells
the orbit counts are $5,2$ before exchange and $5,1$ after. The
[general converse](../../TDCSG/Physics/SingleSwap.lean) and written
construction agree for injective route packings. A single diagonal
uses normalized orbit sums. Matching opposite diagonal orbits uses
half the column mass on each, even when the orbit sizes differ.

I independently counted erased-word frequencies on the regenerated
crop and recovered the receiver permutation by matching survivor words.
The pruning histories were $1069,223,47,27,27$ and $1069,187,9,0,0$.
The first core has one fixed point. Each exchanged receiver word has
exactly one minus preimage in the entire crop. The guarded
[replay](../../scripts/physics/SingleSwap.lean) also passed both split checks
and both rational mass certificates. The crop data are executable
evidence. The [stability estimates](physics-single-swap.md) are
written proofs for isometric encoding and a complete decoder.
For $K=10$ and fair routes the core bound is $1/200$. On the crop
the recurrence has multiplier $41$ and four steps, giving
$1/(10(41^4-1))=1/28{,}257{,}600$. These lower bounds concern entanglement infidelity
on the flat input. They cannot be substituted for the qutrit trace errors.

## Replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.QutritGap TDCSG.Physics.JointTail \
  TDCSG.Physics.SingleSwap TDCSG.Physics.SingleSwapRecovery \
  TDCSG.Physics.SingleSwapExamples TDCSG.Physics.LossCirculationData \
  TDCSG.Walls.MarkerAnnuli
lake env lean scripts/physics/QutritGap.lean
lake env lean --run scripts/physics/SingleSwap.lean
~~~

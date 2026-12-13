# Common translations on a compact set

Authors Eric Vergo and OpenAI GPT-6.3 Astra

## Statement

Let A and B be the clockwise turns of order n about −1 and 1, and write
q = exp(−2πi/n). Suppose that n is positive, the orbit of −1 at radius r
is infinite, 0 ≤ r < s, and K is compact. Assume that each z in K can
approach −1 arbitrarily closely by strict moves at s. For every ε > 0
there is a single v with 0 < |v| < ε such that, for **every** k ≥ 0
and z in K, the global translation by qᵏv has a strict representative at z.
The representative can depend on k and z.

The proof is `compactTranslations` in
[CommonTranslations](../../TDCSG/Continuation/CommonTranslations.lean).
Replay with `lake build TDCSG.Continuation.CommonTranslations`.

## Proof

An infinite orbit in a compact region gives arbitrarily close distinct
endpoints with equal linear part by the finite number of slopes. In
coordinates this gives frames f and g reachable at −1 at radius r with
f(z) = g(z + v) for arbitrarily small nonzero v. This is the existing
`exists_nonzero_frameShift_norm_lt` theorem.

1. Precompose both frames with the same power of A, which fixes −1.
   This supplies the same assertion for every qᵏv. The required precomposition
   has slope q⁻ᵏ and can be written with nonnegative exponent k(n − 1).
2. If x and x + v both lie in the open ball of radius s − r around −1,
   run f from x and reverse g from their common endpoint. At every prefix
   the perturbation of the original trajectory has the same norm as the
   perturbation of the seed. Thus both paths are strict and their composite
   is globally the translation by v.
3. Consider all (x,d) for which *one* affine map h sends x and x + d
   strictly into that ball, meaning that h itself is strictly realizable at
   both seeds and both images lie there. This set is open, by taking the
   union over h, and contains K × {0}. Compactness gives a uniform δ > 0
   for all x in K and |d| < δ.
4. Choose |v| < min(δ,ε) and set d = qᵏv. The displacement between the
   two images under h is qʲd for some j because its slope is an nth root
   of unity. Step 1 supplies this displacement, and step 2 realizes it.
   Conjugating back by h transports x to x + d by a translation. Keeping
   the affine label throughout is essential for the conclusion.

## The working core

Take K to be the union of the two closed disks of radius 1 + 1/20. For
equal admissible orders and s above the universal infinitude radius T,
one can take r = T. For every open seed choose a radius strictly between
T and s still containing the seed. Full density there gives strict
approximation of both −1 and zero at s.

At the fivefold endpoint S = T the inner pentagon distance √5 − 1 exceeds
1 + 1/20. Every vertex farther from the other centre than the common
corners is at least S away from it. Hence K avoids the necklace, and
[the classification](continuation-five.md) gives the same approximation.
For infinitude below S at −1, use the strict word taking −1 to a seed z
with |z| ≤ 1/2. The infinite critical orbit at zero transfers to z at
critical radius plus |z|, still below S. Taking the larger of this bound
and the word radius gives the required r.

These are `coreTranslations` and `left_infinite_below`. The two descent
lemmas `strict_to_small` and `closed_to_small` use the closed target ball
of radius 1/100 at zero. The strict lemma excludes the outer rim and,
at S, the necklace. The closed lemma allows both.

## Large-radius coordinates

[NormalForm](../../TDCSG/Continuation/NormalForm.lean) separately proves
a constructive decomposition for n ≥ 4. Each global motion is a power
of A followed by an integer combination of qʲ · 2(1 − q), 0 ≤ j < n.
Prepending a letter changes the rotation exponent and contributes at
most one signed vector. No linear independence is claimed. The rotation
costs at most |x| + 1 at x and sends it within |x| + 2 of zero.
The word A⁻¹ then B realizes 2(1 − q). Conjugating by powers of A
gives every indicated direction with uniform cost. Each sign is
available at x whenever |x| + 16 ≤ r. These bounds suffice for the
construction and are not asserted to be optimal.

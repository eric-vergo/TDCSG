# From disk returns to suspension surfaces

Eric Vergo and OpenAI GPT-6.3 Astra

See [the integrated account](../suspension.md) for the sharp theorem,
proofs, examples, experiments and literature. The following research
questions concern stronger requirements on a selected return.

## 1. Approach the order-seven threshold

Look for two finite translation covers at successively smaller radii,
checking the closed endpoints of each piece. Track the total width of
the split chord and the number of words in each cover. Uniform positive
width and bounded cover size down to the threshold would let us apply
the [split-chord limit argument](../../TDCSG/Family/SplitChordLimit.lean).
Watch for collapse of the scale in the [close-pair construction](../order-seven/seven-close-pair.md).

## 2. Keep a fixed direction

At order five test larger families of disjoint copies using words with
different translation parts. The [five rotated copies](../proofs/suspension-sheets.md)
provide a baseline. For $E=\zeta-\zeta^2$, $\zeta=\exp(2\pi i/5)$,
the intersection equation $tE-1=\zeta^k(sE-1)$ has candidates
$(\varphi-1,1)$ and $(0,\varphi)$ for $k=1,2$. The half-open convention
excludes both. For new copies check the endpoints, costs and multipliers
with the three-square L and five-square staircase first. Then ask whether
one fixed speed can serve every degree at the critical radius.

## 3. Control intermediate visits

For each piece of a proposed placement, intersect the affine image under
each nonempty proper prefix with every half-open section. Record isolated
contacts separately from overlaps. A successful avoidance check would
give a first visit along the specified itinerary. A first return of a
single deterministic disk map would also require consistent choices of
the next letter wherever different paths meet.

For the opposite extreme, vary the packing and count skipped visits.
Fix $0<\eta<1/(2(d+1))$ and take arbitrarily large $k$ with
$\{k\tau\}\in(\eta,2\eta)$. From phase zero, each earlier visit to
$(0,\eta)$ lands inside the first packed interval. Density gives
arbitrarily many such visits before the selected step, which takes at
least $k$ moves. This is a written observation across different packings.
It suggests measuring the smallest possible worst-case skip count for
each degree.

## 4. Keep more than the section dynamics

1. Follow the right and left limits of each word switch through golden
   induction. Test whether a refined partition gives a substitution
   recording every contact and the clock measured in letters.
2. Compare the cost of a selected word with the infimum over all words
   having the same affine motion. Ask which contacts can be removed.
3. For a branch defined by $q\circ u=f$, study the agreement test near
   a critical point of $q$, where cancellation by local injectivity
   fails. Track the alternatives by lifting loops in the plane.

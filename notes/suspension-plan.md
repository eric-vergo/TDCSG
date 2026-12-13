# From disk returns to suspension surfaces

Eric Vergo and OpenAI GPT-6.3 Astra

## Research plan

1. Realize the fivefold and tenfold chord returns on tori. Transport the
   literal disk words, check each prefix and boundary contact, record the
   required radius and follow whole germs.
2. Test the [five-sheeted covering](proofs/suspension-torus.md) against
   marks, clocks, words, costs, germs and the full actions. Distinguish
   preserving selected returns from intertwining the disk generators.
3. Induce on smaller sections by first return. Determine the role of
   $\varphi^3$ and track what happens to the records carried by each step.
4. Compare suspensions with analytic continuation surfaces. Examine paths,
   lifts and loop actions on germs.
5. Seek higher genus from actual sections. Test partial maps at orders
   seven, eight and twelve and spell out where returns are defined.

Work locally on `codex/holonomy` with at most three GPT-6.3 Astra agents
at once, including independent review. Pair Lean statements and proofs
with reproducible experiments and a written account. Separate verified
results, experimental observations and research proposals.

## Research idea for square-tiled surfaces

Write the fivefold chord as $tE$, $-1\le t<1$, where
$E=\zeta-\zeta^2$ and $\zeta=\exp(2\pi i/5)$. Label five sheets by
the right-disk rotations $B^j$, $0\le j<5$. To test disjointness solve

$$
tE-1=\zeta^k(sE-1).
$$

For $k=1$ the candidate is $(t,s)=(\varphi-1,1)$ and for $k=2$ it is
$(0,\varphi)$. Reversing the pairs handles $k=4,3$. The half-open
convention excludes all four intersections, including the endpoint
that would otherwise glue two labels.

For horizontal and vertical gluing permutations $h,v$, undo the starting
rotation, execute the chord word, then rotate into the destination sheet.
A wrap crosses the horizontal identification before the top, so use
$v(h(j))$ on a wrap and $v(j)$ otherwise. Test the three-square
genus-two surface with $h=(0\ 1)$, $v=(0\ 2)$ and a five-square
genus-three staircase. Verify the disk tests, corner conventions,
connectedness and genus separately. Even a successful encoding specifies
a chosen return rule. The other disk words may leave the section or
connect states in additional ways.

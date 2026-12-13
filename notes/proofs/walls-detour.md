# Active translation detours

Suppose a word acts globally as translation by (d) and is exterior-active at
each point (x+kd) for (k\geq 0). Suppose another word acts globally as
translation by (c), with (\operatorname{Im}(d\overline c)\ne 0).
Then, for every sufficiently large natural number (K), there is a word
exterior-active at (x) that acts globally as translation by (Kc).

Let (R) be a radius beyond which the word translating by (c) is all active.
Choose a single integer (M\geq 0) satisfying
[
M|\operatorname{Im}(d\overline c)|
>R|c|+|\operatorname{Im}(x\overline c)|.
]
For every (j\geq 0), the imaginary part of
((x+Md+jc)\overline c) is (\operatorname{Im}(x\overline c)
+M\operatorname{Im}(d\overline c)), since (c\overline c) is real.
Its absolute value exceeds (R|c|) and is at most (|x+Md+jc||c|).
Consequently all repeats of the second word are active from the displaced
source (x+Md).

First take (M) copies of the word translating by (d), then (K) copies
of the word translating by (c). To close the detour, take the inverse of
the first leg. Since (c\ne 0), the point (x+Kc) eventually lies beyond
the radius for which the first leg is all active. At its image
(x+Kc+Md), the inverse leg is therefore active as well. Each inverse
letter tests the same disk, at the same distance, as its matching forward
letter. The two detour legs cancel their global displacements, leaving
the translation by (Kc).

The Lean proof is `TDCSG.Exterior.detour` in `TDCSG/Walls/Detour.lean`.
The same module exports `Active.reverse_inverse` and `far_along`.

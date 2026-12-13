# Active translation detours

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Suppose the unrestricted motion of a word is translation by $d$ and the word
is exterior-active at each point $x+kd$ for $k\geq 0$. Suppose another word
has unrestricted motion given by translation by $c$, where
$\operatorname{Im}(d\overline c)\ne 0$. Then for every sufficiently large natural
number $K$ there is a word exterior-active at $x$ whose unrestricted motion
is translation by $Kc$. In particular, its completed action sends $x$ to $x+Kc$.

Let $R$ be a radius beyond which the second word is all active. Choose a
natural number $M$ satisfying
$$
M|\operatorname{Im}(d\overline c)|
>R|c|+|\operatorname{Im}(x\overline c)|.
$$
For every $j\geq 0$,
$$
\operatorname{Im}((x+Md+jc)\overline c)
=\operatorname{Im}(x\overline c)+M\operatorname{Im}(d\overline c),
$$
since $c\overline c$ is real. Its absolute value exceeds $R|c|$ and is at most
$|x+Md+jc||c|$. Consequently all repeats of the second word are active from
the displaced source $x+Md$.

First take $M$ copies of the word translating by $d$, then $K$ copies
of the word translating by $c$. To close the detour, take the inverse of
the first leg. Since $c\ne 0$, the point $x+Kc$ eventually lies beyond
the radius for which the first leg is all active. At its image
$x+Kc+Md$, the inverse leg is therefore active as well. Each inverse
letter tests the same disk, at the same distance, as its matching forward
letter. The two detour legs cancel their unrestricted displacements, leaving
unrestricted translation by $Kc$.

The Lean proof is `TDCSG.Exterior.detour` in `TDCSG/Walls/Detour.lean`.
The same module exports `Active.reverse_inverse` and `far_along`.

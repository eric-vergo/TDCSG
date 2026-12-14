# Real seed translations for the fivefold disk action

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Use closed interior disks of common radius $r$ with centres $-1,1$.
The letters `a` and `b` turn the left and right disks clockwise by
$2\pi/5$. Uppercase letters are their inverses, and words are read from
left to right. Set

$$
A=3\varphi-4,\qquad
t_0=\frac{5-\sqrt5}{\varphi^2}=14-8\varphi,\qquad
t_1=\frac{t_0}{\varphi}=14\varphi-22.
$$

For real $x,x+d\in[-A,A]$ with $|d|\in\{t_0,t_1\}$, a word of at
most 22 letters moves $x$ to $x+d$. The same word works for every
$r\ge\sqrt{24-11\varphi}$, including equality. In particular it works
for every $r\ge5/2$.
[Lean statements](../../TDCSG/Walls/GoldenCostSeed.lean)

## Endpoint certificates

| Displacement | Starting interval | Word | Letters |
| --- | --- | --- | --- |
| $t_0$ | $[-A,11\varphi-18]$ | `ABABBABAABABBABAABAB` | 20 |
| $t_1$ | $[-A,18-11\varphi]$ | `BABBABabaBABAbabABAABA` | 22 |

The upper endpoints are $A-t_0$ and $A-t_1$. Reflecting through zero
exchanges the disks and changes the signs of the displacements.
The reflected words exchange `a` with `b` and `A` with `B`.

For each word and starting endpoint, subtract the current letter's centre,
multiply by $\zeta^4$ for a clockwise turn or by $\zeta$ for an inverse,
and add the centre back, where $\zeta=e^{2\pi i/5}$. The cyclotomic model
checks the squared distance at every turn and checks the two images.
Each preceding global rotation maps the starting interval onto the
segment between its current endpoints. If both endpoints belong to the
next closed disk, convexity puts the whole segment in it. The endpoint
images differ from their inputs by the same displacement, so the word
translates the whole interval. Lean checks all four words using integer
arithmetic and the exact sign test in $\mathbb Z[\varphi]$.
[Cyclotomic model](../../TDCSG/CriticalRadius/Five/Cyclotomic.lean)

For $t_1$ starting at $-A$, the point relative to the right centre before
letter 8 is $-5-2\zeta-\zeta^2-3\zeta^3$. Its squared norm is
$24-11\varphi$, so the common radius bound is attained by this word.
The inequalities $21/13<\varphi<13/8$ give
$24-11\varphi<3+2\varphi<25/4$.

## Circle return

The identities in the displacement formulas give $t_0+t_1=2A$. On
$[-A,A)$, use the $+t_0$ word for $x<A-t_0$ and the $-t_1$ word for
$x\ge A-t_0$. Both apply at the seam, and the second chooses the
representative $-A$. Under the coordinate $u=(x+A)/(2A)$, the two branches
implement addition by $t_0/(2A)=1/\varphi$ modulo one. The branch words
take 20 letters before a wrap and 22 on a wrap.

## Replay

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Walls.GoldenCostSeed
```

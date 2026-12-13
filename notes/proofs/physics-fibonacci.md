# Fibonacci records of fivefold disk returns

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see LICENSE

Two legal paths give the two [memory records](physics-code.md). The order
of their wraps distinguishes them even though their total lifted transport
agrees. All theorem names below are in TDCSG.Physics.Fibonacci.

## Reading the disk

In [Fibonacci.lean](../../TDCSG/Physics/Fibonacci.lean), start at normalized
coordinate $0\le x<1$ on the fivefold critical chord and let
$\alpha=\varphi-1$. The concatenated disk word is valid for every finite
number of returns (path_valid). Subtracting consecutive path lengths
shows that return $k$ takes five letters plus the bit
$$
L_x(k)=\lfloor x+(k+1)\alpha\rfloor-\lfloor x+k\alpha\rfloor.
$$
This bit is one precisely for a six-letter return (return_length,
record_eq). The signed index extends the formula to both directions.

| $x$ | Cumulative wraps including the start | Six returns |
| --- | --- | --- |
| $1/10$ | 0 0 1 1 2 3 3 | 010110 |
| $1/5$ | 0 0 1 2 2 3 3 | 011010 |

Theorem six_returns identifies these with the two Code.six words.
Each path takes 33 letters. Both have period coordinates $(3,6)$ and
lifted transport equal to the negative affine frame of that period
(six_transport). Cyclic shifts belong to the memory construction.
Moving the last bit to the front produces two initial zeros in either
case, impossible because $2\alpha>1$ (shift_five_illegal).

## The characteristic intercept

At $x=\alpha$, the zero-based positions of the ones are exactly
$$
t_n=\left\lceil\frac{n+1}{\alpha}\right\rceil-2
   =n+\lfloor(n+1)\alpha\rfloor,\qquad n\ge0.
$$
Indeed the bit at $k$ detects an integer in
$((k+1)\alpha,(k+2)\alpha]$. Solving for $k$ gives the ceiling formula.
Use $1/\alpha=1+\alpha$ and irrationality for the second equality
(ones, start_beatty). The gaps are $1+L_\alpha(n)$, so the block starting
at $t_n$ reads 10 for a one and 1 for a zero. Theorem fixed_point proves
that substituting the first $n$ bits gives exactly the first $t_n$ bits.
Since $t_n\ge n$, this determines the whole word. The unequal block
quantum memory extension is a separate question.

## Finite erasure and the choice of endpoints

[FibonacciErasure.lean](../../TDCSG/Physics/FibonacciErasure.lean)
proves uniqueness of the half-open intercept from any surviving forward
record after finitely many known deletions (record_recover), and likewise
for signed indices (recover). For $x<y$, write $d=y-x$. An open interval of
phases $z$ satisfies $0<z<1-\alpha<z+d<1$. Every forward tail of the
irrational rotation visits it, giving different bits (separate).

In the product closure, taking $x$ to 1 from below gives the ceiling
version of $L_0$ (upper_mem). Irrationality makes the ceiling exceed
the floor by one at every nonzero multiple of $\alpha$. Only bits $-1$
and $0$ differ, so losing those two sites destroys uniqueness (seam,
seam_erasure). These are classical uniqueness statements.

A further question is whether a finite erased set defeats uniqueness in
the closure exactly when it contains adjacent indices. One route is to
extract a convergent subsequence of intercepts and approach its limit
from one side. This should reduce every ambiguity to a translate of
the seam pair. The full classification remains open here.

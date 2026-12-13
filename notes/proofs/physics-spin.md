# Spin transport along prescribed returns

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see LICENSE

[SpinTransport](../../TDCSG/Physics/SpinTransport.lean) and
[SpinHolonomy](../../TDCSG/Physics/SpinHolonomy.lean) use the clockwise lift
selected by continuous rotation from the identity in
[SpinPath](../../TDCSG/Family/SpinPath.lean). The sign depends on that choice
and on the literal word.

## From gates to a unitary transport

Write \(F(z)=\begin{pmatrix}1&z\\0&1\end{pmatrix}\),
\(D(s)=\operatorname{diag}(s,\bar s)\) and \(s=e^{-\pi i/n}\).
At an active letter of centre \(c\), put \(u=s\) for a forward letter
and \(u=s^{-1}\) for its inverse. Outside the closed disk put \(u=1\).
The gate is \(F(c)D(u)F(-c)\). Its product, with the earliest gate on the
right, acts on every spinor exactly as the existing bundle permutations
(`bundleWord_apply`). This includes inverse letters and inactive tests.

For a valid word taking \(z\) to \(y\), let \(e\) count forward letters
minus inverse letters. Successive frames cancel, giving
\[
 M F(z)=F(y)D(s^e).
\]
This is `liftedWord_frame`. The moving-frame product \(F(-y)MF(z)\) is
unitary (`moving_frame`) with determinant one. The original gate fails
unitarity for nonzero centre and nonreal phase since the inner product of
its columns is \(\bar u(\bar u-u)c\ne0\) (`spinPhaseMatrix_not_unitary`).
Equivalently the original action preserves the varying norm
\(\|v\|_z=\|F(-z)v\|_2\). If coordinates change by unitary matrices
\(G(z)\), the transport becomes \(G(y)D(s^e)G(z)^{-1}\).
Interior factors cancel in a product, and a closed path changes by
conjugation. These norm and gauge consequences follow algebraically from
the frame formula. A moving frame here involves a nonunitary shear in
the original fixed metric.

## The sign and the cover

| Order | Signed turns in the three branches | Moving-frame scalars |
| --- | --- | --- |
| 5 | −5, 5, 0 | −1, −1, +1 |
| 10 | 0, 0, 0 | +1, +1, +1 |

The table follows from the checked words (`five_branches`, `ten_branches`).
For \(x\in[0,1)\) and \(N\) returns put \(p=(\lfloor x+N\tau\rfloor,N)\).
The full matrix equals
\[
 M=\chi(p)F(C.\mathrm{period}(p)),\qquad
 \chi_5(m,k)=(-1)^{k-m},\qquad \chi_{10}(m,k)=1.
\]
See `five_lifted_path` and `ten_lifted_path`. Each short fivefold branch
contributes one minus sign. The number of short branches is six times
the return count minus the letter length, hence
\(N-\lfloor x+N\alpha\rfloor\) by the clock theorem. The right-hand
branch conventions include ties.

The character multiplies under addition (`fiveSign_add`), so these
matrices extend to a lattice representation by additivity of periods.
Under the torus cover \((m,k)\mapsto(-5m+2k,k)\), the new exponent differs
by \(2(3m-k)\). The pullback retains the fivefold character, negative
already on \((0,1)\), while tenfold transport is trivial
(`fiveSign_cover`, `cover_character_nontrivial`). Separately, the actual
section projection sends \(9/50\) to \(1/10\), both strictly inside their
first branches. Their one-step signs differ (`regular_mismatch`).
This comparison uses the stated frames. A sign along an open segment
can change with endpoint gauges. The lattice obstruction concerns closed
cycles of the flat local system, even though the irrational orbit itself
does not close.

## What the sign measures

On a single isolated state a scalar minus sign leaves the ray and
measurement probabilities unchanged. Two coherent paths with common
endpoints and the same remaining transport can give amplitudes
\((v+v)/2=v\) or \((v-v)/2=0\) at a balanced output. This requires a
phase reference, coherent recombination and matched other phases. The
disk dynamics alone supplies none of that apparatus.

A full active turn inserted before a word fixes the planar input and
negates the final spinor (`bundleWord_insert`). Also replacing the active
generator lift by its negative multiplies each valid word's matrix by
\((-1)^{\mathrm{length}}\), including inverse letters. This removes both
negative branch signs at order five. [SpinFive](../../TDCSG/Family/SpinFive.lean)
proves a sign kernel and existence of a splitting there. The path-selected
generators do not themselves give a section, since their fifth powers
act by disk signs.

## Further holonomy questions

The character specifies a flat sign line. A spin structure additionally
requires a double cover of oriented orthonormal frames with the spin
action on each fibre. On a framed torus one can twist a reference spin
structure by the line. No such frame-bundle construction is formalized
here.

For the square gluings in [OrigamiWords](../../TDCSG/Suspension/OrigamiWords.lean),
the sheet word prefixes \(j\) right turns and appends \(k\) inverse right
turns. Its extra half-phase is \(s^{j-k}\), so intermediate labels cancel
and a return to the initial sheet retains the base sign. A next proof
would specialize the frame theorem to journeys and compute the restriction
of the lattice character to closed sheet cycles. Extending a spin
structure across cone points would separately require checking the
winding of the tangent frame around each vertex.

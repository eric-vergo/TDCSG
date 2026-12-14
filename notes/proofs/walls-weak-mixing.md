# The sharp weak mixing threshold for fivefold disk turns

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $P$ be normalized area on the union of the two closed disks of
radius $r>0$ centered at $-1,1$. The fivefold disk group acts by turns
on the closed disks, including their rims. Put $S=2\sqrt{4-\sqrt5}$.

**Theorem.** Every finite-dimensional invariant subspace of complex
$L^2(P)$ consists of almost everywhere constant functions if and only
if $r\ge S$. This is weak mixing in its spectral formulation.
[WeakMixing](../../TDCSG/Walls/WeakMixing.lean) proves
`TDCSG.Five.weak_mixing_iff` for every $L^p$ exponent. Pullback by
$g$ and pullback by $g^{-1}$ give the same invariance requirement
because the quantifier runs over the group.

## A local constraint propagates

Consider equal nonzero order $n$ and a connected open region $\Omega$
where the strict orbit of every point is dense in $\Omega$. Suppose
$F$ maps the plane to a finite-dimensional complex vector space and
$F(g_c x)=A_c F(x)$ for each of the two disk turns $g_c$, everywhere.
The two fixed linear maps $A_c$ may be singular and need satisfy no
group relations. No regularity of $F$ is needed.

For a subspace $W$ put $P_W=\Omega\cap\operatorname{int}(F^{-1}W)$.
Take $D$ of least dimension with $P_D$ nonempty, allowing dimension
zero. Every $x\in\Omega$ reaches a point of $P_D$ by strict turns.
**Go back from that point to $x$.** A strict turn is an open rotation
on a neighborhood and sends values in $W$ to values in $A_c W$.
Inverse turns can be replaced by forward turns inside the same disk.
Thus $x\in P_W$ for some $W$ of dimension at most $\dim D$.

If $x$ lies in the closure of $P_D$, then $P_W$ meets $P_D$.
Their intersection is $P_{W\cap D}$, so minimality gives $W\subseteq D$.
This proves that $P_D$ is relatively closed, hence all of $\Omega$.
Any other subspace containing the values on an open patch contains
$D$ by the same intersection argument. This is `mem_of_strict_dense`
in [WeakMixingSpan](../../TDCSG/Walls/WeakMixingSpan.lean).

For $r>1$ the open union minus finitely many points is connected.
Each punctured disk is the image of a finitely punctured plane under
a homeomorphism onto the disk, and the open overlap survives.
Each turn fixes an open patch outside its disk in the other disk,
using the real points $r$ and $-r$ before removing exceptions.
Apply the constraint lemma to the fixed subspace of each $A_c$.
Both turns preserve all field values on the punctured union.

## Passing to normalized area

For $r=S$ the [eight necklace points](../../TDCSG/Continuation/Five.lean)
are precisely the exceptions to strict density in the open union.
For $r>S$ every open seed has strict density by
[`strict_dense_of_superRadius_lt`](../../TDCSG/Walls/PhaseSeparationThreshold.lean).
Removing the same eight points throughout costs zero area.
Passing from the closed union to the open union also costs zero area.

Allow a separate null exception for each field equation. Intersect
the good set with all its group preimages. The group is countable
and [preserves normalized area](walls-measure-transport.md), so the
resulting set is invariant and conull. Extend the field on this set
by zero elsewhere. Linearity gives both equations everywhere.
The pointwise result now gives invariance under every word on the
conull set. For a field measurable in the completion with countably
many measurable sets separating target points, ergodicity forces
almost everywhere constancy. This proves `ae_eq_const_of_equivariant`.

Finally take the vector of representatives of a basis of the invariant
subspace. The expansions of its pullbacks give two fixed matrices.
The equalities hold almost everywhere since there are only finitely
many coordinates. Every vector in the subspace is a fixed linear
combination of these almost everywhere constant functions. Conversely
the indicator of an invariant set spans an invariant line, so the
spectral condition implies ergodicity. The
[ergodicity threshold](walls-measure-transport.md) gives sharpness.

The proof concerns the entire group. It gives no decay rate and
is compatible with the [absence of a spectral gap](walls-golden-modes.md).
The diagonal action on pairs and strong mixing are separate questions
for formalization.

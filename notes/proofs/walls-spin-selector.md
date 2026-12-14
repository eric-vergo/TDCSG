# Positive selectors for lifted disk words

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## The controlled comparison

Fix an order $n>0$, radius $r>0$, seed $z$, and two literal words $u,v$.
Write $y_w$ for the planar endpoint of a word and $s_w$ for its first
moving-frame phase. `wordLift_fst` and `wordLift_snd` identify the lift
with the planar word and the bundle word. The lift uses the closed-disk
test, so inactive letters use the identity and rim letters act.
`word_apply_frame` gives the doublet matrix
$$
 F(y_w)^{-1} M_w(z)F(z)=\operatorname{diag}(s_w,\overline{s_w}).
$$
On the counting-measure site register, `transport_ket` uses the existing
linear isometric equivalence `SpinKL.error` to send $|z\rangle$ to
$s_w|y_w\rangle$. `controlledTransport` is the direct sum of the two
isometries on orthogonal path flags. [Lean word bridge](../../TDCSG/Walls/SpinSelectorBasic.lean).

For $\psi_z=|z\rangle$, the overlap
$B=\langle U_u\psi_z,U_v\psi_z\rangle$ is zero at different
endpoints and is $\overline{s_u}s_v$ at a common endpoint. In the
second case this is the phase of the literal closed word that applies
$v$ and then reverses $u$, as `relative_loop` shows.
A change of moving-frame phase at the common source and destination
multiplies both arms equally. An independent phase drift on the arms
multiplies the overlap by $\overline c d$, and `quadrature_rephased` gives
the exact change in the phase setting. Calibrating this relative phase
is needed to recover a particular holonomy.

Use the fixed triangle and orthonormal tags of the [positive selector](physics-loop-selector.md).
At relative setting $\alpha$ with $|\alpha|=1$, and reference-flag
weight $q\in[0,1]$, the attained least squared error is
$$
 E_\alpha=\frac{\left(q+(1-q)(1+\operatorname{Re}(\alpha B))/2\right)^2}{9}.
$$
The preparation uses the two output states directly. At $q=1/2$,
readings at $1,-i$ with absolute errors $\varepsilon_0,\varepsilon_1$
recover $B$ within $36\sqrt{\varepsilon_0^2+\varepsilon_1^2}$.
This is a bound on errors in the **optimum values**. It presupposes
coherent access to the two specified lifts, flag and tag preparation,
and a way to estimate the optimum values. The mathematical isometry
alone supplies no experimental method for calibrating a controlled
lift or certifying an optimum. Direct interference could read the
flags if they are measurable. [Lean selector bridge](../../TDCSG/Walls/SpinSelector.lean).

At known $n$, a single exact reading suffices for a closed word
at setting $\alpha=e^{-\pi i/(4n)}$. If two candidates give equal
real quadratures, their rotated unit phases are either equal or
conjugate. The conjugate case would force $\alpha^{4n}=1$, whereas
the chosen setting gives $-1$. The strictly increasing balanced
response therefore separates the possible $2n$-th roots.
For deterministic noise on the full root group, the following written
calculation gives the exact discrimination threshold for this setting.
The sorted quadratures are the cosines of the odd multiples of
$\pi/(4n)$ between $0$ and $\pi$. With $c=\pi/(4n)$ the
smallest adjacent quadrature gap is
$\Delta_x=2\sin(c)\sin(2c)$, at each end of the sorted list.
A pair's squared optimum gap is its quadrature gap times
$(6+x+x')/144$, so the smallest optimum gap occurs at
$x=-\cos c,\, x'=-\cos(3c)$. The supremum uniform absolute noise
radius for unambiguous recovery is
$\Delta_x(6-\cos c-\cos(3c))/288$. The midpoint reading becomes
ambiguous at equality. This threshold scales as $n^{-2}$ on the full
root group. A seed with fewer attainable phases can have a larger
separation. At the tenfold left center, repeated left turns realize
the full group. The two-setting error bound remains uniform in $n$.
[Lean exact one-setting theorem](../../TDCSG/Walls/SpinSelectorFinite.lean).

## Transported membership

For a probe consisting of a transport $g$ and a target disk, apply a
chosen lifted word for $g$, make one full turn in the disk, and undo
the transport. The full turn fixes the plane and multiplies the spinor
by $-1$ exactly if $g(z)$ is in the target closed disk. Inactive
points give $+1$, also when the transport stage has inactive letters.
`wordLift_surjective` makes the conjugated lift a literal word.
`inner_transport_probe_append` compares a reference word $w$ with
the same word preceded by the probe. The two paths share their endpoint
and the common remaining phase cancels.

At the real setting the hit optimum is $q^2/9$, and the miss optimum
is $1/9$. Threshold at $(1+q^2)/18$. The sharp noise condition
is $\varepsilon<(1-q^2)/18$. The two closed error intervals meet
at equality. The best binary choice within this selector preparation
is $q=0$, with cutoff $1/18$, while the balanced preparation has
cutoff $1/24$. With $q=0$ the third flag is absent and the coherent
comparison of the two paths is still present. If there is an unknown
phase offset of magnitude at most $\delta<\pi/2$, a written extension
replaces the cutoff by $(1-q^2)\cos(\delta)/18$. The closest responses
occur at the extreme allowed offset, at quadratures
$-\cos\delta,+\cos\delta$.

## Unconditional transport and a spatial reference

With only the outgoing doublet at one known common endpoint,
`unreferenced_doublet_iff` shows that all pure-state density outputs
agree exactly when the phases have equal squares. For the equal
superposition of the two polarizations, the off-diagonal density entry
is proportional to $s_w^2$. The two signs of a given square produce
the same output density for every input. In particular, all the
transported membership tests are invisible separately at every
individually prepared site. Preparing and measuring many such rays
without inter-site or path coherence still gives the same densities.

One application of the probe to the coherent state
$(|p\rangle+|q\rangle)/\sqrt2$ gives a return probability of one
if the two membership bits agree and zero if they differ.
Using a known site $q$ outside both disks fixes its bit to false for
every transported probe. This requires a coherent site preparation and
projection onto that superposition, while the disk word is applied
unconditionally. An incoherent mixture of the two sites has identical
input and output densities under the sign probe. [Lean reference theorems](../../TDCSG/Walls/SpinSelectorReference.lean).

## Fivefold and tenfold words

At the fivefold critical chord, the literal itinerary has the signed
clock phase $(-1)^{k-\lfloor x+k\alpha\rfloor}$ in the specified
frames. The tenfold critical chord itinerary has phase $+1$.
An open itinerary phase is relative to its endpoint frames. At the
negative fivefold chord endpoint the exact literal loops have precisely
the two signs, so a single-site doublet loses that distinction. At the
tenfold left center one clockwise letter returns to its seed with
phase $e^{-\pi i/10}$, whose square differs from one. At either
order and radius two, the literal full left turn changes the sign
at the right center on the left rim and acts as the positive sign at
site $4$. [Lean examples](../../TDCSG/Walls/SpinSelectorExamples.lean).

The phase target here is an amplitude of lifted words in given frames.
A corresponding experiment on sheet cycles would require a specified
coherent sheet action, algebraically verified common endpoints and
calibrated comparisons across the sheet seams.

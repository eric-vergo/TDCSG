# Dynamics, spin, entropy and clocks

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

This review covers the work through cycle 22, closed at `84064b4`. The most substantial results are
the simultaneous steering theorem for two prescribed logistic twists, the positive entropy of a single
word whose sharp limit is the identity, and the exact fivefold weak-mixing threshold. The spin and
spectral work is strongest where a concrete observable recovers specific information or provably loses
it. The proposed thermodynamic and zeta interpretations encounter explicit obstructions.

## Opportunities in order

1. **Finite-point control and its limits.** The logistic theorem has a precise comparison with high
   transitivity of diffeomorphism groups and with the pointwise closure of a topological dynamical
   action. The main missing quantity is word length for a given tolerance and a specified register.
   The qualitative topology and the area obstruction are already unusually explicit. [Steering
   theorem](../../TDCSG/Smoothing/SigmoidAccess.lean#L170) · [Independent
   review](../proofs/referee-report-gram-sweep.md)
2. **Singular limits of area-preserving dynamics.** The fixed-word shift factor, near-tangency
   counting and first-escape law give three separately controlled limits. The random first-passage
   analysis opens a connection to infinite-measure dynamics, with the rate crossover and a comparison
   of stopped transition operators still open in this model. [Entropy
   review](../proofs/referee-report-entropy-phase.md) · [Tangency
   review](../proofs/referee-report-tangent-spectrum.md) · [Random passage
   review](../proofs/referee-report-random-extremes.md)
3. **Spin and spectral inverse problems on fixed registers.** Finite group extensions, phase-sensitive
   measurements, window cuts and indistinguishable spectra each give sharp tests of which additional
   measurement could identify the action. At fivefold order the area action itself also gives a clean
   threshold for representation-theoretic weak mixing. [Finite spin
   lifts](../proofs/referee-report-square-lift.md) · [Identical trace
   data](../proofs/referee-report-tetrahedron.md) · [Weak
   mixing](../proofs/referee-report-weak-mixing.md)
4. **Arithmetic clocks as tests of realizability.** Literal return times, engineered signals and
   reciprocal exit laws each support a mathematical result. Identifying an intrinsic time and a trace
   with prime-power support remains the obstruction. The finite tables already show how a preparation
   or a mixture can create zeros outside the critical line. [Roof
   review](../proofs/referee-report-polygons-clocks.md) · [Exit-law
   review](../proofs/referee-report-exit-zero.md)

## Smoothing and simultaneous control

In the normalization with centers $0,1$, a letter at $c$ maps $z$ to $c+e^{2\pi i f_c(|z-c|)}(z-c)$. A
forward word applies the two given letters in a common order to every input. Continuity, injectivity
on positive radii and a strictly nonzero turn of magnitude less than half a revolution suffice for
every single-point forward orbit to be dense. With two squared-radius logistic profiles, independent
signs, orders at least two and independent nonzero widths, Lean goes further. From **every finite
ordered tuple of distinct seeds**, one common forward word approximates any target tuple, including
targets with coincident coordinates. Actual distinct images remain distinct. The proof gets an
irrational turn in finite forward time, then uses simultaneous circle rotations and the analytic
variation of the opposite-radius readings. The arithmetic step is the real irrationality
specialization of the six exponentials theorem, proved here using rational exponential Gram bounds.
This use of an established theorem in a control problem is the mathematical connection. [Density
proof](../proofs/smoothing-density.md) · [Tuple access](../../TDCSG/Smoothing/SigmoidAccess.lean#L104)
· [Six exponentials in Lean](../../TDCSG/Physics/ExponentialGramSix.lean#L59) · [Waldschmidt’s
irrationality
proof](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SixExponentialsIrrationality.pdf)

The whole volume-preserving diffeomorphism group in Michor and Vizman’s theorem can move any finite
distinct tuple to any other exactly. Here the control alphabet has just two fixed letters, and the
conclusion is approximation. Lean proves density in the product topology on all self-maps of the
plane. It also proves area preservation of every measurable radial twist and classifies the common
locally finite invariant measures under the small-turn hypotheses as scalar multiples of area. Every
sequence of words converging to a fixed destination on a set of inputs forces that set to have area
zero. The independent replay goes beyond a constant destination and excludes the injective contraction
$z\mapsto z/2$ from sequential closure. These are area constraints on limits of sequences even though
arbitrary finite target prescriptions are possible. [Pointwise
theorem](../../TDCSG/Smoothing/SigmoidAccess.lean#L150) · [Area
theorem](../../TDCSG/Smoothing/Invariant.lean#L121) · [Contraction
control](../../scripts/reviews/GramSweepReview.lean#L227) · [Michor and
Vizman](https://www.mat.univie.ac.at/~michor/n-trans.pdf)

**Written consequence in topological dynamics.** Adjoin a point at infinity, which each
proper radial twist extends continuously to fix. Under the logistic hypotheses the closure of the
forward words in the product topology consists of **every self-map fixing infinity**. Evaluation
at infinity gives one inclusion. For the converse, a basic neighborhood constrains only finitely
many inputs. For each finite input even a target neighborhood of infinity contains a nonempty
open set of plane points. Choose finite targets in those sets and apply the simultaneous
approximation theorem. The input at infinity is already fixed. This gives a concrete test
case for the large enveloping semigroups studied by Glasner and Megrelishvili. The fixed point at
infinity makes the whole compactified action nonminimal, and closure in the product topology supplies
neither a sequence converging on the whole plane nor an entropy rate for repeatedly applying one word.
[Finite prescriptions and limits of sequences](../../scripts/reviews/GramSweepReview.lean) ·
[Glasner and Megrelishvili on compact semigroup actions](https://arxiv.org/abs/1204.0432)

## Width, time and random passage

The fixed-word result gives an independent source of entropy. Take equal order $n>0$, common sign and
radius one, and logistic width $0<h\le 1/100$ in squared radius. Apply $2n$ turns about zero and then
$2n$ about one. Lean proves that this word has a compact forward-invariant set with a continuous
factor onto the one-sided full shift on four symbols. Its entropy there is at least $\log 4$ per
complete word. The corresponding sharp word is the identity on the entire plane. The smooth word
converges to it pointwise, while its survivor stays within $h\log 7$ of both squared-radius rims and
its displacement still reaches two at width-dependent points on one fixed compact segment. Thus taking
the sharp limit first gives the identity’s zero entropy, while computing entropy first gives a lower
bound bounded away from zero. The one-sided factor gives neither exact entropy nor metric entropy for
area. The invertible linked-twist maps studied by Springham and Wiggins have stronger metric
conclusions for a different annular geometry. Their invariant cone-field method gives a benchmark for
hyperbolicity and periodic lifting in these logistic systems. [Fixed-word
theorem](../../TDCSG/Smoothing/Horseshoe.lean#L142) · [Pointwise limit and
localization](../../TDCSG/Smoothing/HorseshoeLimit.lean#L132) · [Independent
review](../proofs/referee-report-entropy-phase.md) · [Springham and
Wiggins](https://arxiv.org/abs/0812.2552)

A second order-of-limits effect occurs near a finite hard orbit away from noncentral contacts. For a
fixed sufficiently small neighborhood of that orbit, the least forward escape length satisfies
$h\log L_h\to D$, where $D>0$ is the minimum weighted gap in squared radius. The weights are one for logistic
tails and two for cubic logistic tails. The lower bound tracks all sufficiently short words. The upper
bound reaches a minimizing hard site and repeats a whole period of one letter. Taking $h\to0$ at fixed
word length hides escape, while taking long words at fixed positive width allows it. Exact rim
contacts and flat profiles require other arguments. The two-harmonic Fourier modification also leaves
the injective-profile class. Lean realizes finite triangular and square registers with three to six
sites at tuned parameters. The exhaustion of nonsingleton finite sizes for the specified family is a
written result. The Fourier examples delimit the steering hypotheses and provide exact finite spin
experiments. [Escape theorem](../../TDCSG/Smoothing/EscapeProfiles.lean#L166) · [Escape
review](../proofs/referee-report-record-escape.md) · [Fourier
realizations](../../TDCSG/Smoothing/FourierOrbit.lean#L306) · [Classification
guide](../proofs/smoothing-fourier-orbit.md)

With independent random letters of fixed positive probabilities, the logistic maps exhibit recurrent
visits to open sets and no stationary probability on the plane in the reviewed exterior regime.
Distinct decay rates in squared radius allow either pair of signs. Equal rates require matching
exterior signs. From a fixed start the written arguments give exponential high-level hitting times on
the derived clock and a Gumbel law for the maximum. The visited cloud has an almost-sure Hausdorff
approximation at the physical scale $\sqrt{\log n/(2\beta)}$, with $\beta$ the faster rate. After that
rescaling, occupation tends in probability to uniform disk area, while the written almost-sure results
give multiple subsequential limits. Lean proves the capped-word stopped identity and the conditional
Laplace limit. The drift estimates establishing the hypotheses and the infinite-path conclusions are
written proofs. Finite simulations illustrate them and are sensitive to floating-point trigonometry.
Null-recurrent rare-event laws offer an outside comparison, with the planar drift-derived clock and
the equal-rate crossover as the specific mathematical issues here. [Lean cutoff
criterion](../../TDCSG/Smoothing/RandomTwist.lean#L221) · [Stationarity and return
guide](../proofs/smoothing-random-twist.md) · [Stopped
identity](../../TDCSG/Smoothing/RandomExtremes.lean#L120) · [Independent
review](../proofs/referee-report-random-extremes.md) · [Pène, Saussol and
Zweimüller](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/return-and-hittingtime-limits-for-rare-events-of-nullrecurrent-markov-maps/60B6BDCBD23D4B161C6CB88B76CEC032)

## Spin, fermion modes and thresholds

The disk lift acts on a two-dimensional complex fibre over each point. The active phase is a
half-angle. Taking the generator to its order fixes the base and acts by $-I$ over the closed disk,
including the rim. The transport is unitary in the moving affine frames. The fixed-frame matrix
generally fails that test. For the literal golden suspension paths the fivefold sign is $(-1)^{k-m}$,
with $k$ the return count and $m$ the circle-wrap integer, and the tenfold sign is trivial. The cover
preserves the fivefold character, so on a lattice cycle where it is nontrivial the tenfold transport
disagrees. A coherent comparison with matched endpoint and reference phases makes a scalar sign
observable. This is a finite-dimensional holonomy and interference model. Extending the character to a
spin structure across the suspension’s cone points requires a separate construction. Rauch and
collaborators give the physical comparison for coherent detection of a spinor sign. [Full-turn
sign](../../TDCSG/Family/SpinLift.lean#L168) · [Moving
frames](../../TDCSG/Physics/SpinTransport.lean#L83) · [Return
signs](../../TDCSG/Physics/SpinHolonomy.lean#L127) · [Spin guide](../proofs/physics-spin.md) ·
[Neutron interference](https://faculty.cst.temple.edu/~tuf43817/PHYS5701/PhysLettA.54.425.pdf)

The tuned six-site square register gives a sharper finite comparison. The order-three and order-four
Fourier profiles with matching orientations have the same lifted action at each prefix. A return can
fix all six positions and apply $i$ and $-i$ at a chosen ordered pair. The square extension has
$1{,}024$ phase lifts over each of the $120$ permutations and no multiplicative section. Squaring the
phases restores a compatible section in the reduced representation. The proved action on the six sites
and the finite phase computation delimit what the planar positions reveal. This and the
group-extension obstruction are more concrete than interpreting the spin sign as particle exchange.
[Literal action](../../TDCSG/Smoothing/SquareLift.lean#L143) · [Pair
return](../../TDCSG/Smoothing/SquareLiftWords.lean#L184) · [Phase
rows](../../TDCSG/Smoothing/SquareExtensionBasic.lean#L200) ·
[Nonsplitting](../../TDCSG/Smoothing/SquareExtension.lean#L117) · [Lift
review](../proofs/referee-report-square-lift.md) · [Extension
guide](../proofs/smoothing-square-extension.md)

The fermion model enters through a different construction. The permutation-wire tensor gives one bit
of Rényi-2 entropy per directed crossing for disjoint sides. Equality of all cuts on one known window
identifies precisely the undirected off-diagonal edge multiplicities. On the vertical cut of a forward
word ball of length $m$ at order $n$, an infinite orbit gives at least $\lfloor m/(4n)\rfloor$ bits.
If an infinite-orbit radius exists, the existence of a seed with unbounded cut entropy starts exactly
at the attained first radius. The analogous fermion-mode construction is written. It assigns modes
obeying anticommutation relations and places an even two-mode pair state on each directed wire.
Reordering can change signs while leaving the Schmidt coefficients unchanged. A sum of commuting pair
penalties has a unique ground state and unit gap on nonempty finite windows. The windows and pairings
vary, so this establishes an entropy threshold for a specified family of cuts and states. A
thermodynamic phase transition would require a common local model and a controlled infinite-volume
limit. The outside comparisons are modewise fermionic Gaussian entanglement, valence-bond crossing
counts and gapped local area laws with specified lattice locality. [Wire
entropy](../../TDCSG/Physics/Entropy.lean#L231) · [Cut
inverse](../../TDCSG/Physics/EntropyGeometry.lean#L68) · [Orbit
threshold](../../TDCSG/Physics/EntropyOrbit.lean#L61) · [Fermion
construction](../physics.md#62-an-entanglement-transition-without-a-closing-gap) · [Botero and
Reznik](https://arxiv.org/abs/quant-ph/0404176) · [Alet et
al.](https://arxiv.org/abs/cond-mat/0703027) · [Hastings](https://arxiv.org/abs/0705.2024)

There is also a distinct, exact dynamical threshold. At fivefold order normalized area on the closed
disk union is the unique supported common invariant probability exactly from $S=2\sqrt{4-\sqrt5}$
onward. The invariant finite-dimensional subspaces of complex $L^2$ then contain only constants. Lean
proves this characterization for every $r>0$ and gives the analogous statement in $L^p$. The Poincaré
inequality for the two generator differences fails at **every** positive radius, including above $S$,
via explicit almost-invariant Fibonacci modes. This gives weak mixing without a spectral gap for the
planar group action. [Invariant
probability](../../TDCSG/Walls/MeasureTransportProbability.lean#L139) · [Weak-mixing
equivalence](../../TDCSG/Walls/WeakMixing.lean#L189) · [No Poincaré
inequality](../../TDCSG/Walls/GoldenModesGap.lean#L74) · [Independent
review](../proofs/referee-report-weak-mixing.md)

### Why strong mixing fails

**Written consequence of an outside theorem.** Take any common positive finite radius and two
nontrivial disk rotations with distinct centers. Suppose their permutation group is infinite.
With normalized area on the union, the action cannot be totally ergodic, mildly mixing or strongly
mixing. The group is countably infinite, the plane regions are standard Borel spaces, and the action
preserves the probability since each generator rotates its disk and fixes its complement.
[Tucker-Drob, Theorem 1.4](https://arxiv.org/pdf/1208.0655#page=2) says that if every infinite
subgroup acted ergodically, the group fixing a point would be the same finite normal subgroup at
almost every point. Each element would then fix either zero or full area. The left generator fixes
the part of the right disk outside the left, of strictly positive area, and moves nearly every point
in the left disk. This contradicts the dichotomy. The argument allows distinct words or even
distinct permutations to agree almost everywhere. It needs no faithfulness assumption modulo null sets.

There is also a direct check for strong mixing. Let $A$ be the fixed set of the left turn, of
probability $a$ strictly between zero and one. If that turn has finitely many conjugates, its
centralizer is infinite and preserves $A$, contrary to mixing. Otherwise take a sequence of distinct
conjugates. Each fixes a set of probability $a$. Partition the union into finitely many measurable
cells of probability less than $a$, possible because area has no atoms. The probability that a point
and its image occupy the same cell is at least $a$ along the sequence. Mixing would force the limit
to be the sum of the squares of the cell probabilities, strictly less than $a$. Thus at and above
the fivefold threshold the action gives a concrete example of weak mixing without strong mixing.
Decay for a particular random walk or along a specified family of words is a different question.
Neither argument here is a Lean proof of the strong-mixing obstruction.

## Spectra and the choice of clock

The fivefold signed chord return is a gauge transform of an irrational circle rotation multiplied by a
constant phase, resolving its Fourier modes explicitly. The unitary has the full circle as spectrum
with countably many dense eigenvalues. Its bounded self-adjoint part has spectrum $[-1,1]$. The
written comparison with zeta zero counting excludes the tested unwrapping to equally spaced levels of
bounded multiplicity. It grows only linearly with height while the zero count grows as
$T\log T/(2\pi)$. These calculations concern the signed return, a different operator from the full area
action. [Fourier return operator](../../TDCSG/Physics/SpectralSpin.lean#L178) · [Spectral
guide](../proofs/physics-spectral.md) · [Hasanalizade, Shen and
Wong](https://arxiv.org/abs/2107.06506)

Using physical letter time also changes what the golden cover preserves. Fivefold return words have
lengths five or six, and tenfold have lengths four or six. The unit-return torus cover fails to
intertwine the two letter-time flows at equal time. For assigning arithmetic lengths, $\log 2$ and
$\log 3$ cannot both be integer multiples of a fixed tick. Even a finite-memory real roof on the
four-shift imposes a cycle-space bound on the number of distinct prime logs that are integer
submultiples of closed times. A roof with two-symbol windows has bound $16-4+1=13$, allowing common
rescaling and a telescoping endpoint correction. A positive marker roof with unbounded lookahead
realizes $\log n$ for all $n\ge2$ in the selected construction. The written symbolic product already
has primitive cycles at $\log 6$. The freedom to prescribe durations gives no selection of prime
powers by itself. The independently verified signed preparation clock answers a different question.
Its programmed periodic law with $N=2M+1$ and $0<2M|\varepsilon|\le1$ is realized in dimension at most
$d$ exactly when $d^2\ge4M$, even with the specified covariance. [Letter-time
obstruction](../../TDCSG/Suspension/LetterFlowCover.lean#L82) · [Fixed
tick](../../TDCSG/Physics/SpectralClock.lean#L73) · [Finite-memory
bound](../../TDCSG/Physics/SpectralRoofApplications.lean#L33) · [Roof
review](../proofs/referee-report-polygons-clocks.md) · [Signed clock
theorem](../../TDCSG/Physics/SpinClock.lean#L171) · [Signed clock
review](../proofs/referee-report-signed-clock.md)

The most productive spectral experiments ask what the observed data identify. In the tangent logistic
subsystem Lean proves existence of boxed trajectories with given periodic records. The signed and
unsigned moment limits and conjugacy on the selected subsystem are written, and numerical fixed points
are controls. The unsigned limiting operator $Kf(x)=\int_0^{1-x}f(y)\,dy$ and the associated cyclic
polytope volumes connect directly to Elkies’s kernel calculation. In another verified experiment all
traces of words in four projections tie for registers based on $\mathbb Z/4$ and $(\mathbb Z/2)^2$.
One higher contraction distinguishes their joint labelling. Together these give a concrete operator
limit and a counterexample to using word traces alone as complete invariants. [Periodic
boxes](../../TDCSG/Smoothing/TangentRecords.lean) · [Coding guide](../proofs/smoothing-tangent.md) ·
[Tangency review](../proofs/referee-report-tangent-spectrum.md) ·
[Elkies](https://arxiv.org/abs/math/0101168) · [Trace tie and
obstruction](../../TDCSG/Physics/Tetrahedron.lean#L255) · [Independent
review](../proofs/referee-report-tetrahedron.md)

Arithmetic enters exactly when the measurement supplies the right coefficient identities. For a
primitive Dirichlet character the cotangent and exponential readings have Lean proofs of their
ordinary Mellin identities and functional equation in the strip, with a separate comparison to
Mathlib’s continued $L$-function. The prime-period support theorem assumes complete multiplicativity
of the moment signal, prime period, and nonzero coefficients on support excluding $0,1$. By
comparison, the positive reciprocal eight-bin exit mixture has a nonmultiplicative coefficient table.
Its completed Mellin transform has a certified zero with real part near $0.829205$. Lean checks the
finite arithmetic, and the analytic bounds and Rouché argument are written and independently reviewed.
A separate modulus-twelve preparation creates an extra real zero through a finite factor of
$\zeta(s)$. These are controls on what symmetry, positivity and calibration can certify. The
Davenport–Heilbronn literature supplies arithmetic precedents for off-line zeros in reciprocal
Dirichlet combinations. [Ordinary Mellin
equation](../../TDCSG/Continuation/CotangentSpectrumRational.lean#L271) · [Cotangent
guide](../proofs/holonomy-cotangent-spectrum.md) · [Prime-period
support](../../TDCSG/Continuation/MultiplicativeSpectrumPrime.lean#L102) · [Eight-bin certificate
review](../proofs/referee-report-exit-zero.md) · [Compression
review](../proofs/referee-report-spin-compression.md) · [Bombieri and
Ghosh](https://m.mathnet.ru/php/archive.phtml?jrnid=rm&option_lang=eng&paperid=9410&wshow=paper)

**Outside proof status, 15 December 2026.** Alpöge’s November release gave formal proofs of classical
RH and Dirichlet GRH. The Lean FRO and Mathlib Initiative verified the classical statement and proof,
and Andrew Sutherland independently checked the shortened RH and Dirichlet GRH release. OpenAI’s
December release covers the critical strip for Dedekind zeta functions of arbitrary number fields and
supplies RH and primitive Dirichlet GRH theorems. Michael Rubinstein’s independent verification
reports a complete build, successful Comparator runs against the stated targets and acceptance by
multiple proof checkers. Clay’s December 4 statement separately records the formal verification and
the ongoing work toward human understanding. The disk results here concern return operators, signal
generation and obstructions. The current outside proofs leave those dynamical questions intact. [Lean
and Mathlib statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [MIT
verification](https://math.mit.edu/~drew/shortgrh/) · [OpenAI
preprint](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/README.md)
· [Waterloo report](https://math.uwaterloo.ca/~mrubinst/openai_erh/) · [Waterloo
logs](https://mrubinst.github.io/openai-erh-lean-check/) · [Clay
statement](https://www.claymath.org/news/millennium-prize-problems-update/)

## Verification

Fresh scratch files beginning with `import TDCSG` ran `#check` and `#print axioms` on 39
representative declarations. They covered the
spin full turn and golden returns, the wire cut theorem and its orbit threshold, weak mixing and the
Poincaré obstruction, the signed clock and sample spectral statements, area invariance, simultaneous
steering, the fixed-word entropy and limit, deterministic escape and the random stopped-passage
identity. Each declaration depended only on `propext`, `Classical.choice` and `Quot.sound`. These are
downstream checks against the existing build. The written arguments and numerical replays cited above
retain the evidence levels recorded in their proof guides and independent reports.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake env lean scripts/reviews/GramSweepReview.lean
caffeinate -i lake env lean --run scripts/continuation/ExitClockZero.lean --check
caffeinate -i lake env lean --run scripts/smoothing/SquareExtension.lean
~~~

Fresh executable replays reproduced the three exact finite-sum enclosures for the exit zero, and
the enumeration of 122,880 square-register actions with 1,024 lifts per position permutation.
[Exit arithmetic](../../scripts/continuation/ExitClockZero.lean) · [Square action replay](../../scripts/smoothing/SquareExtension.lean)

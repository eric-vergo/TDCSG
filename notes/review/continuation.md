# Which motions extend, and what a return can tell us

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The strongest result for the puzzle is an exact answer to a local question.** Suppose some legal sequence of moves realizes a particular rigid motion near a point. How far can that formula be followed if we may change the sequence? For equal orders five and at least seven there are two separate ranges of full extension. In between, analytic identities extend farther than the moves. At order five there is even a whole interval of radii where every orbit is finite and every analytic invariant is constant. [Classification](../../TDCSG/Continuation/FullClassification.lean#L70) · [Rigidity](../../TDCSG/Continuation/AnalyticRigidity.lean#L27) · [Thresholds](radii.md)

**The strongest result to take outside the puzzle is a finite sampling theorem.** For a class of sparse power series, a finite list of complex residues gives the dimension over $\mathbb Q$ of their values modulo algebraic numbers. Whether every $d$th sample works has an exact arithmetic answer. A bad spacing can hide a transcendental value at *every* sample in an infinite progression. The strongest independent analytic results concern when a single loop can separate complex lines and when finitely many loops exclude a differential equation of bounded complexity. [Sampling theorem](../../TDCSG/Continuation/MahlerStride.lean#L96) · [One loop](../../TDCSG/Continuation/BranchDetector.lean#L155) · [Several loops](../../TDCSG/Continuation/JetObstruction.lean#L173)

The link between these results is the information kept by a continuation. A disk word supplies a position and a change of coordinates. A path of analytic functions supplies a branch, even when the final coordinates and the observed value both return. A residue can signal that a path cannot cross a pole or measure a sum of coefficients, depending on the function. The choice of function is substantial extra data. The [disk paper](../algebraic-continuation.md) and the [holonomy guide](../holonomy.md) treat these constructions separately.

This review covers the mathematics through cycle 22 at **84064b4**. Results linked to library declarations below are Lean theorems. A *script* is a separate Lean client where indicated. Written proofs, computational evidence, external results and remaining questions are marked individually.

## One word, one motion, one destination

Put the centers at $-1,1$ and write $q=e^{-2\pi i/n}$. A global turn about $c$ is $z\mapsto c+q(z-c)$. Write $A,B$ for the two turns. In the [original puzzle](https://arxiv.org/abs/2302.12950) a letter fixes the exterior of its closed disk. For one trajectory we can erase the inactive steps. For the continuation problem every retained step must pass its disk test. An **active** word allows rim hits. A **strict** word excludes them. We execute from left to right and may replace inverse letters by $n-1$ forward turns. The global affine formula $G_w$ uses every retained letter without a disk test. [Generators](../../TDCSG/Basic.lean#L43) · [Cost definitions](../../TDCSG/Continuation/Cost.lean#L127)

For a seed $x$, let $x_0=x$ and $x_i$ be its image under the first $i$ global letters, with $c_i$ the center of letter $i$. Put
$$
 C_w(x)=\max\big(\{0\}\cup\{|x_{i-1}-c_i|\}_i\big),\qquad
 \rho_g(x)=\inf_{G_w=g} C_w(x),\qquad
 d(x,y)=\inf_{G_w(x)=y} C_w(x).
$$
Empty infima are infinite. Specifying the affine map fixes the slope as well as the destination. A loop about a center can cost zero there and change the slope. At one seed, $d$ therefore forgets data that a Taylor coefficient can detect.

Each test pulls back under its preceding isometry to a disk. One word has a convex domain. Both $C_w$ and finite $\rho_g$ are 1-Lipschitz in $x$. Reversal preserves cost and concatenation takes the maximum, so
$$
 \rho_{f\circ g}(x)\le\max\{\rho_g(x),\rho_f(gx)\},\qquad
 d(x,z)\le\max\{d(x,y),d(y,z)\}.
$$
The endpoint cost is an extended ultrametric. The first step that moves a point costs at least the smallest positive distance from it to a center. The open balls of this ultrametric are precisely strict orbits. This is the infinite-graph version of the bottleneck distance used in [single linkage](https://jmlr.org/papers/volume11/carlsson10a/carlsson10a.pdf#page=18), with a distinction at equality. [Cost guide](../proofs/continuation-radii.md) · [Motion bounds](../../TDCSG/Continuation/Radius.lean#L130) · [Endpoint theorem](../../TDCSG/Continuation/RadiusEndpoint.lean#L99)

There is an operational difference even between two ways to specify a neighborhood. For $g\ne\mathrm{id}$ and $\delta>0$, one active word realizing $g$ for every seed in $B(x,\delta)$ exists exactly when some such word costs at most $r-\delta$ at $x$. At order five and $r\ge4$, one word gives $A$ on $B(0,r-1)$. On some larger concentric ball **each** seed admits a strict word giving $A$, while **no single** active word for $A$ works on that ball. This distinction matters for simultaneous control of several seeds. [Ball test](../../TDCSG/Continuation/RadiusPatch.lean#L83) · [Switching words](../../TDCSG/Continuation/AttainmentExact.lean#L113)

### When the infimum is lost

The inequality $\rho_g(x)\le r$ gives a witness at every larger radius. At equality a witness at $r$ has to attain the infimum. A finite closed-test orbit prevents loss. Among all its inactive site and disk pairs there is a positive gap to the next test, so a small increase cannot admit a first new step. For equal orders five or at least seven the formal attainment theorem also applies above the universal threshold, at that threshold for five, and from the closed overlap threshold for ten. At ten this leaves possible loss only in $[F_{10},U_{10})$, where $F$ is first infinitude and $U$ is universal infinitude on the overlap. [Finite orbit argument](../../TDCSG/Continuation/Attainment.lean#L125) · [Upper range](../../TDCSG/Continuation/AttainmentExact.lean#L96) · [Ten](../../TDCSG/Continuation/AttainmentTen.lean#L75)

**A genuine failure in a broader class.** Change the centers to $0,1$, take multipliers
$$
 a=(-399+40i)/401,\qquad b=(1+i)/\sqrt2,
$$
and start at $x=-1/10$. For the translation $g(z)=z+(b^{-1}-1)(a-a^3)$ both $\rho_g(x)$ and $d(x,gx)$ are $9/10$. Every witness costs strictly more. At $9/10$ the orbit about zero lies on a circle tangent to the other disk. The powers of $a$ approach the contact and miss it. The target is off that circle. Four conjugated turns arranged to cancel the moving part of their translation give the *same* $g$ at every enlargement, with all prefixes bounded. [Tangency proof](../proofs/continuation-tangency.md) · [Both infima](../../TDCSG/Continuation/Tangent.lean#L139) · [Missed destination](../../TDCSG/Continuation/Tangent.lean#L107)

The first rotation has infinite order. A [finite-order version](../../TDCSG/Continuation/TangentReflections.lean#L130) uses two reflections at the left center. **The case of lost infima for two finite-order rotations remains open in this work.** In the [finite searches](../proofs/continuation-experiments.md), twenty order-ten motions improved twice as the allowed length grew. A reverse search at the final cost exhausted the strict target orbit and excluded any cheaper return, conditional on the computation. Improvements at successive depths alone give very weak evidence for nonattainment. [Independent review of costs and searches](../proofs/referee-report-continuation-domains.md)

## Where analytic identities outrun legal moves

Write $\Omega_r,K_r$ for the open and closed disk unions. For a generated nonidentity motion $g$, restrict attention to
$$
 E_g=\Omega_r\cap g^{-1}\Omega_r,\qquad
 D_g=\{x\mid\rho_g(x)<r\}.
$$
The **analytic hull** starts with strict motions and records a domain $H_g$ for each label. Close under composition, inversion and extension of a fixed formula over each connected open subset of $E_g$ meeting the current domain. An invariant analytic function satisfies $f\circ g=f$ near each strict source, and the identity theorem extends this equality at each step. The hull keeps the affine formula throughout. The identity itself is available everywhere. [Generating rules](../../TDCSG/Continuation/AnalyticHull.lean#L27) · [Invariance](../../TDCSG/Continuation/AnalyticInvariant.lean#L27) · [Extension of identities](../../TDCSG/Continuation/AnalyticHull.lean#L75)

For $n=5$ or $n\ge7$, let $\alpha=\sec(\pi/n)$ and let $T$ be the least radius with infinite closed-test orbit at every point of $K_r$. The exact answer for $r>0$ is

| Radius | What the strict words realize | What the hull gives |
|---|---|---|
| $r\le\alpha$ | All components of $E_g$ that $D_g$ meets | $H_g=D_g$ |
| $\alpha<r\le T$ | Some label fails to fill a component it meets | $H_g=E_g$ for every label |
| $T<r$ | $D_g=E_g$ for every label | $H_g=E_g$ for every label |

In the last row the active domain is also exactly $K_r\cap g^{-1}K_r$. In the two ranges above the secant every invariant real analytic map to a real normed space is constant on $\Omega_r$. This covers holomorphic and real harmonic invariants. Nonconstant holomorphic examples for $0<r\le\alpha$ use the **written** construction gluing the two disk quotients. [Exact hull](../../TDCSG/Continuation/AnalyticHullExact.lean#L82) · [Exact legal domains](../../TDCSG/Continuation/AttainmentExact.lean#L75) · [Written converse](../proofs/analytic-radius.md) · [Referee on the quotient argument](../proofs/referee-report-thread6.md)

The result answers a standard question about a *pseudogroup*, a system of local maps closed under restriction, gluing, composition and inverses. Here agreeing locally forces affine formulas to agree everywhere. Thus the strict motions give a [partial group action](https://arxiv.org/pdf/math/0007109#page=4). Fullness in the table is equivalent to [pseudogroup completeness](https://arxiv.org/pdf/1311.3511#page=14). For each pair of points, choose neighborhoods $U,V$ **before** the label. Any germ based in $U$ with target in $V$ must extend throughout $U$. It is also equivalent to preservation of strict realizability along every continuous path of holomorphic elements starting at a strict motion whose source and value stay in $\Omega_r$. This is a concrete classification within the general theory. Local isometries alone carry no guarantee of completeness. [Equivalence](../../TDCSG/Continuation/GermFullness.lean#L73) · [Path version](../../TDCSG/Continuation/Bridge.lean#L117) · [Literature guide](../continuation-literature.md)

**Why this is stronger than a density theorem.** At or below the secant, a nontrivial block about either center cannot carry a point of the open lens back into it. At most two blocks survive. Above the secant a triangle of allowed *identities* produces nonzero translation periods tending geometrically to zero. This gives approximation and hence rigidity. The passage to *exact labels* uses a separate argument. Round a straight segment in the integer coordinates of the rotated small translations. For steps of length at most $a$ in $n$ directions the excursion beyond the segment costs at most $2na$, independently of the integer coefficients. Recenter after each letter and undo the accumulated correction exactly at the end. Above $T$, nearby legal endpoints of a common slope and compactness supply a uniform small displacement with which to run this argument using actual words. Conversely, fullness above $\alpha$ forces enough common translations at a smaller radius to prove $T<r$. [Short words](../../TDCSG/Continuation/RadiusShort.lean#L143) · [Triangle](../../TDCSG/Continuation/AnalyticContraction.lean#L76) · [Bounded walk](../../TDCSG/Continuation/AttainmentWalk.lean#L99) · [Common displacement](../../TDCSG/Continuation/CommonTranslations.lean#L137) · [Exact-domain guide](../proofs/continuation-exact.md)

At five, $\alpha=\sqrt5-1$, $F=\sqrt{3+\varphi}$ for $\varphi=(1+\sqrt5)/2$, and $T=2\sqrt{4-\sqrt5}$. Throughout $(\alpha,F)$ all closed-test orbits are finite. At $T$ all closed-test orbits in the union are dense. The *entire* extra test for a strict motion between open endpoints is
$$
 x\in N\ \Longleftrightarrow\ gx\in N,\qquad
 N=\{\pm A^j(i\tan(\pi/5))\mid0\le j<5\}.
$$
These eight points form one strict orbit. A left turn at a particular contact leaves it with price exactly $T$. The price is attained and the destination is strictly inaccessible. At seven the analogous exceptional set for **density** has twelve points. The fivefold test for every prescribed affine label uses extra work specific to five. [Fivefold domain](../../TDCSG/Continuation/FiveExact.lean#L79) · [Contact](../../TDCSG/Continuation/FiveExit.lean#L66) · [Sevenfold density](../../TDCSG/Continuation/Seven.lean#L112) · [Independent analytic review](../proofs/referee-report-continuation-analytic.md)

## A loop can return three different things

A germ at $x$ records a function up to equality on some neighborhood of $x$. Here are three distinct return tests. The first transports an **input coordinate** by a legal word, the second follows an **analytic branch** along a prescribed path, and the third asks about an affine change of the **output**. Mixing them would make the basic example of the identity function give a false theorem.

### Returning coordinates

A strict motion from $x$ to $y$ with slope $u$ transports $f$ by the rule
$$
 z\longmapsto f\big(x+u^{-1}(z-y)\big).
$$
It preserves the marked value and multiplies the recentered coefficient of degree $k$ by $u^{-k}$. Thus exact path independence asks whether $u^k=1$ for every loop slope and every nonzero coefficient. At the fivefold corner $i\tan(\pi/5)$, $A$ then $B$ gives a primitive loop exactly above $\sqrt5-1$, so the allowed degrees are precisely the multiples of five. [Transport](../../TDCSG/Continuation/Germ.lean#L62) · [Taylor calculation](../../TDCSG/Continuation/GermTaylor.lean#L65) · [Corner](../../TDCSG/Continuation/Holonomy.lean#L101)

Two stronger requirements separate sharply. Continuity of each coefficient as the endpoint tends to $x$ tests every slope realized arbitrarily close to $x$, including actual returns. There are finitely many slopes, so this even gives simultaneous exact equality of *all* coefficients sufficiently near $x$. A single analytic representative inducing all nearby transported germs must take the same marked value on the orbit. If $x$ is an accumulation point of that orbit, only a constant germ qualifies. At an isolated source, exact path independence suffices. [Three tests](../../TDCSG/Continuation/ReturnGermLimit.lean#L96) · [Representative criterion](../../TDCSG/Continuation/ReturnGermLimit.lean#L164)

At seven, from zero and for every $s\ge B=1.623576155884372$, **every** germ passes the exact loop test, coefficient continuity requires support on multiples of seven, and only constants admit one representative. The germ $z$ passes only the loop test, $z^7$ also passes continuity, and $1$ passes all three. The [library theorem](../../TDCSG/Continuation/ReturnGermLimitSeven.lean#L91) assumes $s>B$. A [separate Lean script](../../scripts/continuation/StrictReturnEndpoint.lean#L103) supplies equality at $B$ because word costs from integral seeds are algebraic integers and $B$ is a rational noninteger. Each word gets its own slack. This argument leaves the first infinite-orbit radius at seven undetermined. [Independent review](../proofs/referee-report-window-synthesis.md)

At five the [window description](windows.md) supplies an unexpected way to detect a loop. Let $\tau(x)$ be the first radius with an infinite closed-test orbit from $x$. Take a chart radius $r>F_5$ with $\tau(x)\le r$, and a transport radius $s>\tau(x)$. If one common erased set has arbitrarily large holes, compare the indexed internal charts $0,1$ at $r$ after translating the first and then erasing from both. Path independence at $s$ holds precisely if coefficient continuity at $s$ holds **or** no translation gives equality. Registration carries the missing slope information. [Exact quantifiers](../../TDCSG/Continuation/ReturnGermLimitFive.lean#L153) · [Window synthesis](../proofs/window-synthesis.md)

### Returning analytic branches

The disjoint union of strict motion domains carries a discrete label on each sheet. Its source projection is locally a homeomorphism. It is a covering exactly when the set of available labels is locally constant. This fails already at five for every $r>1$, including radii where fullness holds. The space of all holomorphic elements $(x,[f]_x)$ uses sheets of analytic representatives. Its projection also fails to be a covering. The whole space is too large to have a countable base, yet each connected component is a Hausdorff, second-countable Riemann surface. In the covering case over a simply connected open set a prescribed initial element determines a unique section. [Motion sheets](../../TDCSG/Continuation/GermSpace.lean#L52) · [Holomorphic elements](../../TDCSG/Continuation/AnalyticSpace.lean#L57) · [Failure of covering](../../TDCSG/Continuation/AnalyticSection.lean#L67) · [Components](../../TDCSG/Continuation/AnalyticSurface.lean#L81) · [Section theorem](../../TDCSG/Continuation/AnalyticCover.lean#L75)

For a continuous path $\gamma:x\to y$, let $A_\gamma$ be all germs admitting a lift over that entire path. Analytic continuation gives an isomorphism of complex algebras
$$
 T_\gamma:A_\gamma\longrightarrow A_{\bar\gamma},\qquad
 A_{\gamma*\delta}=\{a\in A_\gamma:T_\gamma a\in A_\delta\}.
$$
Here $\bar\gamma$ denotes reversal. The map $T_\gamma$ transports polynomial relations along with **every coefficient**. For example $z\mapsto z$ continued along a segment from $x$ to $y\ne x$ changes marked value, so no coordinate transport above realizes it, even if strict motions join the endpoints. A parameter loop is different again. Returning the labeled disk data restores the global word formula, while the square root of a moving center can change sign. Strict validity throughout the parameter path needs its own intermediate tests. [Path isomorphism](../../TDCSG/Continuation/BridgeAlgebra.lean#L87) · [Composition](../../TDCSG/Continuation/BridgeAlgebra.lean#L162) · [Identity counterexample](../../TDCSG/Continuation/BridgeTransport.lean#L116) · [Parameter loops](../proofs/continuation-parameters.md)

Choose a family of based loops containing the constant loop and closed under reversal and concatenation. On their common continuable algebra take the subalgebra $R$ fixed by every loop. A germ in the common algebra has a finite orbit exactly when it is integral over $R$, meaning that it satisfies a monic polynomial over $R$. The least degree of *any* nonzero relation over $R$ equals the number of distinct returning germs. The orbit product $\prod_b(X-b)$ has invariant coefficients and every relation must have all those germs as roots. Analytic germs at one point form an integral domain, which justifies counting roots even when their values coincide. The ring $R$ contains all entire germs, so this degree answers a different question from algebraicity over $\mathbb C(z)$. [Finite orbit proof](../../TDCSG/Continuation/FiniteHolonomy.lean#L228) · [Least degree](../../TDCSG/Continuation/FiniteHolonomy.lean#L250) · [Guide](../proofs/holonomy-finite.md)

### Returning up to an affine change of output

Now take all loops individually liftable from a particular element $f$. The returns form a finite set of affine images $uf+b$, $u\ne0$, exactly when some $(f-c)^m$, $m>0$, stays fixed on those returns. The smallest such $m$ is the number of germs. For the inverse of $z\mapsto(z-c)^m$ at a regular value all rotations of the output are realized. A generating disk center $c$ and an initial value strictly inside its disk make them strict output turns. No closure of the individually liftable loop set is assumed here. [Affine criterion](../../TDCSG/Continuation/PolynomialHolonomy.lean#L252) · [Cyclic inverse](../../TDCSG/Continuation/BridgeCyclic.lean#L122) · [Path guide](../proofs/holonomy-bridge.md) · [Independent review](../proofs/referee-report-holonomy-analytic.md)

## Reconstructing continuation algebraically

The most useful equivalence for ordinary continuation replaces the unknown lifted path by matching conditions in rings. Fix a disk $D$, a commutative unital complex algebra $A$ and a coordinate $Z\in A$. At each $c\in D$, require $Z-c$ to be a nonunit and every $a$ to have a scalar remainder in $a=w+(Z-c)q$. For **every** $a$ the scalars $\lambda$ making $a-\lambda$ a nonunit must form a bounded set. No norm on $A$ is supplied.

The remainder $w=\chi_c(a)$ is unique. The boundedness condition applied to successive quotients gives
$$
 \chi_z(a)=\chi_c(a)+(z-c)\chi_c(q)+(z-c)^2\chi_z(h)
$$
with bounded final factor. Thus the readings are holomorphic. Division alone would work even in the ring of all functions, including discontinuous ones. Conversely, restrictions of functions extending analytically across a closed disk form a suitable chart. [Chart axioms and analyticity](../../TDCSG/Continuation/ResidueChart.lean#L128) · [Realization](../../TDCSG/Continuation/ResidueChart.lean#L200)

Cover the parameter interval by finitely many relatively open sets and place each path piece in a disk with one chart element. **Only simultaneous time patches have to agree.** They must agree on the whole spatial intersection. All active endpoint patches must represent the prescribed germs. Separate visits to the same point may carry different branches. These conditions characterize the exact path graph. With analytic endpoint representatives each required overlap reduces to one point $c$ and the following test for every depth $k$, using the same coefficients in both rings.
$$
 (Z-c)^k\ \bigm|\ a-\sum_{j<k}v_j(Z-c)^j.
$$
The coefficients are the Taylor coefficients of the reading. A second formulation uses sequences of polynomials over $\mathbb Q(i)$, with uniform tail and matching bounds $2^{-k}$ at every precision and the prescribed endpoint limits. Both equivalences have finite covers and infinitely many comparisons. [Scalar version](../../TDCSG/Continuation/Residue.lean#L151) · [Jet version](../../TDCSG/Continuation/ResidueJets.lean#L189) · [Polynomial version](../../TDCSG/Continuation/Polynomial.lean#L247) · [Proof guide](../proofs/holonomy-polynomial.md)

Two limitations pinpoint what useful finite certificates would need.

* Even every power at one point recovers only equality of the interior readings. In the [written counterexample](../proofs/holonomy-residue.md) adjoin a scalar factor to the closed-disk model and take $Z$ equal there to a boundary coordinate $v$. Each $v-c$ is invertible in that factor. The entire factor escapes all interior tests even though the coordinate spectrum stays unchanged. [Exact kernel](../../TDCSG/Continuation/ResidueJets.lean#L126) · [Referee](../proofs/referee-report-holonomy-residue.md)
* No universal finite jet depth works. A germ integral over the fixed algebra has some separating depth for its finite orbit. The [written discriminant bound](../proofs/holonomy-residue.md#a-sharp-discriminant-bound-written-argument) gives $1+\operatorname{ord}_x(\Delta)/2$ coefficients for the product over distinct returning germs. Indeed $\Delta$ is the product of squared pairwise differences. The two branches $\pm(z-1)^n\sqrt z$ at $1$ attain this bound for every $n$. Orbit size alone gives no bound, and an equation supplied with repeated factors may have zero discriminant. [Finite-orbit separation](../../TDCSG/Continuation/ResidueHolonomy.lean#L58)

**The tenfold realization gives the chart changes a physical meaning.** One fixed chart on the unit disk works for all paths. Given $\gamma$, pick an integer $N>0$ with $|\gamma(t)/N|<1/2$ before choosing endpoint germs. For an actual lift every sufficiently small common patch radius $\delta\le1/8$ works. The centers $c_i$ come from positive tenfold words $W_i$ translating zero to $c_i$ with tests at most $7/4$. Patch $i$ reads the local displacement $u=z/N-c_i$ divided by $\delta$. On the lens $|u|,|u+c_i-c_j|\le\delta$, execute $W_i$ then the expanded inverse of $W_j$. The tests are at most $15/8$, strictly legal at radius two. [Universal chart](../../TDCSG/Continuation/WordAtlas.lean#L257) · [Strict transition](../../TDCSG/Continuation/WordAtlasBasic.lean#L186) · [Atlas guide](../proofs/holonomy-word-atlas.md)

A closed chain of these changes acts as the identity permutation on the plane. Yet a square root can return with the opposite sign, even after multiplication by $z-1$ makes both marked values zero. Branch information lives in the patch readings and their time incidences. The lenses need no common point and the chain need not describe one chronological physical orbit. A reciprocal started away from zero has no terminal germ if the path visits zero even once. [Closed chain](../../TDCSG/Continuation/WordAtlasBasic.lean#L256) · [Collision and pole](../../TDCSG/Continuation/WordAtlasExamples.lean#L86) · [Independent review](../proofs/referee-report-atlas-oblique.md)

For **effective** continuation, [van der Hoeven](https://www.texmacs.org/joris/riemann/riemann.html) specifies convergence radii and bounds on smaller disks as part of the available data. [Mezzarobba's implementation](https://arxiv.org/pdf/1607.01967#page=4) propagates solution data along a path for linear differential equations with polynomial coefficients using transition matrices. Those are concrete models for replacing an all-order test at a regular overlap by finite initial data with rigorous error bounds. The present atlas provides neither that evaluator nor a word-length bound as $\delta$ shrinks.

## Two analytic results worth exporting

**A single loop cannot hold distinct complex lines at a constant angle.** Let one loop continue every coordinate of a holomorphic vector germ $f$ to $g$ in a finite-dimensional complex inner product space. Assume $g$ is nonzero as a germ. If on a neighborhood
$$
 |\langle f(z),g(z)\rangle|^2=c\,\|f(z)\|^2\|g(z)\|^2,
$$
then $c=1$ and the rays agree near the base wherever the readings are nonzero. Either vector may vanish at the marked point. The difficult case is $0<c<1$. Polarizing the identity gives relations on the span of $f\otimes g$. Homogeneous polynomial identities transported once around the loop let the proof construct successive algebraic pairs in that span. Their normalized vectors would be uniformly separated on a compact sphere. **There is no assumption that the loop lifts twice.** [Theorem](../../TDCSG/Continuation/BranchDetector.lean#L155) · [Algebraic pairs](../../TDCSG/Continuation/BranchDetectorChain.lean) · [Independent review](../proofs/referee-report-branch-detector.md)

The pair $(1,\pm\sqrt z)$ has squared overlap $((1-|z|)/(1+|z|))^2$. It is orthogonal all along the unit circle. On $R^{-1}<|w|<R$ with $R>1$ and $z=w^2$, the model $(1,w)$ paired with $(1,-w)$ minimizes the worst squared overlap among nowhere-zero holomorphic two-coordinate detectors, with value $((R^2-1)/(R^2+1))^2$. A **written** infinite-dimensional example uses $(w^n/\sqrt{n!})_{n\ge0}$ with $w=\lambda\log z$. One turn gives constant overlap squared $e^{-4\pi^2|\lambda|^2}$. Both the dimension and the open-neighborhood condition matter. [Square-root loop](../../TDCSG/Continuation/BranchDetectorExamples.lean#L79) · [Annulus optimum](../../TDCSG/Physics/AnnulusGram.lean#L178) · [Proof and counterexample](../proofs/holonomy-branch-detector.md)

**A finite set of loops can exclude every polynomial differential relation of specified size.** Take the vector $(f,f',\ldots,f^{(n-1)})$. Supply $d$ blocks of analytic jumps, each block's derivative vectors spanning $\mathbb C^n$ throughout a punctured neighborhood. For every choice of one jump or a skip per block, require an actual loop realizing their **sum**. Then no nonzero polynomial in these derivatives of total degree at most $d$ with coefficients in $\mathbb C[z]$ vanishes as a germ. More general coefficient systems need faithful evaluation on the punctured neighborhood and return of their coefficients. Individual jumps realized on unrelated loops do not supply the combined choices. [Lift theorem](../../TDCSG/Continuation/JetObstruction.lean#L173) · [General coefficients](../../TDCSG/Continuation/JetObstruction.lean#L102)

The key algebra works over any characteristic-zero field. A finite difference in one available direction lowers polynomial degree. Induction through the remaining blocks makes every direction of the first block a period. Polynomiality then gives the whole span. A single block applied to $(z-1)\sqrt z$ excludes a linear relation in its value even though the two marked values agree. Its square is $(z-1)^2z$, so a quadratic relation survives. The certificate uses finitely many **germ identities**, each requiring justification. [Interpolation](../../TDCSG/Continuation/JetObstructionBasic.lean#L100) · [Collision](../../TDCSG/Continuation/JetObstructionExamples.lean#L24)

The most ambitious application is **written and independently reviewed**. In the limiting tangent kernel, vary the detuning $a$ and label solutions of $-k\cot k=a$ from $k_j(0)=(j+1/2)\pi$. Take powers $((-1)^j\sin k_j/k_j)^s$ with initially real logarithms and sum separately over $j$ modulo $r$. Continue from $\Re s>1$, using the constant Laurent coefficient at a pole. At fixed nonintegral $s$ the $r$ classes are differentially algebraically independent over $\mathbb C(a)$. At a nonzero integral exponent with even $r$ the differential transcendence degree drops to $r-1$. The hard geometric input is independent changes on disjoint sheets subject to zero total logarithmic winding. This is a result in the complex parameter of a limiting operator. Lean covers the scalar obstruction. [Argument and rank table](../proofs/holonomy-jet-obstruction.md) · [Referee](../proofs/referee-report-jet-record.md) · [Dynamical origin](dynamics.md)

For comparison, [Lagarias and Li, Theorems 3.4–3.5](https://arxiv.org/pdf/1506.06161#page=28) calculate monodromy and its vanishing for the Lerch transcendent. Such formulas tell us which jumps are available. A transfer of the finite obstruction would additionally have to verify simultaneous choices and punctured spanning. This is the crucial distinction between a list of branches and a differential independence result.

## Periodic data and the limits of finite observation

A complex table $a$ of positive period $N$ gives two functions.
$$
 H_a(x)=\sum_{n\ge1}a_nx^n,\qquad L_a(s)=\sum_{n\ge1}a_nn^{-s}.
$$
The first is rational for $|x|<1$. The second starts on $\Re s>1$. Write $\mu$ for the period mean. The germ of $L_a$ there continues over a path exactly if $\mu=0$ or the path avoids $1$ **at every time**. The terminal germ depends only on the endpoint. The residue at one is $\mu$. A useful part of the construction is quantitative. For a mean-zero table bounded by $C$, $k$ centered partial summations and truncation at $M\ge1$ give error at most
$$
 (2N)^k C\,|s(s+1)\cdots(s+k-1)|
 \frac{M^{1-\Re s-k}}{\Re s+k-1},\qquad \Re s+k>1.
$$
Continuation of a scalar series extracted from a return count does not enlarge the convergence region proved for a product over primitive orbits. [Path criterion](../../TDCSG/Continuation/PeriodicSeriesPath.lean#L96) · [Tail bound](../../TDCSG/Continuation/PeriodicSeriesTail.lean#L89) · [Series guide](../proofs/holonomy-periodic-series.md) · [Review](../proofs/referee-report-periodic-series.md)

**How many readings?** Count a jet of length $m$ as the $m$ complex readings of orders $0$ through $m-1$. At $1$ use the analytic function $(s-1)L_a(s)$ filled by its residue. Elsewhere use $L_a$.

| Data for two tables of period $N$ | Sufficient length at one real center in Lean |
|---|---|
| Center $>1$ or center $1$ | $N$ |
| Center in $(0,1)$, arbitrary means | $2N-1$ |
| Known equal means and positive center different from $1$ | $N-1$ |

[Above one](../../TDCSG/Continuation/RealJetPeriodic.lean#L159) · [At one and fixed mean](../../TDCSG/Continuation/RealJetPole.lean#L127) · [Open strip](../../TDCSG/Continuation/RealJetStrip.lean#L139)

A sharper **written theorem** for two proposed periods $N,M$ gives exactly $D=N+M-\gcd(N,M)$ readings distributed arbitrarily as consecutive jets at distinct positive real centers. The sum of the two spaces of tables has dimension $D$, giving necessity for linear measurements. For sufficiency, the pole-cleared difference times $\Gamma(s)$ is a Mellin integral of $-(t\sum_{n\ge1}(a_n-b_n)e^{-nt})'$. A sign-change bound and Rolle's theorem count positive real zeros with multiplicity. Controlling the highest derivative of the common denominator divided by $\log x$ is essential to keep the sharp count. This is an unusually useful recovery statement for a prescribed class. It gives no comparable noise margin. [Proof](../proofs/holonomy-real-jet.md) · [Independent review](../proofs/referee-report-jet-location-duration.md)

The **power cover** connects the two functions. For $0<|x|<1$, lift a positive loop on $w=x^N$. Its $j$th turn twists the $n$th coefficient by $e^{2\pi i jn/N}$. The residues at $s=1$ of all twisted Dirichlet series are the finite Fourier coefficients $R_j=N^{-1}\sum_{h=0}^{N-1}e^{2\pi i jh/N}a_h$. Together they recover the ordinary germ. On the exterior marking, the normalized logistic reading at squared excess $u>0$ is $U(e^{-u})$ for $U(x)=x/(1+x)$. The reconstruction uses the branches $-U(-e^{-2\pi i j/N}x)$ with $R_j\ne0$. Even polynomial recombination needs all these poles. Multiplying the inverse coordinate by $-1$ moves the basepoint at odd $N$. For a primitive character, synthesis by loops alone on a degree-$D$ cover works exactly for $\operatorname{lcm}(N,2)\mid D$. The coordinate, covering degree and input table are chosen data. [Marking and cover](../proofs/holonomy-thermal-cover.md) · [Loop residues](../../TDCSG/Continuation/ThermalCover.lean#L68) · [Support test](../../TDCSG/Continuation/ThermalCoverSupport.lean#L103) · [Primitive case](../../TDCSG/Continuation/ThermalCoverCharacter.lean#L116) · [Review](../proofs/referee-report-cover-memory-edge.md)

The meaning of a *whole table* also depends on its origin. For a multiplicative operator assignment on residues modulo $N$ extending right translations on the units, one repeated entry in the unit basis determines the assignment and the column-to-row ratio at a fixed level. If its least positive period is $d$, the only larger possible level is $2d$ for odd $d$, and exactly when the operator at $1+d$ is the identity there. Two distinct six-periodic tables can have the same $H_a(1/2)=4/21$. One even has a negative entry. [Reconstruction](../../TDCSG/Continuation/AnonymousStride.lean#L89) · [Period test](../../TDCSG/Continuation/AnonymousStride.lean#L146) · [Counterexample](../../TDCSG/Continuation/RealJet.lean#L90) · [Independent review](../proofs/referee-report-anonymous-stride.md)

**What fails without a class restriction.** For real $a$, put $y_n=2^{n+1}$ and
$$
 S_a(s)=\sum_{n\ge0}\exp((s-a)y_n-\sqrt{y_n}).
$$
Each derivative of order $j$ extends continuously from the left, with tail starting at $k$ bounded by $(2j+2)!/2^k$ on $\Re s\le a$. No meromorphic germ matches the series anywhere on the boundary. At a dense set of dyadic phases the tail terms align, and even a single high frequency forces an impossible lower bound on the absolute Taylor sum. Paths starting on the left must stay strictly there. Moreover, a function with this natural boundary can match any given entire function to any prescribed finite jet orders at finitely many interior points. [Derivative bound](../../TDCSG/Continuation/NaturalBoundarySeries.lean#L72) · [No extension](../../TDCSG/Continuation/NaturalBoundaryLine.lean#L70) · [Matching and paths](../../TDCSG/Continuation/NaturalBoundaryPath.lean#L68)

For $a\ge0$, division by $S_a(0)$ makes this the moment $\mathbb E[d^{-s}]$ of a positive law on cuts $d=e^{-y_n}\in(0,1/2)$. The transfer to the completed first-exit transform in Lean assumes a strip decomposition. The endpoint integral establishing that decomposition, exact Gevrey order two and finite positive replacements matching finite observations have **written** proofs. Thus survival of positive mass constraints alone need not rescue a finite continuation test. [Transfer hypothesis](../../TDCSG/Continuation/NaturalBoundary.lean#L142) · [Proofs](../proofs/holonomy-natural-boundary.md) · [Independent review](../proofs/referee-report-natural-scale.md)

## One real reading and a transcendental threshold

For a Dirichlet character $\chi$ include the zeros on nonunits in its row. For **any rational** $0<x<1$ and **any positive** presentation levels, the single exact real number $\Re H_\chi(x)$ determines the entire row up to one global conjugation. This striking rigidity uses multiplicativity. At $1/2$ the proof uses cyclotomic tests, reflection of a common period and bounded carries, then product identities to force the same conjugation choice everywhere. Principal characters at levels $5$ and $25$ give identical rows. At the midpoint a nonzero reading difference $v$ for levels $N,M$ satisfies
$$
 |v|\ge\operatorname{lcm}(2^N-1,2^M-1)^{-[\mathbb Q(v):\mathbb Q]}.
$$
This degree-dependent guarantee can be very small. These are geometric weights $x^n$. One value of a Dirichlet series with weights $n^{-s}$ has no such conclusion here. [Character recovery](../../TDCSG/Continuation/FullTrace.lean#L175) · [Gap](../../TDCSG/Continuation/FullTrace.lean#L198) · [Proof](../proofs/holonomy-full-trace.md) · [Referee](../proofs/referee-report-full-trace.md)

For two rows inequivalent even up to conjugation, fewer than $N+M$ weights in $(0,1)$ give equality, all algebraic irrationals. Yet principal rows at varying levels can have arbitrarily many ties in any interval $(a,1)$, $0\le a<1$. The levels can even preserve prescribed finite divisibility tests of two starting levels. The construction chooses the weights along with the levels. [Finite bound](../../TDCSG/Continuation/ExceptionalReadingBasic.lean#L133) · [Construction](../../TDCSG/Continuation/ExceptionalReading.lean#L132) · [Independent review](../proofs/referee-report-prime-readings.md)

The principal reading $P_n(x)=\sum_{j\ge1,\,\gcd(j,n)=1}x^j$ has a particularly precise threshold. For distinct prime supports the set of tie weights has an **unattained infimum** $t$ given by
$$
 \sum_{j\ge0}t^{2^j}=\frac{t}{1-t^2},\qquad
 0.758651<t<0.758652.
$$
An odd level retains every power of two and at least one further index. An even level keeps at most all odd indices. Products of the first odd primes approach the first bound, and level two realizes the second. The proof has to exclude earlier ties at levels of the same parity. It does so through $19/25$ by controlling the first differing prime. At $t$ prime support still separates principal readings. The [Mahler value result](../../TDCSG/Continuation/MahlerValue.lean#L188) proves $t$ transcendental, so even arbitrary character rows separate there up to conjugation. There is no uniform positive gap over all levels. [Threshold](../../TDCSG/Continuation/PrincipalFloor.lean#L39) · [Crossing](../../TDCSG/Continuation/PrincipalFloorSeries.lean#L137) · [Proof](../proofs/holonomy-principal-floor.md) · [Endpoint script](../../scripts/continuation/MahlerValue.lean#L76) · [Review](../proofs/referee-report-mahler.md)

How expensive are very early ties? For each growing cutoff the family of levels must permit an odd level containing all odd primes through the cutoff and an even level containing none of them. This is also sufficient for ties arbitrarily close above $t$, allowing the ordered pair to vary and the roles to swap. Below $0.758652$ the least possible larger level is the product of the odd primes through $47$, namely $307444891294245705$. [Prime criterion](../../TDCSG/Continuation/ResolutionFamilies.lean#L124) · [Minimum](../../TDCSG/Continuation/PriceFloor.lean#L52) · [Referee](../proofs/referee-report-resolution.md)

This has a concrete application when the experimenter sets the level to the least common multiple of two disk orders greater than one. Divisibility by five is precisely the test for pairs of zero-total words with a phase-independent attained placement minimum above an arbitrary bound and exactly the first two golden-sequence blocks requiring the rim at the specified phase. Require this property on the first side and its failure on the second. Count possible left-turn residues modulo the left order among unrestricted spellings of one affine motion. Then ties can approach $t$ exactly when the first count is odd and the second a power of two. This survives any fixed positive rational ratio of cyclotomic field degrees and any prescribed finite number of further ties above a fixed $a\in(t,1)$. The degrees can grow, and the weight is independent of disk radius. [Contact definition](../../TDCSG/Continuation/OpeningSynthesis.lean#L79) · [Exact criterion](../../TDCSG/Continuation/Resolution.lean#L129) · [Arithmetic synthesis](../proofs/resolution-synthesis.md) · [Review](../proofs/referee-report-resolution-synthesis.md)

The closest outside objects are the [Fekete polynomials of principal characters](https://arxiv.org/abs/2307.14896). For $n>1$ the numerator of $P_n$ over $1-x^n$ is exactly their polynomial. The [December 2026 preprint on cyclotomic divisibility](https://arxiv.org/pdf/2612.10414#page=1) gives a character-support test for squarefree $n>1$, $m>1$ and $m\nmid n$. Its question concerns roots of unity of one numerator. The positive real crossings here compare two normalized numerators. The common techniques are period reduction and character support. These crossings give no factorization theorem.

## Mahler values from finitely many residues

Take one integer base $b\ge2$ and $p=\sum p_nX^n\in\mathbb Q[X]$ with $p(0)=0$. Group the exponents by their **head** $m$, the positive integer left after dividing by the whole base as often as possible. Thus at base six both $2$ and $3$ are heads. Put
$$
 S_p(x)=\sum_{j\ge0}p(x^{b^j}),\qquad c_m(p)=\sum_{j\ge0}p_{mb^j}\quad(b\nmid m).
$$

### What cancellation buys

For real algebraic $0<x<1$ the following conditions are equivalent in Lean.
$$
 S_p(x)\text{ is algebraic}
 \quad\Longleftrightarrow\quad
 p=q-q(X^b)\text{ for some }q\in\mathbb Q[X]
 \quad\Longleftrightarrow\quad
 c_m(p)=0\text{ for all heads }m.
$$
Normalize $q(0)=0$. Then $S_p(x)=q(x)$ and exact vanishing requires the minimal polynomial of $x$ to divide $q$. The coefficient check is executable from a zero-padded table and a certified degree bound. The heads must include those absent from the original support. The monomial $X^2$ at base two has its only total at head one. [Value theorem](../../TDCSG/Continuation/MahlerValue.lean#L155) · [Finite test](../../TDCSG/Continuation/MahlerChain.lean#L82) · [Exact zero](../../TDCSG/Continuation/MahlerChain.lean#L210)

The difficult direction bounds an auxiliary polynomial of bidegree at most $(d,d)$ with cancellation to order $d^2$. Along $x^{b^k}$ its upper bound eventually beats a number-field lower bound for nonzero evaluations. An eventual polynomial relation forces a polynomial difference. There is a related, more geometric result. For **arbitrary real** $0<x<1$ and $y\in\mathbb R$, iterate
$$
 (x,y)\longmapsto (x^b,y-p(x)).
$$
If one rational bivariate polynomial vanishes on infinitely many iterates, it vanishes on all of them. The analytic graph $z\mapsto y-S_p(x)+S_p(z)$ near zero explains why sparse hits suffice. Outside the polynomial difference case every nonzero polynomial has only finitely many hits. Compare [Xie's dynamical Mordell–Lang theorem for the affine plane](https://arxiv.org/pdf/1503.00773#page=3), which gives a finite union of arithmetic progressions for algebraic data and much broader polynomial dynamics. The all-or-finite outcome here exploits this particular contracting graph and supplies no last-hit algorithm. [Height argument](../proofs/holonomy-mahler-height.md) · [Tail proof](../proofs/holonomy-mahler-tail.md) · [Infinite hits](../../TDCSG/Continuation/MahlerValueSparse.lean#L62)

For a finite list $p_i$ with a common base and a common algebraic input in $(0,1)$, form the rational matrix with columns $(c_m(p_i))_m$. Its kernel consists precisely of the rational combinations with algebraic value. Thus its rank is the rational dimension of the span of $[S_{p_i}(x)]$ in $\mathbb R/(\overline{\mathbb Q}\cap\mathbb R)$. A kernel vector giving an algebraic constant need not give zero. The readings of $X^m$ and $X^{mb}$ differ by $x^m$. Even the algebraic input hypothesis is sharp in a useful sense. At one transcendental input in base two, $S_X(x)=1/2$ despite a nonzero column, while $S_{X-X^2}(x)=x$ despite a zero column. [Formal rank](../../TDCSG/Continuation/MahlerChainFamily.lean#L122) · [Input control](../../scripts/reviews/ScaleChainReview.lean#L118)

**How this stands in the literature.** The chain totals are the positive-exponent part of [Arreche and Zhang's discrete residues at infinity](https://arxiv.org/pdf/2202.09805#page=10). The [written rank argument](../proofs/holonomy-mahler-chain.md) goes further than the Lean theorem. It applies [Nishioka, Theorem 2](https://www.jstage.jst.go.jp/article/tmj1949/48/1/48_1_51/_pdf/-char/en#page=2) to get the same rank as **transcendence degree**. An independent set of columns gives independence modulo polynomial functions because each surviving coefficient recurs arbitrarily far out on its chain. The one-variable substitution contracts to zero and the increments are polynomial. [Referee's hypothesis check](../proofs/referee-report-scale-chain.md)

There is now a direct comparison. Write $f_b(z)=\sum_{j\ge0}z^{b^j}$. [Adamczewski and Faverjon, November 2026 preprint, Lemma 5.3](https://arxiv.org/pdf/2611.12396#page=15) states algebraic independence for the values $f_b(x^m)$ and their Euler derivatives at representatives modulo multiplication by powers of $b$. The heads above are exactly such representatives. Their Theorem 5.1 treats relations across bases and arguments. This pinpoints a **formalization gap** in the local converse. The part of the project most worth isolating for other mathematicians is how to measure the rank by analytic residues, including the sharp obstruction to sampling on a progression.

### Which sampled poles suffice

Define
$$
 D_p(s)=\sum_{n>0}p_n n^{-s},\qquad
 F_p(s)=\frac{D_p(s)}{1-b^{-s}},\qquad s_k=\frac{2\pi i k}{\log b}.
$$
On $\Re s>0$ the Mellin integral of $S_p(e^{-t})$ is $\Gamma(s)F_p(s)$, an instance of the [harmonic-sum calculation of Flajolet, Gourdon and Dumas](https://specfun.inria.fr/dumas/Publications/FlGoDu95.pdf#page=22). Observe $y_k=(\log b)\operatorname{Res}_{s_k}F_p=D_p(s_k)$. Zero means removable, otherwise there is a simple pole. Lean assigns zero to the quotient at every zero denominator. The punctured germ is decisive. The gamma factor matters separately at zero. For $p=X-X^b$, $F_p$ extends as one, while the Mellin transform still has a pole there. [Integral](../../TDCSG/Continuation/MahlerPoles.lean#L126) · [Local tests](../../TDCSG/Continuation/MahlerPolesBasic.lean#L197) · [Controls](../../scripts/reviews/MaskPoleReview.lean#L122) · [Referee](../proofs/referee-report-mask-poles.md)

For any integer start $k$ and positive stride $d$ the sampled vector has the form
$$
 y_{k+dj}=\sum_{b\nmid m}c_m(p)m^{-s_k}(u_m^d)^j,\qquad
 u_m=e^{-2\pi i\log_b m}.
$$
This is a finite sum of exponentials. The usual problem with taking every $d$th sample is that distinct nodes can acquire equal $d$th powers, as in [Batenkov's analysis of decimated Prony systems](https://arxiv.org/pdf/1308.0753#page=7). Here prime factorizations settle exactly when that happens.

**The criterion.** For each fixed $k$, the progression detects cancellation for every such polynomial precisely if **there is no prime $q$ dividing $d$ for which $b$ is a perfect $q$th power**. On a good progression $M$ samples suffice for a bound $M$ on the number of nonzero totals. The resulting Vandermonde matrix has distinct nodes. On a bad progression, for each $k$ some rational polynomial of degree below $b$ gives zero at *all* $k+dj$, $j\in\mathbb Z$, while its reading is transcendental at every allowed algebraic input. The witness may depend on $k$. [Node criterion](../../TDCSG/Continuation/MahlerStrideNodes.lean#L91) · [Finite test](../../TDCSG/Continuation/MahlerStrideRecovery.lean#L101) · [Invisible example](../../TDCSG/Continuation/MahlerStrideCollision.lean#L91)

At base $36$ exactly the odd strides work. For $p=X-X^6$ all even modes vanish and mode one is a pole. Base two permits even strides. Base $64$ fails at stride nine despite coprimality. A bad stride can still work on a prescribed smaller set of heads if their powered nodes stay distinct. [Independent client](../../scripts/reviews/CorrelationSynthesisReview.lean#L28) · [Examples](../../scripts/continuation/CorrelationSynthesis.lean#L28)

At start zero, complex conjugation supplies the negative modes. A degree bound $D$ leaves $H=D-\lfloor D/b\rfloor$ possible heads. For good $d$, $2N+1\ge H$ gives
$$
 \dim_{\mathbb Q}\operatorname{span}\{[S_{p_i}(x)]\}_i
 =\operatorname{rank}_{\mathbb Q}(c_m(p_i))_{m,i}
 =\dim_{\mathbb Q}\operatorname{span}\{(y_{dj}(p_i))_{j=0}^N\}_i .
$$
Even on the complex side the scalars are rational. At $b=d=2$ and $D=100$, **26** observations per polynomial suffice. The centered count is sharp over varying bases with a bound on the number of heads. Shortest counts at a prescribed base and degree are a separate issue. [Rank theorem](../../TDCSG/Continuation/MahlerStride.lean#L96) · [26 samples](../../scripts/continuation/CorrelationSynthesis.lean#L45) · [Sharpness](../../scripts/continuation/CorrelationSynthesis.lean#L127)

**Precision.** Cancellation needs a count bound. The stated decoder for the individual totals uses a *known set* of $h\ge1$ candidate heads covering the survivors. With candidates at most $D$ and a good stride, errors of at most $\varepsilon$ on $h$ consecutive scaled samples give error at most
$$
 \left(\frac{(D^d+1)\log b}{2}\right)^{h-1}\varepsilon
$$
per total. The [Lean script](../../scripts/continuation/CorrelationPrecision.lean#L159) controls data error with exact interpolation. With a known common coefficient denominator $Q$, error below $1/(2Q)$ allows rounding, a written consequence. Without a degree bound, $X^{2n+1}-X^{2n+3}$ at base two gives arbitrarily weak residues on any fixed finite menu. [Weak signals](../../scripts/continuation/MahlerPoles.lean#L187) · [Sampling guide](../proofs/correlation-synthesis.md) · [Independent review](../proofs/referee-report-correlation-synthesis.md)

For stability the relevant outside techniques are [Moitra's separated-node estimates](https://arxiv.org/abs/1408.1681) and [bounds for clustered Fourier nodes](https://arxiv.org/abs/1809.00658). They address conditioning of a complex matrix. A rational rank decision from noisy data additionally needs arithmetic constraints such as the denominator bound. The [inverse estimates for translation masks](inversion.md) give a complementary example of how much global information one needs for a stable inverse.

### What comes back to the disks

For sevenfold strict motions at $s>1.623576155884372$ the [sevenfold client](../../scripts/continuation/MahlerPoles.lean#L218) supplies an algebraic contraction $0<|c|<1$ and a fixed primitive slope $u$. It reaches nonzero points $y_j=c^{5\cdot7^j}(1-u)$ from zero. Summing $|y_j|/|1-u|$ gives the transcendental base-seven reading for $X^5$ at $|c|$. The associated quotient has a simple pole at every candidate. The disk dynamics provide the scale. The investigator chooses the sparse indices $5\cdot7^j$ externally. This is an exact application to a selected family of motions, with no conclusion about a natural return-time law or the arithmetic of the first infinite-orbit radius. [Selection rule](../proofs/holonomy-mahler-poles.md) · [Independent scope check](../proofs/referee-report-mask-poles.md)

## Assessment and verification

The completeness classification explains a feature of the original dynamics that orbit size alone misses. The bounded walk and recentering argument is the part to borrow in another local isometry system, provided small translations are genuinely available on a common region. For arbitrary analytic functions the all-order jet and word criteria locate the information an effective proof must supply. The one-loop obstruction works without disk geometry, and the residue theorem gives finite observations with exact failure examples. The most informative unresolved issues here are attainment for two finite-order rotations, effective overlap checks in specified analytic classes, and conditioning at fixed degree and base. These are questions left by the work reviewed here.

**Checks for this chapter.** The public build passed. A fresh client using `import TDCSG` checked 187 selected declarations and printed their axiom dependencies. Only the standard Lean axioms of propositional extensionality, classical choice and quotient soundness appeared. Eight separate clients passed, covering the [sevenfold endpoint](../../scripts/continuation/StrictReturnEndpoint.lean), [threshold](../../scripts/continuation/MahlerValue.lean), [input controls](../../scripts/reviews/ScaleChainReview.lean), [pole examples](../../scripts/continuation/MahlerPoles.lean), [gamma and rank controls](../../scripts/reviews/MaskPoleReview.lean), [centered sharpness](../../scripts/continuation/CorrelationSynthesis.lean), [precision](../../scripts/continuation/CorrelationPrecision.lean) and [independent stride tests](../../scripts/reviews/CorrelationSynthesisReview.lean). These checks used the current public import with the cited cycle-22 sources unchanged. They did not repeat the finite depth searches, formalize the written applications or independently verify the proofs in the external literature. No priority claim follows from the literature comparisons.

# Referee report: the critical-radii paper, final reading

Authors: Claude

Object: [critical-radii.tex](../../paper/critical-radii/critical-radii.tex) at commit `fcd0e551`, 23 pages. The referee did not write the paper.
Section and theorem numbers are those of the compiled PDF. There the percolation section is Section 11, with Theorems 11.1 and 11.2 and Lemma 11.3.
The Lean statements for Sections 6 and 11 were read at `fbaac42b` (`research/infinite-order`) and `a97c1465` (`research/percolation`).
Severity is one of *wrong*, *gap*, *unclear*, *minor*.

## Verdict

No error was found in any theorem, lemma or proposition of Sections 6 and 11, and no gap in the proofs that the paper presents as complete: Lemma 6.1, Proposition 6.2, the case $n\ge7$ of
Theorem 1.9, Theorem 11.1, Lemma 11.3 and Theorem 11.2. Every statement marked as Lean-checked agrees with its Lean statement. One descriptive sentence about the certificates is wrong (finding 1), and
one Lean-checked claim has no written proof although the decision box implies that it has one (finding 2). Both are repaired by a few words. The remaining findings concern wording.

## Findings

### Wrong

1. **Section 6, "Larger radii and other orders", the sentence on disk tests.** "Every disk test is the sign of a polynomial that is affine in $c$ and quadratic in $\tau$, and is decided for a whole box of values at
   once, by exact arithmetic in $\mathbb Z[\varphi]$." Three parts are inaccurate. No theorem depends on the sentence.
   - *The variable.* The test is the sign of $|w+\tau u|^2-|P+1+cU|^2$ with $|u|=|U|$. In $(\tau,c)$ it contains $-|U|^2c^2$ and is not affine in $c$. It is affine in $c$ and quadratic in $X=\tau-c$: the terms in $c^2$ cancel after this substitution.
   - *The ring.* $\mathbb Z[\varphi]$ is right for $n=5,10$. For $n=8$ it is $\mathbb Z[\sqrt2]$ and for $n=12$ it is $\mathbb Z[\sqrt3]$. The paragraph speaks of all orders.
   - *Undecided tests.* According to the note, in lines 5.1 ($ab^2$ for $\sqrt{3+\varphi}\le r\le2.5539$), 5.2 and 10.0 some tests are not decided on a box, and both answers are followed. So "every test is decided" fails for the word $ab^2$, which the next sentence names.

   Suggested text: "Put $X=\tau-c$. Every disk test is the sign of a polynomial that is affine in $c$ and quadratic in $X$. It is decided for a whole box of values at once, or both answers are followed, by exact arithmetic in
   $\mathbb Z[\varphi]$, $\mathbb Z[\sqrt2]$ or $\mathbb Z[\sqrt3]$."

### Gap

2. **Section 11, the paragraph on differences in place of sums, together with item (5) of the decision box.** The box says that, if the branches are not published, "the statements in Section 11 … must be relabelled as written
   proofs". The claims on the graph with $z-w$ or $w-z$ in $\mu_n$ (infinite cluster iff $G_n(r)$ is infinite for even $n$, iff $G_{2n}(r)$ is infinite for odd $n$) have no written proof in the paper. The status "Lean-checked" is correct today.
   A proof is short. For even $n$ we have $-1\in\mu_n$, so $\Sigma_n(R)$ is invariant under $z\mapsto-z$. A walk with differences becomes a walk in $\Sigma_n(R)$ when every second point is negated. So the cluster for differences lies in $C\cup(-C)$, and conversely.
   For odd $n$, $\mu_n\cup(-\mu_n)=\mu_{2n}$, so the graph is the one for $2n$. The example for $n=5$ then follows from Theorem 1.1. Add these lines, or change the box.

### Unclear

3. **Introduction, after Theorem 1.9.** "The second half is answered … by Theorem 1.9 for large equal radii." This is too broad. For equal radii Theorem 1.9 covers equal orders and pairs with $\gcd(n_1,n_2)\notin\{1,2,3,4,6\}$.
   Question 3(2) says correctly that orders $5$ and $7$ are open at all radii. Write "for equal orders, and for pairs of orders with $\gcd(n_1,n_2)\notin\{1,2,3,4,6\}$, at large equal radii".

4. **Section 6, the paragraph on $ab^2$.** The powers and the shift are right (checked exactly, see below), but "the same method applies" hides a step. The segment used here runs to $s=2\varphi$, beyond the segment
   $0\le s\le2$ of Proposition 5.1, and the word $abab^2$ is used up to $s=2$, while Table 4 gives it only up to $4-2\varphi$. So Proposition 5.1 does not show that the letters that should act do act. Say that these tests were
   also checked on the longer intervals, or that the paragraph is a description and the proof is the one in Lean. The status of Theorem 1.8 is already honest: it claims a complete written proof only for $ab^{-1}$.

5. **Section 11, the scope of Theorem 11.2.** The theorem gives a crossing edge somewhere in the coset graph $\Gamma_n^x(R)$, not in a prescribed component. This matches Section 4, where the levels without crossings are the same for the whole coset.
   An argument that chooses its level depending on the component is not excluded, and the list of exceptions after the proof does not name it. Add it. (It cannot be excluded by a theorem of this form: in a finite component the level above the maximum is never crossed.)

6. **Abstract and introduction, what was known for $n=10$.** The 2023 paper says that for some $n$ it has constructions "showing" that the group is infinite at the numerical value. It puts the caveat about the limit point only on $n=8$ and $n=12$. For
   $n=10$ it gives a figure and the value, and no argument. The abstract's "the others had been proposed from geometric constructions" treats the three orders alike. The introduction separates them only by naming $8$ and $12$ in the caveat.
   One clause, such as "for $n=10$ infinitude was asserted there, without a written argument", would be fair. It also bears on item (4) of the decision box.

### Minor

7. **Remark 6.4.** The list of return times does not match the stated number of steps. An independent exact run of $10^9$ steps gives one more value, $315{,}970{,}961=4\cdot78{,}992{,}785-179$, so the rule is seen over eleven values. The
   note obtained the ten values from $4\cdot10^8$ steps. State that number, or list the eleventh value.
8. **Section 11, "Large clusters".** (a) The 2023 paper says that its entries rest on points with at least $10^{10}$ images. The caps here are $2\cdot10^7$ to $10^8$ cluster points. Say so, since otherwise the reader takes this paragraph for the stronger evidence.
   (b) "The programs and data are in the notes of the unpublished branch": there are two unpublished branches, and the files are in `scripts/percolation` of `research/percolation`.
9. **The question of the 2023 paper.** It asks for "a generator of infinite order". The paper reports "an element of infinite order". The reading is right, because the source also calls $ab^{-1}$ a "single generator", but a half-sentence should say that it is a reading.
10. **Notation that clashes between old and new parts.**
    - $s$ is the coordinate on the segment and, two pages later in the same section, the number $2(\zeta^3-1)$.
    - $m$ is a positive real in estimate (i), an exponent in $\varepsilon=(2\kappa-1)^m$ and a divisor in Theorem 6.3, all in Section 6.
    - $f$ is the bounded correction in Theorem 11.2 and a linear functional in the proof of Lemma 11.3, directly below it.
    - $\varphi$ is the golden ratio and $\phi(n)$ is Euler's function. They look alike, and Section 11 uses both.
    - $\lambda$ is a slope in Section 6, a homomorphism in Section 11 and a parameter in Appendix A. $\kappa$ is a cosine in Section 6 and $(q^2-1)(1-q)^2$ in Section 10. $g$ is a group element in Section 6 and the function $g(n)$ elsewhere.

    The first three are worth changing.
11. **Section 6, "syllables".** The word is used for the lengths $36$ and $34$ and is not defined. (A syllable is a power of one generator.)
12. **Decision box, item (5).** If the branches are not published, the abstract and the case $n=5$ of Theorem 1.9 change as well, because they rest on the certificates. The box mentions neither.
13. **Layout.** No overfull lines, no undefined references. Small faults:
    - page 22: the paragraph "Names are relative to the namespace …" has very wide word spaces;
    - Table 6 stands alone on page 23, after the references;
    - Table 6, first column: "End of the lower bound" is stretched;
    - Tables 1–6: the captions touch the bottom rule;
    - Figure 1: the dashed line runs through the label $-1$.

## What was checked, and how

**Lemma 6.1.** Read line by line. The excluded set is countable. The process stays in $(-\lambda,1)$ and never meets $0$ or an exception. Two equal values force equal $i$ and $j$. It agrees with the Lean theorem, including natural exponents, the countable set of exceptions and the dependence of the power on $u$.

**Proposition 6.2, Table 5 and the paragraph on $ab^2$.** Recomputed with new code in exact arithmetic over $\mathbb Q(\sqrt5)$. The points are $A+sV$ with $A,V\in\mathbb Z[\zeta_5]$. Each disk test is an exact quadratic polynomial in $s$. Its sign is decided on the whole interval
from the end values and the vertex. A letter counts as idle only if $f>0$ on the open interval, so contacts with the rim are treated exactly.
- $g=ab^{-1}$: $g^7,g^7,g^9$ act as the three words in (10), with shifts $2\varphi-2$, $2\varphi-2$, $2\varphi-4$ and linear part $1$.
- The idle letters are exactly the $5+5+6$ rows of Table 5, in that order, with the listed end values.
- The four polynomials with a zero at an end are the four in the text. In all other rows both end values are at least $6-2\varphi$.
- $g=ab^2$: $g^9$ on $(0,2-\varphi)$, $g^4$ on all of $(2-\varphi,2)$ and $g^6$ on $(2,2\varphi)$ act as $a^3b^4a^4b^4$, $abab^2$ and $b^2a^4b^4$, with shifts $2\varphi-2$, $2\varphi-2$, $-2$.
- The remark that $ab^{-1}$ and $ab^2$ do not depend on the conventions was checked by hand.

**Certificates (Theorem 1.8 above the critical radius, Theorem 6.3).** All fourteen lines in the appendix of the note were sampled with new code at 50 digits: 12 random points on each of the two segments, at one to four radii per line. Every sample is carried to the claimed point by a power
of the word. The radii cover the ranges in the theorem, and the ranges for $n=5$ overlap as stated. This is sampling. The proof is the Lean certificate.

**Theorem 1.9, large radii.** Every step was redone by hand: estimates (i) and (ii); sums, negatives and conjugates of deep numbers; the formula for $\iota$; the three real parts; the choice of $N$; the element at the rim, which is the same for all three $e$ and all offsets; the identities (12); the sizes $8\varepsilon$, $20\varepsilon$,
$52\varepsilon$; both cases of the exchange; the last three factors; irrationality of $\lambda$; the reduction of two orders to their greatest common divisor. The thresholds on $r$ do not depend on $t$. In particular the first test is exact up to the rim.
The identities and size bounds were also evaluated at 80 digits for $7\le n<200$ and $n=1000$. For $n=7$ and $n=8$ the full word was built from $a$ and $b$ (9,038 and 393,434 syllables, with $m$ as the proof requires) and followed at 60 digits with real disk tests, at two radii
and 12 points each, some within $10^{-9}$ of the ends of the segments. It exchanged the segments every time.

**Remark 6.4.** New exact integer program: open after $10^9$ steps, returns $91$, once $112$, then the listed values and the one in finding 7.

**Theorem 11.1.** Both inclusions, the change of centre, the bound $|O|\le2n|C|$, $|C|\le2|O|$, and the density of $\mathbb Z[\zeta]$ were checked by hand. Both inequalities also held for 480 random starting points with $n=5,7,9,10,12$ (floating point, all orbits finite).

**Lemma 11.3 and Theorem 11.2.** Read line by line, with attempts to break the quantifiers, the case $m=0$, half-integral and real $t$, $R$ equal to $r_c(n)/2$, and components with repeated second coordinates. No fault was found.
- Surjectivity of $\ell$ is used and assumed. $R'$ depends on $\ell,m,M$ and not on $x,f,t$.
- The path has more than $2m$ edges, so the vertices can be dropped. $D-2M>1$ gives the integer $h$.
- The remark on Section 4 is right. For $n=5$, $5\lambda$ is a surjective homomorphism, its values on $v-v_0$ are as stated, and one round of leaf removal is what the proof uses. For $n=8,10,12$ the counter $h$ is a homomorphism and the correction is at most $1$.

**Numbers in Section 11.** Compared with the raw output in the percolation branch: the ten orders, the caps, $n=31$, the finite cluster for $n=33$, and the numbers of starting points. $g(n)$ was recomputed: among the ten orders it lies in the rounding interval of the entry exactly for $n=33,80,81$.
All ten table entries agree with the 2023 paper. The large cluster searches were not repeated.

**Lean.** Every theorem in Table 6 was elaborated against the existing build, in its own worktree. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.
- *New branches.* Printed for all twelve theorems of `InfiniteOrder/Statements.lean`, for `orderOf_eq_zero_of_exchange`, and for the eight theorems of `SwitchGraph.lean` used or implied by the paper. The definitions of the turns (clockwise, closed disks, centres $\mp1$), `permA`, `permB`, `NormalizedStep`, `SwitchAdj` and `criticalRadius` were read.
- *Order of composition.* `permB ^ 2 * permA`, `permB⁻¹ * permA` and `permB * permA ^ 3` mean $ab^2$, $ab^{-1}$ and $a^3b$ in the paper's order.
- *Hypotheses.* Lean has $n\ne0$ where the paper has $n\ge2$, and excludes also $n=0,1$ in `exists_radius_iff`. The theorem on dense sets assumes a radius with an infinite group, which holds for $n=5$ and $n\ge7$.
- *Older statements.* The statements in the table were compared again, with attention to equal and unequal radii and orders. The statuses are right: Theorem 1.2(1) is formalized for equal radii only, 1.2(2) for any two orders $\ge2$, Theorem 9.1 for unequal radii.

**The rest of the text.** The abstract, the introduction, the related work, the open questions, the decision box and all cross-references were compared with the body. Apart from findings 1–6 and 12, nothing numerical or cited is presented as proved, and no wrong cross-reference was found. The two quotations from the 2023 paper, its convention for words and
direction, its Theorem 1 with the omitted converse, the belief about the critical radius, the closed forms and the values in Table 1 were confirmed in the PDF. The cited commit is on `codex/holonomy`, which has a remote copy; the two other commits are on no remote branch known to the local clone.

**Compilation.** A copy was compiled in a temporary folder (23 pages, no warning about references or citations). All pages were rendered and looked at.

## What was not checked

1. The Lean proofs beyond elaboration against the existing build and the axiom printout. Nothing was rebuilt from scratch.
2. The certificates as proofs outside Lean. The undecided tests in finding 1 are taken from the note.
3. The full word of the large-radius proof for $n\ge9$ (a run for $n=9$ and $n=11$ was stopped). There the evidence is the proof, the identities and Lean.
4. Sections 2–5 and 7–10 and Appendix A line by line. They were read for consistency only and are covered by the two earlier reports.
5. The large cluster computations, and the claim that no effect of $\phi(n)$ can be separated in the data (only compared with the note).
6. Sources other than the 2023 paper: the forum thread, Engel, Gossow, Wu, the DeepMind formalization and the papers on piecewise isometries. No literature search was made, so "we found no earlier proof" was not tested.
7. Whether the repository and the branch `codex/holonomy` are visible to the public.

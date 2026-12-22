# Referee report: elements of infinite order

Authors: Claude

Subject: `TDCSG/InfiniteOrder/`, `notes/proofs/infinite-order.md` (called "the note"), `scripts/infinite-order/`, at commit `fe4507a1`.

## Verdict

The Lean theorems are correct as statements and say what Theorems 1–4 of the note say. No vacuity, hidden hypothesis or weakened checking was found, and every word was confirmed with independent code. The method in the note is sound, with small omissions (findings 5 and 6).

Section 5 of the note is not reliable. Two of its numerical claims are wrong (findings 1 and 3), a third is contradicted by an exact computation (finding 2), and one constant is wrong (finding 4). The open question in its item 5 (all orders at large radius) appears to have a short answer: a construction is given in finding 8 and was checked for eight orders. A simple extension to all multiples of 5, 8, 10 and 12 is missing (finding 7).

## Findings

### Wrong

**1. Section 5, item 2 (order 8 at the critical radius): the orbit closes.** In exact integer arithmetic in $\mathbb Z[\zeta_8]$, with $r^2=10-5\sqrt2$, the orbit of $1-\zeta^2+\zeta^3$ under $ab^5$ closes after 1038 steps. The orbit of the mirror image closes after 56.

The likely cause is a wrong radius. The example command in `line_return.cpp` uses `1.711412235`, but $\sqrt{10-5\sqrt2}=1.7114123372\ldots$. The error is $10^{-7}$, and the critical orbits touch the rims exactly. With the short value the script gives 45 return types and times above $10^6$, which matches the text of the note. With the radius to 19 decimals it gives 2 types. So the renormalization described there belongs to a radius just below the critical one, or to the rounding, and should be withdrawn.

The conclusion that $ab^5$ is a candidate survives for other starting points. The orbit of $2-\zeta+2\zeta^2-\zeta^3$ under $ab^5$, and that of $-1+2\zeta-\zeta^2-\zeta^3$ under $ab$, are open after $10^9$ exact steps, and their conjugate coordinate keeps growing (to about $3.7\cdot10^6$ and $1.5\cdot10^7$). These are numerical observations, not proofs.

**2. Section 5, item 3 (order 12 at the critical radius): there are candidates.** At the exact value $r^2=40-22\sqrt3$ the words $ab^{7}$, $ab^{11}=ab^{-1}$, $a^5b^7$ and $a^5b^{11}$ have open orbits. The orbit of $-2\zeta+\zeta^3$ under $ab^{-1}$ and that of $1-\zeta+3\zeta^2-3\zeta^3$ under $a^5b^7$ are open after $10^9$ exact steps. The conjugate coordinate grows by a factor between 8.6 and 9.1 per tenfold number of steps, to about $10^8$.

The author's `scan.cpp` finds the same four words when given the radius to 19 decimals. At `1.3760` it finds no word with an open orbit. The radius the author used is not recorded, so it is not certain that finding 4 is the cause. A growth just under the script's threshold of 9 for "steady escape" is another possible reason. In either case "We have no candidate" should go.

**3. Section 5, item 6: $ab^2$ for $n=5$ does not close at all tested $r\ge2.6$.** The author's `el2.cpp` gives orbits that are open after $10^8$ steps, with linear growth of the conjugate coordinate, at $r=2.6$, $2.601$, $2.605$, $2.61$ and $2.62$. All its starting points close at $2.65$, and the one it follows closes at $3.0$. In floating point, 27 of 300 random points at $r=2.6$ and 23 of 300 at $r=2.61$ are open after $3\cdot10^7$ steps, and none at $2.65$, $2.8$, $3$ and $4$.

The change therefore lies between about $2.62$ and $2.65$, not at $2.6$. The sentence "So infinite order at the critical radius does not give infinite order above it" is written as a consequence, but it rests only on numerical evidence and should say so.

**4. $\sqrt{40-22\sqrt3}=1.376547\ldots$, not $1.3760$.** The wrong value appears twice in item 1 of Section 5 (the constant and the gap $[1.3760,1.7)$) and in the module docstring of `Twelve.lean` ("`1.3760…`"). The gap is $[1.3765\ldots,1.7)$. Other notes in the repository and the paper have the right value.

**5. The powers in Section 3.**
- At $r=\sqrt{3+\varphi}$ the powers of $ab^2$ that occur on the first segment are 4 and 9. The power 10 stated in the note does not occur, and is not a leaf of the certificate either (its leaves are 4, 9, 13 and 17). On the second segment the power is 6 throughout, not only "near the cut". The powers 13, 17 and 25 occur at larger radii.
- For $a^3b$ at $\sqrt{4-\varphi}$ the powers are 37 on the first segment, and 56 or 76 on the second (76 on about half of it). The table omits 76. The module docstring of `Ten.lean` says that "its powers `37` and `56` exchange two adjacent segments", which is false as written.

None of this affects a theorem.

### Gap

**6. The written proof is not complete without Lean.** The exchange lemma is proved completely and correctly. The following is missing from the rest.
- *The data.* The long words, their lines, and $\alpha,\beta$ for orders 8, 10 and 12 are given only by reference to the Lean files. A reader cannot check Theorem 4, or Theorem 2 above $2.5539$, from the note.
- *Irrationality.* The note never says that $\beta/\alpha$ must be, and is, irrational for each word. It is: all the ratios lie in $\mathbb Q(\theta)$ and are not rational.
- *From $c$ to $r$.* The certificate covers a range of $c$. That every $r$ in the stated range occurs needs continuity of $c\mapsto|P+1+cU|$ and the intermediate value theorem, and for unbounded ranges also that it tends to infinity. Lean proves this; the note does not mention it.
- *Strictness for a turn that does not act.* "Its sign on a box is decided at the corners" needs care. Values $\le0$ at the corners give $F\le0$ inside. Values $\ge0$ give only $F\ge0$, while a turn that does not act needs $F>0$. The missing step is that the box is open in $X$ and in $Y$, and $F$ is affine in each of them, so one nonzero corner value is enough. For the unbounded case the checker asks for a nonzero value at the lower end. This is the point where rim contacts matter, and it should be written out.
- *Which corners.* In the variables $(X,c)$ only the test "acts" can be decided at corners. The test "does not act" must use $(X,Y)$. The docstring of `Certificate.lean` says this; the note does not.

I checked each of these steps by hand, and the Lean proof handles all of them: closed disks, inactive turns, open segments, the countable exceptional set (which contains the cuts in $X$ and in $Y$), degenerate ranges $c_0=c_1$, and the slope argument.

**7. An easy extension is missing.** Since $a_{kn}^k=a_n$ and $b_{kn}^k=b_n$ at equal radii, $GG_n(r)\le GG_{kn}(r)$. Theorems 2–4 therefore give elements of infinite order for
- every multiple of 5 and $r\ge\sqrt{3+\varphi}$;
- every multiple of 8 and $r\ge1.91$;
- every multiple of 10 and $r\ge1.72$, and also at $r=\sqrt{4-\varphi}$;
- every multiple of 12 and $r\ge1.7$.

The identity for $a$ and $n=5$ was checked in Lean in a scratch file. For order 10 and $r\ge\sqrt{3+\varphi}$ Theorem 2 already suffices, so the third word for order 10 is not needed.

**8. The open question in item 5 of Section 5 seems to have an affirmative answer.** The claim is: for every $n\ge7$ there are one word $g$ and a radius $R_n$ such that $g$ has infinite order in $GG_n(r)$ for all $r\ge R_n$. With Theorem 2 this covers every $n\notin\{1,2,3,4,6\}$. The proof sketch below is mine. It has not been refereed or formalized.

*Setup.* Let $\zeta=e^{2\pi i/n}$ and write points as $-1+P$, so that $a$ is $P\mapsto\zeta^{-1}P$ for $|P|\le r$. Let $M=2(1-\zeta)\mathbb Z[\zeta]$, the translations in the group generated by the two full rotations. $M$ is dense in $\mathbb C$ because $n\notin\{1,2,3,4,6\}$.

*Step 1, free translations near a rim.* Take points near $P=r\nu$, with $\nu$ one of $\zeta,1,\zeta^{-1}$, and let $h=\lfloor n/2\rfloor$. For large $r$ the word $b^ha^{-h}$ acts there as the translation by $2(\zeta^h-1)$, which points into both disks. All its disk tests hold with a margin independent of $r$, because $\cos(2\pi k/n)>0$ and $\cos(2\pi(k-h)/n)<\cos(2\pi k/n)$ for $k=-1,0,1$ and $n\ge7$. After enough repetitions the points are so deep that any given word acts by its full rotations. Conjugating by such a power gives, for each small $u\in M$, a word that translates by $u$ near all three rim points at once. In the same way there is a word for $P\mapsto\zeta^2P+\sigma$ from the third rim point to the first.

*Step 2, the exchange.* Let $\varepsilon\in M$ be small, let $\mu>0$ be irrational in $\mathbb Z[\zeta+\zeta^{-1}]$, and put
$$u_1=-\varepsilon(\zeta^2+\mu),\quad u_2=\varepsilon(\zeta+\mu),\quad \lambda=\tfrac{\mu}{1+\mu},\quad D=\varepsilon(1+\mu)(\zeta^2-\zeta).$$
Then $\zeta u_1+\zeta^2u_2=\lambda D$ and $u_1+u_2=-(1-\lambda)D$. Start at $P=r\zeta+tD$ and apply, in this order: $a$; the translation $u_1$; $a$; the translation $u_2$; $a^2$; then $P\mapsto\zeta^2P+(1-2\lambda)D$.
- For $-\lambda<t<0$ the first two turns act and $a^2$ does not. The total is the translation by $(1-\lambda)D$.
- For $0<t<1-\lambda$ only $a^2$ acts. The total is the translation by $-\lambda D$.

The first and last tests are the exact comparisons of $|r\zeta+sD|$ with $r$, where $s=t$, and then $s=t+\lambda>0$ or $s=t-(1-\lambda)<0$. They hold for all large $r$. The middle test is strict under the conditions below. The exchange lemma applies with $V=(1-\lambda)D$ and $\rho=\lambda/(1-\lambda)=\mu$, which is irrational.

*Step 3, the conditions can be met.* With $\operatorname{Re}$ taken after division by $\zeta$, one needs
$$\operatorname{Re}\varepsilon(\zeta^2+\mu)<0,\qquad\operatorname{Re}\zeta\varepsilon(\zeta^2+\mu)>0,\qquad\operatorname{Re}\varepsilon(\zeta^2-\zeta)>0.$$
For large $\mu$ and $\arg(\varepsilon/\zeta)$ near $3\pi/2-\pi/n$ all three hold, and density of $M$ gives such an $\varepsilon$ of any small size.

*Check.* I built these words by program for $n=7,8,9,11,13,14,15,30$ (40 to 90 syllables) and tested sample points of both segments in 70-digit arithmetic. All eight words exchange the segments at each tested radius from $30$ to $10^9$. For $n\ge11$ they still do so at $r=10$. The word for $n=7$ has 62 syllables and works at $r=28$ and $30$, but not at the tested radii from $20$ to $26$.

This also settles order 7 (item 4) at large radii. The exact certificate for $n=7$ would need the cubic model mentioned there.

### Unclear

**9. The question in the paper.** The paper asks: "does every infinite two-disk group contain a point whose image is infinite, or a generator of infinite order?" The note quotes only the second half. Theorem 2 answers both halves for order 5 and equal radii, and this is worth saying.

**10. Numerical claims whose limits are not recorded.** Most claims in Section 5 are labelled numerical. The radii used at the critical values, the starting points and the step limits are not given, which is why findings 1–3 could not be seen from the text. Statements at a critical radius should use exact disk tests, since orbits touch the rims there.

### Minor

**11. The credit is right.** The paper says, before Theorem 2, that it omits for space "a proof that the single generator $ab^{-1}$ produces the same behavior". The note attributes this correctly and claims only the proof. "Same behaviour" is not literally "infinite order", but it implies it in context. The different conventions for rotation direction and order of composition do not matter, since a reflection and a conjugation relate the versions. The paper's Theorem 1 already gives infinite groups for these $n$ at large radius through arbitrarily small translations; it says nothing about a single element, and is worth citing in item 5.

**12. The reference to arXiv:2209.02300 is correct.** Its Section 12 constructs an infinite finitely generated torsion group of rectangle exchanges in dimension 3.

**13. "Leaves the left disk"** describes how $c$ was chosen. It is not a condition checked by the certificate and is not needed. It is true at all radii I tested.

## What was checked

**Statements.** I followed `rotation`, `diskRotation`, `diskPerm`, `permA`, `permB`, `GG`, `GG_eq_closure`, `sylPerm`, `wordPerm`, `Model` and `Line.radius`.
- The turns are clockwise by $2\pi/n$ on closed disks centred at $\mp1$.
- `permB ^ 2 * permA` means first $a$, then $b^2$, as in the note. The word lists are read from left to right.
- `orderOf g = 0` means that no positive power of $g$ is the identity.
- For $r<0$ the disks are empty, and for $r=0$ they are single points. The group is then trivial, and both sides of the equivalence for order 5 are false.
- The other theorems have only the stated lower bound on $r$ as a hypothesis.
- `finite_GG_five_iff` is an unconditional statement for all real $r$.

**Checking options.** `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for all seven statements. The files in `TDCSG/InfiniteOrder` contain no `sorry`, `native_decide`, `implemented_by` or kernel options. Lake reports the build as up to date.

**The words.** Independent code in 70-digit arithmetic, with 60 random points per segment and the words read from the Lean files, confirmed the stated translations in every case:

| $n$ | radii |
|---|---|
| 5, $ab^2$ | $\sqrt{3+\varphi}$, 2.149, 2.16, 2.2, 2.3, 2.4, 2.5, 2.5534, 2.5536, 2.5539 |
| 5, $ab^{-1}$ | $\sqrt{3+\varphi}$ (powers 7 and 9) |
| 5, 36 syllables | 2.5534, 2.5536, 2.5539, 2.6, 2.7, 2.8, 2.9149, 2.95, 3 |
| 5, 34 syllables | 2.9149, 2.95, 3, 3.5, 4, 10, 100, 1000, $10^6$ |
| 8, 10, 12, all nine long words | three or four radii each, near both ends of each bounded range, and 10 and 1000 for the unbounded ones |
| 10, $a^3b$ | $\sqrt{4-\varphi}$ |

**Numbers.** All coverage intervals in Section 3 were recomputed from the lines and are rounded inwards as claimed. The values 1.7114 and 1.5434 are right.

**Literature.** I read the main text of arXiv:2302.12950 and made two web searches. They found no earlier proof of these statements. They did find a 2025 TU Delft bachelor thesis, "Compound Symmetry Groups" by J. Wu. Its abstract does not mention elements of infinite order.

## What was not checked

- The full text of the TU Delft thesis (the file could not be fetched), and the literature beyond two searches.
- The proof of `finite_GG_five_iff` and of the infinitude theorems for orders 8, 10 and 12, which are used or quoted.
- The negative search results in items 1 and 4 of Section 5, and the search programs apart from the runs named above.
- The numerical check samples points; it does not replace the certificates between samples.
- The construction in finding 8 beyond the sketch and the numerical check. No value of $R_n$ is claimed.
- Rebuilding the Lean files from scratch.

---

# Second report: the revision at commit `82b57b3b`

This section covers the changes since `fe4507a1`. The text above is the first report, unchanged; it describes the earlier version.

## Verdict on the revision

**The general theorem (Theorem 6) is correct as stated, and Section 4 of the note proves it without Lean.** I recomputed every identity, sign and size in that section by hand and found no error. The proof is close to my own sketch, so I looked in particular for steps the sketch had passed over; they are now filled in. Since I am not independent of the idea, the Lean proof and the numerical test below carry weight here that my reading alone would not.

All severity "wrong" findings of the first report are resolved, and so is the gap in the written proof. What remains is one missing easy consequence (R1) and minor points (R2–R5).

## New findings

**R1 (gap, not an error). Unequal orders with a common divisor follow at once.** Item 5 of Section 6 says that for two orders $n_1,n_2$ "the construction has not been carried over". For equal radii and $d=\gcd(n_1,n_2)\notin\{1,2,3,4,6\}$ nothing needs to be carried over: `GG_le_GG_mul` gives $GG_{d,d}(r,r)\le GG_{n_1,n_2}(r,r)$, and Theorem 6 applies to $d$. I checked this corollary in Lean in a scratch file, for nonzero $n_1,n_2$. In the same way the explicit radii of Theorem 5 hold when $5$, $8$, $10$ or $12$ divides both orders. The case that is open is $\gcd(n_1,n_2)\in\{1,2,3,4,6\}$ with $\operatorname{lcm}(n_1,n_2)\notin\{1,2,3,4,6\}$, for example orders 5 and 7, or 2 and 5.

**R2 (minor). `exact_orbit.cpp` is not exact at rational radii for very long orbits.** `sgn` squares numbers of the size $2\cdot\text{den}\cdot|x|^2$ in 128-bit integers. At $r=2.645$ (denominator 40000) this overflows once coordinates reach about $10^7$, which the claimed $10^9$ steps exceed; $2.62$ and $2.63$ are also affected. I repeated these runs with a sign test that cannot overflow, and the claims in the note are right. At the critical radii (denominator 1) the numbers fit. The program should use a safe test, or state its range.

**R3 (minor). Word order in `Large.lean`.** The module docstring lists the word from left to right, but writes the inward step as "the word `a⁻³ b³`". In the Lean code $b^3$ is applied first (`(permA ^ 3)⁻¹ * permB ^ 3`), so in the convention of that list and of the note it is $b^3a^{-3}$. The code and the note are right.

**R4 (minor). Small omissions in Section 4.** In Step 1, conjugation by $a$ also needs $D$ increased by $|\sigma|$, so that the last turn acts. For two deep elements the same enlargement is stated, for the conjugate it is not. In Step 2 the bound on $r$ for $T^N$ uses $K+4N$ in place of $K$; the text says only "depending on $K$ and $N$". Neither affects the proof.

**R5 (minor). The radii in the last remark of Section 4 belong to one particular choice of words.** `large_radius.py` reproduces them. My own word for the same $m$ and $N$ has 46 to 48 syllables and starts to work at different radii (for $n=7$ at 28 instead of 25, for $n=11$ above 100 instead of at 80). The note calls the radii observations and not bounds, which is right; it could add that they depend on how the translations are spelled.

## 1. Statements

- `exists_radius_iff (n : ℕ)` reads: there is a real $R$ such that for every real $r\ge R$ there is $g\in GG_{n,n}(r,r)$ with `orderOf g = 0`, if and only if $n\notin\{0,1,2,3,4,6\}$. $R$ may depend on $n$, and $g$ on $r$. The note says this, and says in a remark that the single word is part of the proof and not of the Lean statement.
- *The "only if" direction is not vacuous.* It takes the element at $r=R$ and contradicts finiteness of the group. The proof gives more than the statement: for $n\in\{0,1,2,3,4,6\}$ no radius at all has an element of infinite order. The note says so in Section 4.
- *$n=0$.* The turn has angle $0$ in the library, both generators are the identity, and the group is trivial (`finite_GG_zero`). The note mentions the convention.
- `finite_GG` has only the hypothesis on the least common multiple and holds for all radii.
- `GG_le_of_dvd` needs $n\ne0$, and it is needed: $5\mid0$, but $GG_0$ is trivial. `GG_le_GG_mul` allows two orders and two radii with nonzero factors. `exists_of_dvd` excludes $n=0$ and has the radii of Theorem 5.
- `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for all four new statements. `Large.lean` and `Divisibility.lean` contain no `sorry`, `native_decide` or options. Lake reports the build as up to date.

## 2. The written proof

**Section 4.** Checked line by line:

- both estimates (i) and (ii);
- the module of deep translations, including $s=-2(1-\zeta)(1+\zeta+\zeta^2)$;
- the action of $T=b^3a^{-3}$ and its three real parts, with the bound $-2\delta$ from $\kappa>\tfrac12$;
- the persistence of the condition on the offset under $T$;
- Step 3, including the return by $T^{-N}$;
- the identities 1–4, the size bounds, and the hypotheses of Step 3 at each of its uses;
- the inactive turns: strict inequality from (ii) for every $r\ge0$, with no margin needed as $t\to0$ or $t'\to0$;
- the turns that act arbitrarily close to the rim: the exact factorization $t(2r\gamma+t|V|^2)$;
- the final translations $(t+1)V$ and $(t-\mu)V$;
- the irrationality of $\mu=2+2\cos(2\pi/n)$, which is also the ratio of the two lengths.

The lower bounds on $r$ depend on $n$ only and are finitely many. The proof uses nothing about $n$ beyond $\kappa>\tfrac12$ and irrationality, as claimed.

**Section 2 and the appendix.** The four omissions of finding 6 are filled correctly: the data, the irrationality of the ratio, the passage from $c$ to $r$, and the strictness and choice of corners for a turn that does not act. I wrote a separate exact checker from the text of Section 2 alone. It confirms all 14 lines of the appendix, including the unbounded ranges, with the powers stated in Section 3, and it meets undecided tests exactly in the lines 5.1, 5.2 and 10.0. The appendix agrees with the Lean data in all 14 lines. The author's `check_note.py` also passes.

## 3. Numerical test of the general construction

I built the word from the text of Section 4 with my own code and tested it in 80-digit arithmetic, with 24 points on each segment, two of them at relative distance $10^{-12}$ from the ends.

| $n$ | $m$ | syllables | radii at which the exchange holds | tested radii at which it fails |
|---|---|---|---|---|
| 7 | 1 | 46 | 28, 30, 100, $10^6$ | 10 to 25 |
| 7 | 2 | 98 | 50, 100, $10^6$ | 25 |
| 7 | 4 | 568 | 100, 1000, $10^4$, $10^6$ | none tested |
| 8 | 1 | 48 | 40, 100, $10^6$ | 25 |
| 9 | 1 | 48 | 100, $10^5$ | 20, 30, 40 |
| 11 | 1 | 46 | $10^5$ | 40 to 100 |
| 23 | 1 | 46 | 1000, $10^4$, $10^7$ | 100 to 700 |
| 29 | 1 | 46 | $10^4$ | 500, 1000 |
| 50 | 1 | 46 | $10^4$, $10^5$, $10^7$ | 1000 |
| 101 | 1 | 48 | $10^5$, $10^6$, $10^8$ | $10^4$ |

All also hold at $10^{12}$. For $n=7$ the value $m=4$ satisfies the condition $100\varepsilon\le\delta$ of the proof, so that row tests the word with the $\varepsilon$ of the proof. The other rows use larger $\varepsilon$ than the proof allows. Failures at small radii are consistent with the theorem.

## 4. Section 6 of the note

Recomputed with my own integer program:

- **Order 12.** Exactly eight words $a^ib^j$ have open orbits (coefficients at most 3, $10^6$ steps), with largest factor $8.96$. The orbits of $(0,-2,0,1)$ under $ab^{-1}$ and $(1,-1,3,-3)$ under $a^5b^7$ are open after $10^9$ steps.
- **The return times.** They are as stated, and I followed them to $4\cdot10^8$ steps, one level further than the note: $78992785$ for $ab^{-1}$ and $90177624$ for $a^5b^7$. Both fit the recursions $t'=4t-179$ and $t_k=88+344\cdot4^k$, and the counts halve at each level.
- **The displacements.** In exact arithmetic in $\mathbb Z[\sqrt3]$, the ratio of consecutive differences is exactly $2-\sqrt3$ through all ten observed levels, for both words. The displacements of $ab^{-1}$ tend to $-2.3397459\ldots$. So the note's "to the accuracy of the computation" can be strengthened to an exact statement for the observed levels.
- **Order 8.** Exactly 16 words, all with $i,j$ odd, and largest factor $8.25$ at $10^6$ steps. The closing times 1038 and 56 are right. The orbit of $(2,-1,2,-1)$ is open after $10^9$ steps. The factor $5.97$ for $a^6b^5ab^2$ was reproduced with the author's program.
- **$ab^2$ for order 5.** Open after $3\cdot10^8$ steps at $2.6$, $2.62$, $2.63$ and after $10^9$ at $2.645$, with linear growth. All starting points with coefficients at most 3 close within $3\cdot10^7$ steps at $2.65$, $2.66$, $2.7$, $2.8$, $3$ and $4$; the longest took $12390255$ steps.

The labels are right. The note defines "open", says that it proves nothing, and marks the renormalization and the dependence on $r$ as unproved. The argument "if the pattern holds for all $k$, then $ab^{-1}$ has infinite order" is correct.

## 5. Status of the first report's findings

| finding | status |
|---|---|
| 1. order 8, closing orbit | resolved |
| 2. order 12, candidates | resolved |
| 3. $ab^2$ for $r\ge2.6$ | resolved |
| 4. $1.3760$ | resolved, in the note and in `Twelve.lean` |
| 5. powers in Section 3 | resolved, in the note and in `Ten.lean` |
| 6. incomplete written proof | resolved |
| 7. multiples | resolved; see R1 for unequal orders |
| 8. large radius | resolved: proved in the note and in Lean |
| 9. both halves of the paper's question | resolved |
| 10. limits of numerical claims | resolved |
| 11, 12, 13 | no change was needed; the paper's Theorem 1 is now cited |

## 6. Novelty, and what stays open

Two further web searches found no earlier statement or proof of Theorem 6 or of anything that implies it. The only later work on these groups that appeared is the TU Delft thesis already mentioned. This is not an exhaustive search.

The 2023 paper asks whether *every infinite* two-disk group contains a point with infinite image, or a generator of infinite order. For equal orders and equal radii the branch answers this as follows.

- **Order 5:** completely, at every radius.
- **Orders $n\ge7$:** at all radii $r\ge R_n$, where no value of $R_n$ is given; from the explicit radii of Theorem 5 for multiples of 5, 8, 10 and 12; and at $\sqrt{4-\varphi}$ for multiples of 10.
- **Orders 1, 2, 3, 4, 6:** there is nothing to answer, since the groups are finite.

What remains open:

1. For equal orders $n\ge7$ and equal radii, every $r$ for which the group is infinite and which is not covered above. For $n=8,10,12$ these are the intervals in item 1 of Section 6. In particular the question is open at the radii $\sqrt{10-5\sqrt2}$ for $n=8$ and $\sqrt{40-22\sqrt3}$ for $n=12$.
2. Unequal orders with $\gcd(n_1,n_2)\in\{1,2,3,4,6\}$ and an infinite group, at any radius.
3. Unequal radii, apart from what follows from subgroups.

So the closing question is answered only in part. The note says "at large equal radii" and "the general question is open", which is accurate.

## What was not checked in this round

- The search limits and negative search results in items 1 to 3 of Section 6, and the scans of words with four syllables (the factors $9.14$ and $11.60$).
- The sampled powers in Section 3, beyond agreement with my earlier samples, and the "up to 45 types" for order 8.
- The Lean proofs in `Large.lean` line by line; I read the statements, the main construction and the final assembly, and rely on the kernel for the rest.
- The proofs of `finite_GG` and `finite_GG_five_iff`.
- A rebuild of the Lean files from scratch.
- The full text of the TU Delft thesis.

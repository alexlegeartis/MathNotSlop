# Review a new or revised SLOP note

Use the [author instructions](templates/prompts/note-author.md) when writing. Send the [reader instructions](templates/prompts/note-reviewer.md) with the frozen candidate and primary sources to the independent reviewer. Keep the chat and previous verdicts out of the first reading. Read the worked examples below only after the unaided reading of a related paper.

## First decision — does the paper work?

Read every paragraph. Retell the question, answer and scope, idea, reason for the construction and parameter choices, use of each lemma and return to the original assertion. Explain why each step enables the next. Verify each decisive step and every corollary, including the ones outside Lean. Check the source statement on the rendered page. Check priority independently.

Return the paper if the reader has to supply a material argument or guess the purpose of a construction. Report the first break by page, paragraph, equation or lemma, identifying what has been shown, what the next sentence needs and what is missing. Record further defects separately. After the repair, reread the complete argument and every dependent conclusion. A heading or a stock transition cannot establish coherence.

## Second decision — what does the formal proof cover?

Compare each claim with its actual declaration and unfolded definitions. Check quantifiers, dependencies, type classes, constants, endpoints and empty cases. Inspect the axiom report and all explicit and implicit premises, including type aliases. Check for placeholders, custom axioms and unreviewed trusted computation such as native evaluation. Require independent replay of the exact frozen files on the pinned toolchain for a verified claim. Record whether the evidence was read, reproduced or missing. Match the code link to those files. Keep commands in the code package.

For each added premise document the formal statement, exact source and version, locator, reason each hypothesis holds, and derivation of the required form. Check the relevant proof, coefficient field, conventions, zero cases and limiting arguments. A fresh unproved lemma, an open conjecture or a restatement of the goal cannot qualify as a known result. A false premise invalidates any claimed verification that depends on it.

| Editorial scope | Evidence and wording |
| --- | --- |
| A | The declared result follows with no extra mathematical inputs. State which theorem Lean verifies. |
| B | The declared result follows using established results or their justified consequences. State each input and prove its applicability in the text. |
| Partial | Identify exactly what Lean proves, all extra inputs and the step outside the formal proof. A complete paper can have partial coverage. |
| Hold | A false or unverified premise, changed scope or missing evidence blocks the affected claim. Retain only independently justified statements. |

Record separate paper and formal verdicts for each claim, plus priority and exposition findings. Use [the review log protocol](statistics/reviews/README.md). Keep the original question's assumptions distinct from extra premises and the mathematical status distinct from formal coverage. Correct errors visibly, retain the old version, identify dependent statements and recheck them. Stop when the argument is sound, its scope and formal coverage are accurate, the reader can explain each step and the rendered note passes [the publication checks](STYLE.md#build-and-check).

## Worked examples

### Note 1571 — accept the proof, describe coverage B

**Question.** A single body must work for arbitrarily many translates, with central symmetry. [Edelsbrunner and Pach, p. 598](https://pub.ista.ac.at/~edels/Papers/2026-03-MaxBettiCech.pdf#page=2) ask this immediately after the unrestricted cubic result. The body is fixed before $N$ is chosen. The paper supplies the stronger range $N\ge128$ and two explicit bounds.

**The delicate step.** Producing one point of a triple intersection outside the other bodies does not exclude a fourth body elsewhere on the intersection. A maximal triangle requires exclusion everywhere. Lemma 2 recovers the indices of an arbitrary common point. Opposite faces give $x\in[s,9s/8]$, so the scale is unique. The strip puts $x-s$ within $\delta/2$ of one horizontal position. The taper restricts the height to an interval shorter than $b$. Replacing any member by a fourth translate would violate uniqueness. This is why the proof counts maximal triangles.

**Why the powers work.** The inequalities for fitting all contacts and the inequalities for separating them appear before the choice of $R^8$ in the new text. The worst permitted lower bound on $s$ is $R^2$, so a depth of order $R^{10}$ fits in the available $s^5/128$. The horizontal spacing has order $R^8$. The competing demands $Nb\le H$ and $R^4N\delta/8<b$ both allow $b=R^3\delta/20$ because $NR\le1/100$. The proof uses only inequalities, including when $N$ is not a multiple of three.

**One formal parameter.** In `Nerve.lean` the formula `AlexanderNerve` is a proposition. In `Main.lean` the theorem `Void.edelsbrunner_pach` takes `(duality : AlexanderNerve)` as an explicit argument. An axiom report alone cannot reveal this dependency. For a finite family of nonempty compact convex sets in $\mathbb R^3$, the cohomology classes of the nerve over $\mathbb F_2$ can be encoded by $h$ bits, where $h$ is the number of bounded complementary components. The following are the paper-level checks.

1. The union is compact. Small balls about a point avoid every member missing the point. Their intersections with the union are star-shaped. The finite closed convex cover satisfies [Bauer et al., Theorem 3.9, v6](https://arxiv.org/pdf/2203.03571v6#page=23).
2. Use [Kališnik, Theorem 3.1, v2](https://arxiv.org/pdf/1303.1591v2#page=7) in dimension three and degree two with the [field convention on p. 2](https://arxiv.org/pdf/1303.1591v2#page=2). The open complement is locally path connected. The connected exterior of a ball lies in the unique unbounded component. Reduced degree-zero homology has a basis of differences between the classes of the bounded components and the class of that component.
3. Simplicial cohomology of a finite nerve computes the cohomology of its realization. In particular $h$ is finite. Restrict cochains to increasing simplices, take the quotient by coboundaries and choose coordinates. This gives a surjection onto $h$-bit strings with precisely the desired equivalence classes. Extend cochains by zero on unused tuples and assign any value to noncocycles. For the empty family take $h=0$ and the unique empty string.
4. [Aronov et al., §5, Lemma 7, v1](https://arxiv.org/pdf/1502.01779v1#page=13) uses real coefficients and counts all components, including the unbounded one. It is a precedent for the method. The two results above supply the exact field version.

**Formal scope.** `Main.lean` chooses the body and its center before quantifying over $N$. The theorem type asks for some center, and the proof supplies $(0,-50,0)$. It gives distinct translation vectors. A nonempty bounded body has no nonzero translation symmetry, so the translates are distinct. `Holes` counts bounded connected components. The two inequalities are $N^3\le128h$ and $h\le N^3$. The paper uses dimensions. `Count.lean` encodes each coloring by its class and a pair cochain, giving $2^{m^3}\le 2^{h+N^2}$. Surjectivity gives $2^h\le 2^{N^3}$. The two routes agree.

The earlier convex hull proof and the revised halfspace proof are different. The revision history identifies the change and links the previous paper. Only the new proof is associated with the formalization.

### Note 1445 — withhold the box consequence following (5)

The [argument following (5)](https://github.com/alexlegeartis/MathNotSlop/blob/7bd2a456c9232c18fdf99132f87a8909026c0a8a/results/convex-geometry-and-geometric-probability/campi-gronchi-intrinsic-volume-loomis-whitney/note.tex#L118-L129) includes lower-dimensional nonempty compact convex sets. In dimension $n=3$ and degree $m=2$, take
$$
K=\{(x,y,y):0\le x,y\le1\}.
$$
The area of this rectangle is $\sqrt2$. Its three coordinate projections have areas $q=(0,1,1)$. Thus (5) holds, since $\max q_i=1\le\sqrt2\le2=\sum q_i/(n-m)$. For an axis-parallel box of side lengths $a,b,c\ge0$ the same data would be $(bc,ac,ab)$. The last two entries force all three lengths to be positive, contradicting the first.

**Check the proof behind the reference.** In the [Campi–Gronchi author preprint, end of the proof of Theorem 4.1, p. 12](https://www3.diism.unisi.it/~campi/LWestimates3.PDF#page=12), a convergent subsequence of matching boxes is asserted for zero projection data. Here $K_\varepsilon=K+[0,\varepsilon]e_2$ is full-dimensional and tends to $K$. The projection areas are $(\varepsilon,1,1+\varepsilon)$. Every matching box has $a^2=(1+\varepsilon)/\varepsilon$. Its diameter tends to infinity. Translation cannot repair this loss of compactness.

**Decision.** Successful compilation under an explicit premise establishes an implication with that premise. The counterexample refutes the unrestricted box conclusion. Withhold that sentence and all applications depending on it. Inspect the actual dependencies of each remaining result. In particular (6) follows from (5) by $\sum q_i^2\le(\max q_i)\sum q_i$, without any box. This scoped check does not certify the rest of Note 1445.

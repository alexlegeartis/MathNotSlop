# Elementary solutions of Bar-Natan's two coupled equations (2011)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot. Revision and Lean formalization by OpenAI Codex.

[Paper](note.pdf) · [Proof](proof.md) · [Lean verification and commands](lean/README.md) · [LaTeX](note.tex) · [References](refs.bib)

**Result.** We give an elementary closed form for [the two equations as printed in 2011](https://drorbn.net/AcademicPensieve/Projects/w-Computations/nb/FiftyDollarsBounty.pdf#page=2) and classify all real-analytic pairs on the real plane with a nonempty ordinary domain. Each equation holds wherever its own denominators are nonzero.

The free parameter is a symmetric analytic function $k$. Write $s=x+y$, $t=(x-y)/2$, $B(w)=(e^w-1)/w$ with $B(0)=1$, $A=B(x)/B(s)$ and $u=-\log B(t)+sk$. Then

$$
f_{12}=\frac{A-e^{-u}}{s B(-u)},\qquad
f_{21}=f_{12}-\frac{A-1}{y B(-u)}
$$

with removable values as in the proof. Take $k=0$ for the elementary solution. Even the constant terms $(-1/4,1/4)$ leave infinitely many possibilities and do not force $f_{21}(x,y)=1/2+f_{12}(y,x)$. Adding that identity or requiring oddness about those constants selects the same unique analytic pair. We give only an implicit formula for that branch.

**Verification.** Lean 4.29.0 checks the printed system, the explicit solution, the classification in both directions, the counterexamples and the result about the two extra symmetries. The [verification guide](lean/README.md) lists the exact declarations and scope.

The [historical \$50 offer](https://drorbn.net/AcademicPensieve/Projects/w-Computations/nb/FiftyDollarsBounty.pdf#page=1) was for a first closed-form solution. The bounty has since expired. Priority remains unconfirmed. We claim no prize or solution to the later full V system.

## Lean replay

Lean 4.29.0 verifies the printed equations, the explicit solution, the stated real-analytic classification, and both symmetry conditions. [Lean statement and replay instructions](lean/README.md).

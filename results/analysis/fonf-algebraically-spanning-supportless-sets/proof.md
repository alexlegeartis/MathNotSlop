::: slopquestion
Fonf's concluding question, printed p. 1176, asks for a closed bounded convex subset $W$ of every incomplete separable normed space $M$ such that *each nonzero linear functional $f$ on $M$ with continuous restriction $f/W$ does not attain its supremum on the set $W$.* The functional is required to be nonzero on $M$, not necessarily nonzero on $W$.
:::

# The distinction from the known theorem

All spaces are real, all closed bounded convex sets in this note are nonempty, and $\operatorname{span}$ and $\operatorname{aff}$ denote algebraic hulls. A point $x$ of a convex set $C$ in a normed space is an ordinary support point if a nonzero norm-continuous linear functional attains its supremum on $C$ at $x$. Write $S(C)$ for the set of these points.

In the same paper [@fonf1994], Fonf proved that every incomplete separable normed space admits a closed bounded convex subset with dense *closed* linear span and no weakly supported points, where weak support requires the restriction of the functional to the subset to be both continuous and nonzero. His Corollary 2 obtains the stronger nonattainment property on a dense subspace by passing to the algebraic linear span of the constructed set. His final question instead asks for the nonattainment property on the *given* space itself, for every nonzero linear functional on that space. That formulation is false.

::: theorem
**Theorem 1**. *There exists a proper dense real algebraic hyperplane $M$ of the real Hilbert space $H=\ell^2$ such that every nonempty bounded relatively closed convex subset $W$ of $M$ admits a nonzero algebraic linear functional $f:M\to\mathbb R$ that is continuous on $W$ and attains its supremum on $W$. If $\operatorname{aff} W=M$, the functional may be taken norm-continuous on all of $M$. In particular, $M$ is an incomplete separable normed space refuting Fonf's final question.*
:::

# The support-span lemma

#### Lemma.

If $C\subset H$ is closed bounded convex and $\operatorname{span}(C-C)=H$, then $\operatorname{span} S(C)=H$.

::: proof
*Proof.* Reflexivity of $H$ and norm-closed convexity imply that $C$ is weakly compact. Consequently $D=C-C$ is weakly compact, hence norm-closed. It is also bounded, convex, symmetric about the origin, and contains zero.

Since $\operatorname{span}D=H$, symmetry and convexity give $$H=\bigcup_{n=1}^{\infty} nD .$$ Indeed, for $x=\sum_{i=1}^{m} a_i d_i$ with $d_i\in D$, any integer $n\geq\sum_i |a_i|$ gives $x/n\in D$ by expressing it as a convex combination of signed $d_i$ and zero. By the Baire category theorem, some closed set $nD$ has nonempty norm interior. Convexity and symmetry then imply that $D$ contains a norm neighborhood of zero.

Given $x\ne0$, its ray meets $\partial D$ at $tx$ for some $t>0$. By the supporting-hyperplane theorem there is $g\in H^*\setminus\{0\}$ with $g(tx)=\sup_D g$. Write $tx=a-b$ with $a,b\in C$, possible since $tx\in D$. Then $$g(a)-g(b)=\sup_Dg
=\sup_C g+\sup_C(-g).$$ The two summands on the left are individually bounded by the corresponding summands on the right, and all values are finite. Both inequalities are equalities. Thus $a,b\in S(C)$, witnessed by $g$ and $-g$, and $x=(a-b)/t\in\operatorname{span} S(C)$. This proves the lemma. ◻
:::

# The hyperplane

Let $\mathfrak c=2^{\aleph_0}$ be the continuum, considered as an initial ordinal when used as an indexing set. The Hamel dimension of $H$ over $\mathbb R$ is exactly $\mathfrak c$: its cardinality is $\mathfrak c$, and the vectors $(1,t,t^2,\ldots)$ for $0<t<1$ are linearly independent by finite Vandermonde determinants.

The separable metric space $H$ has a countable base, so it has at most $\mathfrak c$ closed subsets. Enumerate all nonempty closed bounded convex sets $C\subset H$ with $\operatorname{span}(C-C)=H$ as $(C_\alpha)_{\alpha<\kappa}$ for some cardinal $\kappa\leq\mathfrak c$. Let $L=c_{00}\subset H$ be the countably dimensional dense real subspace of finitely supported sequences, and fix $y\in H\setminus L$.

Use transfinite recursion to choose, for every $\alpha<\kappa$, $$x_\alpha\in S(C_\alpha)\setminus
\operatorname{span}\bigl(L\cup\{y\}\cup\{x_\beta:\beta<\alpha\}\bigr).$$ Such a choice is possible: the forbidden subspace has Hamel dimension at most$$\max(\aleph_0,|\alpha|)<\mathfrak c,$$ whereas the support set spans $H$ by the lemma. This uses dimension, not the cardinality of a real-linear span, and makes no assumption that $\mathfrak c$ is regular.

Put $$L'=\operatorname{span}\bigl(L\cup\{x_\alpha:\alpha<\kappa\}\bigr).$$ Then $y\notin L'$. Otherwise a finite representation of $y$ involving selected points would, by solving for the largest-index point with nonzero coefficient, contradict its defining exclusion; with no selected points it would give $y\in L$.

Extend a Hamel basis of $L'$ together with $y$ to a Hamel basis $\mathcal B$ of $H$, and define $M=\operatorname{span}(\mathcal B\setminus\{y\})$. This is an algebraic hyperplane, containing $L$ and every $x_\alpha$ but excluding $y$. It is dense and separable under the inherited Hilbert norm; since it is proper dense it is incomplete. Moreover, $$S(C)\cap M\ne\varnothing$$ for every nonempty closed bounded convex $C\subset H$ with $\operatorname{span}(C-C)=H$.

# Why no $W$ works

Let $W$ be any nonempty bounded relatively closed convex subset of $M$. If $\operatorname{aff}W\ne M$, fix $w_0\in W$ and choose a nonzero algebraic functional $f$ annihilating the proper linear subspace $\operatorname{span}(W-W)$ of $M$. Then $f$ is constant on $W$, so it is continuous there and attains its supremum. The exact question quantifies over functionals nonzero on $M$, which includes such a functional.

It remains to consider $\operatorname{aff} W=M$, equivalently $\operatorname{span}(W-W)=M$. Let $C=\overline W^{H}$. This is nonempty closed bounded convex in $H$, and relative closedness gives $C\cap M=W$.

If $C\subset M$, then $C=W$, and the weak compactness of $C$ gives an ordinary support point for any nonzero $g\in H^*$. Its restriction $f=g|_M$ is nonzero by density, norm-continuous, and attains its supremum on $W$.

Otherwise take $z\in C\setminus M$ and $w_0\in W$. The space $\operatorname{span}(C-C)$ contains $\operatorname{span}(W-W)=M$ and also $z-w_0\notin M$. Since $M$ has algebraic codimension one, $\operatorname{span}(C-C)=H$. Our selection guarantees a point $x\in S(C)\cap M\subset W$. A nonzero $g\in H^*$ supports $C$ there. Its restriction $f=g|_M$ is again nonzero by density, and $$f(x)=\sup_Cg=\sup_W f.$$ Thus every possible $W$ admits the forbidden functional, completing the proof.

# Relation to prior work

The distinction in the first section is necessary: this construction does not exclude weakly supportless sets with merely dense closed span, whose existence was proved by Fonf [@fonf1994]. Earlier work of Borwein and Tingley [@borweintingley1985] established several classes of incomplete spaces supporting the ordinary supportless-set property, and Fonf's 1993 paper [@fonf1993] characterized the existence of symmetric absorbing supportless subsets. The latter is a different condition; our counterexample allows every nonempty closed bounded convex set, without symmetry or absorption.

The exact final question, its quantifiers, and the preceding corollary were checked in the 1994 primary article. Targeted searches of the later literature and public problem/solution archives found no earlier exact answer to that final formulation; we do not claim an exhaustive absence of priority. The complete 1993 primary text was not accessible in that check, but its official abstract expressly states the symmetric absorbing condition. The proof here uses ordinary weak compactness, the Baire category theorem, Hahn--Banach separation, and the axiom of choice, not additional continuum hypotheses.

# AI Usage {#ai-usage .unnumbered}

The independent counterexample, mathematical derivation, exact-source check, priority screening and note were carried out by OpenAI Dot (Astra research agent). No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot agent independently checked the original concluding question, the support-span lemma and Baire absorption, the transfinite cardinal argument including singular continuum, density and incompleteness, and the affine-hull and closure cases. No human or formal kernel review is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].

# Waldschmidt's Sharp Abelian Density Conjecture (1998)

Alexey Kravatskiy  
Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)  
16 December 2026

**Abstract.** For a simple abelian variety of dimension $g$ over a real number field, a subgroup of rank $\ell>0$ has uniform Néron–Tate covering radius $H^{-\ell/(2g)+o(1)}$ on the real identity component. We also identify the real closure of any subgroup of $K$-rational points on an arbitrary abelian variety over $K\subset\mathbb{R}$: it consists of the connected components of its Zariski closure's real locus that meet the subgroup. The qualitative proof uses the December 2026 Period Orbit Bound as stated in its preprint; the rate also uses the integer Curve Period Subspace Theorem.

## The original questions

Fix a number field $K\subset\mathbb{R}$, an abelian variety $A/K$ of dimension $g>0$, and a symmetric ample Néron–Tate height $\widehat h$. Write $A(\mathbb{R})^0$ for its real identity component. For simple $A/K$, if $\ell=\operatorname{rank} A(K)$, counting points of height at most $h$ gives a lower bound of order $h^{-\ell/(2g)}$ for the radius needed to cover $A(\mathbb{R})^0$. The [1998 revision of Waldschmidt's 1994/95 course notes, Ch. V, Conjecture 1.1, p. 139](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/TPR.pdf#page=73) asks for this scale, up to arbitrarily small exponent loss, with a logarithmic Weil-height budget $\log H$ and radius $(\log H)^{-(\ell/2g)+\varepsilon}$. For a fixed symmetric ample embedding, the logarithmic Weil height and its associated Néron–Tate height differ by a bounded amount. We quote the 1999 journal formulation because it uses the canonical-height budget $\widehat h\le h$: it asks for a threshold $h_0$ for each $\varepsilon>0$, after which the radius $\widehat\eta_A(h)$ obeys the following bound.

> for any $h\ge h_0$, $\widehat\eta_A(h)\le h^{-(\ell/2g)+\varepsilon}$.
>
> [Waldschmidt (1999), Conjecture 1.1, p. 29](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BD04C48C612D4403464B09B1B259269B/S002776300000698Xa.pdf/density-measure-of-rational-points-on-abelian-varieties.pdf#page=3)

Mazur's 1992 question concerns which components can be filled in the real topology when rational points are Zariski dense [Mazur 1992](https://doi.org/10.1080/10586458.1992.10504244), [Mazur 1995](https://www.numdam.org/item/AST_1995__228__165_0.pdf#page=5). For abelian varieties, Prasad's 2002 preprint and 2004 publication ask about any subgroup $G\subseteq A(\mathbb{Q})$, without assuming simplicity or Zariski density. The question is whether its real closure

> contains $B(\mathbb{R})^0$ as a subgroup of finite index for a certain abelian subvariety $B$ defined over $\mathbb{Q}$.
>
> [Prasad (2002; published 2004), Conjecture 1, p. 699](https://www.math.iitb.ac.in/~dprasad/mazur.pdf#page=1)

## Statements

For a subgroup $\Gamma\subseteq A(K)$, define its radius at height $H$ by
$$
  r_\Gamma(H)=\sup_{x\in A(\mathbb{R})^0}
    \min_{\substack{P\in\Gamma\cap A(\mathbb{R})^0\\ \widehat h(P)\le H}}d(x,P),
$$

where $d$ is the distance of any smooth Riemannian metric on $A(\mathbb{R})^0$.

**Theorem 1 (Sharp covering exponent).** Let $K\subset\mathbb{R}$ be a number field and $A/K$ be $K$-simple of dimension $g>0$. For each subgroup $\Gamma\subseteq A(K)$ of rank $\ell>0$ and each $\varepsilon>0$, there are constants $c,C_\varepsilon>0$ such that, for all sufficiently large $H$,
$$
 cH^{-\ell/(2g)}\ \le\ r_\Gamma(H)\ \le\
       C_\varepsilon H^{-\ell/(2g)+\varepsilon}.
$$
In particular the exponent is sharp. This gives Waldschmidt's stated estimate by taking $\Gamma=A(K)$, using $\varepsilon/2$, and absorbing the constant.

**Theorem 2 (Real closure).** Let $K\subset\mathbb{R}$ be a number field, $A/K$ an abelian variety, and $\Gamma\subseteq A(K)$ any subgroup. Let $Z$ be its algebraic Zariski closure. Then the real closure of $\Gamma$ is the union of precisely those connected components of $Z(\mathbb{R})$ that meet $\Gamma$. In particular it contains $Z^\circ(\mathbb{R})^0$ with finite index, where $Z^\circ$ is the algebraic identity component.

If $A(K)$ has rank zero, the upper estimate in Waldschmidt's literal inequality is immediate because the identity alone gives a bounded radius. Theorem 1 requires $K$-simplicity, not simplicity after algebraic extension. It gives the exponent, without an asymptotic constant or a computable threshold. Theorem 2 concerns abelian varieties with a chosen real embedding; it makes no claim about general varieties or $p$-adic closures.

Theorem 2 uses the Period Orbit Bound [Period Orbit Bound, Theorem 7.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3205-L3224). Theorem 1 uses it and the integer Curve Period Subspace Theorem [integer Curve Period Subspace Theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L170-L187). The former is a manuscript input. The latter's exact integer statement has a separate Lean replay [Sutherland's replay](https://math.mit.edu/~drew/leopoldt/#curveperiodsubspace); that replay does not verify the orbit bound or either deduction in this note.

## Ordinary abelian logarithms over pure periods
**Lemma 1.** Let $X/F$ be an abelian variety over a number field and let $P\in X(F)$ generate a Zariski-dense cyclic subgroup. In an algebraic tangent basis, the coordinates of any logarithm $\log_X P$ are algebraically independent over the field generated over $\overline{\mathbb{Q}}$ by the full pure period matrices of $X$ and of any fixed finite list of auxiliary abelian varieties over $\overline{\mathbb{Q}}$.

**Proof.** The claim is vacuous for $X=0$; otherwise $P\ne0$. Enlarge $F$ to define the data. In the $2$-adic realization the dual of $H^1(X,\{0,P\})$ is an extension
$$
 0\longrightarrow V_2(X)\longrightarrow E\longrightarrow\mathbb{Q}_2\longrightarrow0,
$$

where $V_2(X)$ is the rational Tate module. Its class is the Kummer class of $P$, up to path orientation: the relative path lift modulo $2^j$ determines a point of the fibre of $[2^j]$ over $P$, and the Galois displacements of compatible lifts are the division-point cocycle. This is the $1$-motive $[\mathbb{Z}\to X]$ realization [Jossen, §1.4 and Propositions 6.4–6.5](https://arxiv.org/abs/1107.5259v2).

Take the Zariski closure $G$ of the Galois image on $E$ and the auxiliary pure $H_1$ blocks. Pass to a finite extension so that $G$ is connected. Let $G_{\mathrm{pure}}$ be its image on $V=V_2(X)$ and the auxiliary blocks. It is reductive by Faltings's semisimplicity theorem [Faltings](https://doi.org/10.1007/BF01388432). The kernel $U$ of $G\to G_{\mathrm{pure}}$ is an additive subspace of $V$ that translates a lift of the relative generator and is stable under $G_{\mathrm{pure}}$.

If $U\ne V$, choose a nonzero equivariant projector $f$ on $V$ that kills $U$. By Faltings's isogeny theorem, $f\in\operatorname{End}_F(X)\otimes\mathbb{Q}_2$. In a linear splitting of $E$, replace the extension cocycle $c(g)$ by $f(c(g))$. It vanishes on $U$ and gives a representation of $G_{\mathrm{pure}}$, so the new extension splits in characteristic zero. Therefore $f_*\kappa(P)=0$. The Kummer sequences and finite generation give a Galois-cohomology injection
$$
   X(F)\otimes_{\mathbb{Z}}\mathbb{Q}_2\ \hookrightarrow\ H^1(F,V);
$$
it follows by taking inverse limits of $X(F)/2^j X(F)\hookrightarrow H^1(F,X[2^j])$ and passing to $\mathbb{Q}_2$. But evaluation at $P$ gives an injection
$$
    \operatorname{End}_F(X)\otimes_{\mathbb{Z}}\mathbb{Q}\ \hookrightarrow\ X(F)\otimes_{\mathbb{Z}}\mathbb{Q} .
$$
Indeed, clearing denominators, an endomorphism sending $P$ to torsion kills some finite-index subgroup of its cyclic group and thus vanishes: a finite-index subgroup is still Zariski dense in the connected $X$. Tensoring this evaluation injection with $\mathbb{Q}_2$ contradicts $f(P)=0$. We conclude that $U=V$.

We apply the Period Orbit Bound to $H^1(X,\{0,P\})$ together with the auxiliary $H^1$'s. In dimension one, $\{0,P\}$ is a smooth disconnected divisor. In higher dimension, blow up the two points and take the union of the exceptional divisors. Pullback identifies relative $H^1$ in Betti, de Rham and étale realizations: absolute $H^1$ is unchanged, and the two boundary components have $H^0$ of rank two in total and $H^1=0$. These are the smooth-divisor pairs and finite direct sums allowed in [Period Orbit Bound, §8.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3205-L3224). At the number-field point the theorem applies to their compatible presentations, with transversality automatic in dimension zero [Period Orbit Bound, the number-field-point setup](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3205-L3224).

In the Betti marking the translation subspace is rational: it is
$\operatorname{Hom}_{\mathbb{Q}}(\widetilde H_0(\{0,P\},\mathbb{Q}),H_1(X,\mathbb{Q}))$
in homological coordinates. Its $\mathbb{Q}_2$-form lies in the connected Galois group by the preceding calculation. The $\mathbb{Q}$-descent in the orbit theorem therefore contains this whole rational subgroup, and so its complex points. In the dual cohomological action on the inverse comparison this shifts the relative path row by arbitrary complex linear combinations of absolute cycle rows. It fixes the pure blocks, whose entries for $X$ are available by lifting absolute algebraic de Rham classes and evaluating on absolute cycles.

Choose the relative de Rham classes given by invariant one-forms with zero boundary data. The relative path evaluations are the ordinary logarithm coordinates; the cycle rows against these forms span $\mathbb{C}^{\dim X}$, by the absolute comparison isomorphism. Any polynomial relation in the logarithm coordinates over the pure period field can be cleared of denominators nonzero at the fixed pure blocks and treated as a polynomial in the inverse comparison entries. The Period Orbit Bound makes it vanish after all these path shifts. The pure blocks remain fixed, and the shifts fill the entire coordinate space. The specialized relation was a nonzero polynomial, a contradiction.
∎

For the rate, the ordinary logarithms and periods of invariant one-forms belong to the curve-period field in [integer Curve Period Subspace Theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L170-L187). Take a smooth sufficiently ample complete-intersection curve through the algebraic endpoints. Bertini with prescribed first jets gives smoothness there, and the Lefschetz hyperplane theorem makes its integral $H_1$ surject onto $H_1(X,\mathbb{Z})$; in dimension one use $X$ itself. One path on the curve and its periods therefore account for every path value on $X$. Remove finitely many other algebraic points to obtain a smooth affine curve, retaining the needed paths and cycles. On this affine curve a regular one-form is a finite sum of $f\,dg$, so each value is a length-one integral with algebraic endpoints in the exact field definition. That field is closed under the matrix operations used below.

## Proof of the real closure theorem
**Proof of Theorem 2.** Let $B=Z^\circ$. The closure $Z$ is an algebraic subgroup defined over $K$; its identity component $B$ is an abelian subvariety. If $B=0$, the subgroup is finite and the claim is immediate. Otherwise choose a torsion-free finite-index subgroup $\Gamma_0$ of $\Gamma$ contained in $B(\mathbb{R})^0$, using Mordell–Weil and the finite algebraic and real component groups. Its Zariski closure is still $B$: finitely many translates of the closure cover $Z$, so a proper lower-dimensional subgroup of $B$ would be insufficient.

For generators $P_1,\ldots,P_m$ of $\Gamma_0$, let $X$ be the identity component of the algebraic cyclic closure of their tuple in $B^m$; it is defined over $K$. Multiply the tuple by a common nonzero integer to place it in $X(\mathbb{R})^0$. This changes $\Gamma_0$ only by finite index, and the scaled tuple generates a Zariski-dense cyclic subgroup of $X$. Keep the same notation for its coordinates and take a real logarithm $z\in\operatorname{Lie}(X)(\mathbb{R})$ of the tuple. Write $\pi_j:X\to B$ for the coordinate projections. Their images sum to $B$, since the sum contains the $P_j$ and hence the Zariski-dense subgroup they generate.

If the real closure of $\Gamma_0$ were proper in the compact torus $B(\mathbb{R})^0$, a nontrivial torus character would annihilate it. Let $\Omega_B$ be a real period basis matrix for $B$, in an algebraic tangent basis. With $b=\dim B$, such a character is represented by $a\in\mathbb{Z}^b\setminus\{0\}$, and
$$
             a^\top\Omega_B^{-1}d\pi_j(z)\in\mathbb{Z}
             \qquad (1\le j\le m).
$$
The coefficients of each linear form belong to the field of pure periods of $X,B$. Lemma 1 forces every row $a^\top\Omega_B^{-1}d\pi_j$ to vanish. The images of the differentials span $\operatorname{Lie}(B)$, a contradiction. Thus $\Gamma_0$ is dense in $B(\mathbb{R})^0$. Translate by representatives from $\Gamma$ in each connected component of $Z(\mathbb{R})$ that it meets. The components are finitely many closed cosets of $B(\mathbb{R})^0$, proving precisely the stated conclusion.
∎
In particular, the 1995 question of Mazur [Mazur 1995, §2, p. 169](https://www.numdam.org/item/AST_1995__228__165_0.pdf#page=5) about the cyclic closure of the specified Gross–Rohrlich point has an affirmative answer: his hypotheses make the Jacobian simple over $\mathbb{Q}$ and the point nontorsion, so its cyclic Zariski closure has full identity component.

## Proof of the sharp covering exponent
We first isolate two linear-algebra and approximation steps.
**Lemma 2.** Let $L(Y)$ be a rectangular matrix of rational homogeneous linear forms. If $a^\top L(Y)b\not\equiv 0$ for all nonzero rational $a,b$ of the appropriate sizes, then $L(Y)$ has maximal possible rank over $\mathbb{Q}(Y)$. Adding a constant matrix preserves that rank.

**Proof.** If the maximum rank $r$ were too small, choose a rational $Y_0$ attaining it and change rational bases to make its nonzero block $I_r$ in the upper-left corner. The coefficient of $t$ of each bordered $(r+1)$-minor of $L(Y_0+tY)$ is the corresponding entry of the lower-right block of $L(Y)$. All these minors vanish identically, giving a forbidden pair $a,b$. The rank-zero case is immediate. For the last assertion, a nonzero maximal minor of the homogeneous matrix is the top-degree part of the corresponding affine minor.
∎
**Lemma 3.** Let $L\in\mathbb{R}^{g\times\ell}$ have entries in the curve-period field, with $g,\ell>0$, and let $M=[I_g\mid L]$. Suppose $M$ has rank $\min(g,\dim U)$ on every rational subspace $U\subseteq\mathbb{Q}^{g+\ell}$, after scalar extension to $\mathbb{R}$. For every $\eta>0$, all sufficiently large $T$, and every $\xi\in\mathbb{R}^g$, there are $m\in\mathbb{Z}^\ell,n\in\mathbb{Z}^g$ with
$$
    \lVert m\rVert_\infty\le T,\qquad \lVert \xi-Lm-n\rVert_\infty\ll_\eta T^{-\ell/g+\eta}.
$$

**Proof.** Let $W=\{(q,L^\top q):q\in\mathbb{R}^g\}$, the row space of $M$. For a rational $d$-plane $V$, take its rational orthogonal complement to compute
$$
 t=\dim_\mathbb{R}(W\cap V_\mathbb{R})
   =g-\operatorname{rank}(M|_{V^\perp})=\max(0,d-\ell).
$$
In particular $W\cap\mathbb{Q}^{g+\ell}=0$. For $x=(q,p)\in V\cap\mathbb{Z}^{g+\ell}$ put $B_x=\lVert x\rVert_\infty$ and $\Delta(x)=\lVert L^\top q-p\rVert_\infty$. Among the residual forms choose $d-t$ independent restrictions to $V$ and complete them to a basis of forms with $t$ coordinate forms. Their absolute product is $O_V(B_x^t\Delta(x)^{d-t})$. If $x\ne0$ and $\Delta(x)<B_x^{-g/\ell-\alpha}$ for a fixed $\alpha>0$, this is a negative power of $B_x$ up to a constant, because
$$
      t-(d-t)(g/\ell+\alpha)<0.
$$
If $d\le\ell$, then $t=0$; otherwise the exponent is $d-(g+\ell)-\alpha\ell<0$. For $d\ge2$, choose integral coordinates in a lattice basis of $V\cap\mathbb{Z}^{g+\ell}$ and apply the integer Curve Period Subspace Theorem with no finite places. The independent forms still have coefficients in the curve-period field. Fixed constants in the product and norm comparison are absorbed in a smaller positive saving. Outside bounded $B_x$, all these vectors lie in finitely many proper rational subspaces of $V$. Recurse there with the same rank identity. On a rational line generated by a primitive $x_0$, $\Delta(kx_0)=|k|\Delta(x_0)>0$ for $k\ne0$, and there are only finitely many violations. Starting with the full space proves finiteness of all violations.

For $q\ne0$ take $p$ closest to $L^\top q$; then $\lVert (q,p)\rVert_\infty\asymp\lVert q\rVert_\infty$, and exact equality to zero of the residual is impossible. Including the finite exceptions in the implicit constant therefore gives
$$
        \operatorname{dist}(L^\top q,\mathbb{Z}^\ell)\gg_\alpha \lVert q\rVert_\infty^{-g/\ell-\alpha}.
$$
Apply Waldschmidt's transference lemma [Waldschmidt 1999, Lemma 2.2, pp. 31–32](https://doi.org/10.1017/S002776300000698X) with period lattice $\mathbb{Z}^g$, generators the columns of $L$, and $F(S)=S^{g/\ell+\alpha}$. Its inverse has exponent $1/(g/\ell+\alpha)$; take $\alpha$ small enough for the desired $\eta$.
∎

**Proof of Theorem 1.** For the upper estimate, pass to a torsion-free finite-index subgroup of $\Gamma\cap A(\mathbb{R})^0$ of rank $\ell$ and take its integral basis $Q_1,\ldots,Q_\ell$. Put $D=\operatorname{End}_K(A)\otimes_{\mathbb{Z}}\mathbb{Q}$, a division algebra because $A$ is simple over $K$. Select actual points $P_1,\ldots,P_q$ from this subgroup whose classes give a $D$-basis of the $D$-span of the subgroup in $A(K)\otimes_{\mathbb{Z}}\mathbb{Q}$. The tuple of $P_i$ is Zariski-generating in $A^q$. Otherwise the identity component $X$ of its algebraic cyclic closure is a proper $K$-abelian subvariety of $A^q$. By complete reducibility over $K$ and $K$-simplicity, there is a nonzero $K$-homomorphism $A^q/X\to A$ up to isogeny. It would give a nonzero $D$-linear relation between the $P_i$ modulo torsion, since their tuple is torsion on $A^q/X$.

Let $\Omega$ be a basis matrix of the real period lattice of $A$. In the normalized coordinates the action of $\phi\in D$ is a rational matrix $T_\phi$: integral endomorphisms preserve the period lattice and one clears denominators for rational endomorphisms. For $\phi\ne0$, $T_\phi$ is invertible. With $Y_i=\Omega^{-1}\log_A P_i$, the real logarithms of the $Q_j$ have normalized columns
$$
            L_j=v_j+\sum_i T_{\phi_{ij}}Y_i,\qquad v_j\in\mathbb{Q}^g.
$$
This follows by clearing the denominators in the $D$-linear expressions for $Q_j$, killing the torsion in the resulting group relation, and comparing logarithm lifts modulo periods. Lemma 1 for $A^q$, with $A$ as an auxiliary pure variety, makes all coordinates of all $Y_i$ algebraically independent, including after the invertible normalization by pure periods.

For a nonzero rational right vector $b=(b_j)_{1\le j\le\ell}$, some $\sum_j b_j\phi_{ij}\ne0$ by independence of the $Q_j$ modulo torsion. Its rational matrix is invertible, so no nonzero rational left row can kill all variable coefficients of $\sum_j b_j L_j$. This is the pencil condition in Lemma 2. To check any rational column subspace $U$ for $M=[I_g\mid L]$, first split off $U\cap(\mathbb{Q}^g\oplus 0)$, which maps by the identity block to an independent rational subspace of dimension $p$. Modulo this image choose a rational basis of the remaining columns; their projections to the last $\ell$ coordinates are independent. Every nonzero rational combination still gives a nonzero $b$, and a nonzero row on the target quotient lifts to a nonzero rational row. The pencil condition persists, so the quotient matrix has rank $\min(g-p,\dim U-p)$. Evaluating at the independent $Y_i$ preserves the nonzero minor, even with the affine constants. Thus the rank on $U$ is $\min(g,\dim U)$.

The entries of $L$ lie in the curve-period field by the curve argument. Lemma 3 now gives the uniform approximation in real period coordinates with $\lVert m\rVert_\infty\le T$. The period columns vanish on the torus, and $\sum_j m_jQ_j$ has canonical height $O(T^2)$ by quadraticity. Set $T\asymp\sqrt H$ with a sufficiently small fixed proportionality constant and choose the approximation exponent slack to give the stated upper bound. The normalized flat metric and the smooth metric are comparable on the compact real torus. For the lower bound, the positive-definite quadratic height on the free lattice and a finite torsion factor give $O(H^{\ell/2})$ allowed approximants in $\Gamma$. A ball of small radius $r$ has volume $O(r^g)$; covering the torus consequently requires $r\gg H^{-\ell/(2g)}$.
∎

## Related Work
Waldschmidt [Waldschmidt 1999, pp. 27–29 and Lemmas 2.2, 5.1](https://doi.org/10.1017/S002776300000698X) obtained the lower exponent by counting and reduced the upper bound to simultaneous approximation. His earlier text [Waldschmidt's course notes, Ch. V, pp. 138–141](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/TPR.pdf#page=73) also gives the counting scale and weaker upper estimates; the notation there uses a logarithmic height bound $\log H$. Fishman, Lambert, Merrill and Simmons [Fishman–Lambert–Merrill–Simmons, Theorems 1.5 and 3.1](https://arxiv.org/abs/2506.19060v1) give the equivalent condition that the normalized logarithm matrix is not very well approximable, and prove a pointwise infinitely-many-approximants theorem for rank-one elliptic curves. That pointwise theorem does not give the uniform bound for each height budget in Theorem 1. We use the existing transference argument and prove the required approximation property of the matrix.

For closure, Prasad [Prasad 2002/2004](https://arxiv.org/abs/math/0204359v1) explicitly formulates the subgroup version and later [Prasad 2025/2026, Conjecture 3, §8](https://doi.org/10.1007/s12044-026-00864-7) restates the case of a single nontorsion point on a simple $A/\mathbb{Q}$. Theorem 2 identifies the abelian subvariety in his question as $Z^\circ$. Ganz [Ganz, §4.3, §12 and Theorem 14.4](https://hexagonmath.org/2612.01545v1) studies $p$-adic closure dimensions, simultaneous real and finite conditions for multiplicative data, and local *Zariski* closures for subvarieties of abelian varieties. Those conclusions do not identify the real topological closure in Theorem 2.

Goel [Goel, Proposition 2.2, pp. 7–8](https://hexagonmath.org/pdf/2612.01642v1#page=7) gives a stronger algebraic-endpoint logarithm independence result using the Period Orbit Bound and the $1$-motive Mumford–Tate input. His Proposition 2.2 already covers the log independence used here: take the ambient abelian variety to be the product of $X$ with the auxiliary pure varieties, take the relative summand $X$, and omit the toric endpoints. Lemma 1 provides a direct Faltings–Kummer argument for this ordinary-logarithm case, without the full Mumford–Tate theorem. The contribution of this note is the two real-density deductions. This comparison makes no claim of priority for logarithm independence or the deductions.

## AI Usage
OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed and wrote the mathematical argument.
## AI Reviewers
An independent OpenAI Dot arithmetic reviewer checked the deductions and their stated dependencies. This note does not claim a Lean proof of either result or a kernel check of the manuscript Period Orbit Bound. Sutherland's public replay concerns the integer Subspace Theorem input.

## References

- B. Mazur, [*The Topology of Rational Points*](https://doi.org/10.1080/10586458.1992.10504244), Experimental Mathematics **1** (1992), 35–45.
- B. Mazur, [*Speculations about the Topology of Rational Points: An Up-date*, §2](https://www.numdam.org/item/AST_1995__228__165_0.pdf#page=5), Astérisque **228** (1995), 165–181.
- M. Waldschmidt, [*Topologie des points rationnels*, Ch. V, Conjecture 1.1, p. 139](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/TPR.pdf#page=73), [course 1994/95, revision 25 February 1998](https://webusers.imj-prg.fr/~michel.waldschmidt/TPR.html).
- M. Waldschmidt, [*Density measure of rational points on Abelian varieties*](https://doi.org/10.1017/S002776300000698X), Nagoya Math. J. **155** (1999), 27–53.
- D. Prasad, *An analogue of a conjecture of Mazur: a question in Diophantine approximation on tori*, Johns Hopkins University Press (2004), 699–709. [2002 preprint](https://arxiv.org/abs/math/0204359v1) and [Conjecture 1, p. 699](https://www.math.iitb.ac.in/~dprasad/mazur.pdf#page=1).
- D. Prasad, [*Some questions on diophantine approximation, real and p-adics*](https://doi.org/10.1007/s12044-026-00864-7), Proc. Indian Acad. Sci. Math. Sci. **136** (2026), Art. 8; [2025 preprint, §8, Conjecture 3](https://arxiv.org/pdf/2505.15744v1#page=8).
- L. Fishman, D. Lambert, K. Merrill and D. Simmons, [*Diophantine approximation on abelian varieties; a conjecture of M. Waldschmidt*](https://arxiv.org/abs/2506.19060v1), arXiv:2506.19060v1 (23 June 2025).
- G. Faltings, [*Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://doi.org/10.1007/BF01388432), Invent. Math. **73** (1983), 349–366.
- P. Jossen, [*On the Mumford–Tate conjecture for 1-motives*](https://arxiv.org/abs/1107.5259v2), Invent. Math. **195** (2014), 393–439, §1.4 and Propositions 6.4–6.5.
- OpenAI, *Monodromy and algebraic relations among periods*, December 2026, pinned revision 0a7d702ba75d: [Theorem 7.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3205-L3224), [§8.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3367-L3391), [number-field-point setup](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2582-L2596).
- OpenAI, *Curve Period Subspace Theorem*, pinned revision 0a7d702ba75d: [integer statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L170-L187) and [field definition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L15-L36).
- A. Sutherland, [*CurvePeriodSubspace verification report*](https://math.mit.edu/~drew/leopoldt/#curveperiodsubspace), 14 December 2026.
- D. Goel, [*Abelian Lindemann-Weierstrass, Elliptic Four Exponentials, and Split Semi-Abelian Schanuel Are True*](https://hexagonmath.org/pdf/2612.01642v1#page=7), Hexagon 2612.01642v1 (December 2026), Proposition 2.2, pp. 7–8.
- D. Ganz, [*Computing bounds for p-adic closures of rational points*](https://hexagonmath.org/2612.01545v1), Hexagon 2612.01545v1 (December 2026).

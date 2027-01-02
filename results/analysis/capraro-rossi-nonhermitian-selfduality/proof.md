# A complex self-duality that cannot be made Hermitian (2009)

Part of [SLOP](https://mathnotslop.github.io/). Note 1948. Alexey Kravatskiy. First published 27 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

## Abstract

We prove that a two-dimensional complex Banach space can admit a conjugate-linear surjective isometry to its dual with strictly positive real diagonal part while its norm is not induced by an inner product. Moreover no surjective isometry to its dual has Hermitian symmetry. This answers the two alternatives concerning condition (1) of Capraro and Rossi (2009): dropping it or obtaining it by an onto isometry.

Capraro and Rossi [1] prove in Theorem 6 of their October 2009 preprint that a surjective isometric dual identification gives a Hilbert norm if (1) it is Hermitian and (2) its diagonal is nonzero away from zero. In [v1, pp. 6–7](https://arxiv.org/pdf/0907.1813v1#page=6), dated 10 July 2009, and [v3, p. 8](https://arxiv.org/pdf/0907.1813v3#page=8), dated 5 October 2009, they ask whether condition (1) can be dropped or obtained by composing with an onto linear norm isometry. The shortened journal version (2011) retains the theorem as Theorem 4 but omits the question. We give a counterexample to both alternatives concerning (1), retaining (2); the real part of the diagonal is strictly positive, not necessarily the diagonal value itself. We use the complex-linear convention for elements of the dual. The Birkhoff–James hypothesis in their separate Theorem 2 is not at issue.

**Theorem 1.** There is a two-dimensional complex Banach space $X$ whose norm is not induced by an inner product, together with a conjugate-linear surjective isometry $\Phi:X\to X^*$ satisfying $\operatorname{Re}\Phi(x)(x)>0$ for every nonzero $x$. Nevertheless no surjective isometry $\Psi:X\to X^*$ satisfies $\Psi(x)(y)=\overline{\Psi(y)(x)}$ for all $x,y$.

**Proof.** Work in normalized coordinates on $V=\mathbb C^2$, writing $e_1,e_2$ for the coordinate vectors. Let
\[
\begin{gathered}
M=\begin{pmatrix}1&-1\\1&1\end{pmatrix},\qquad b(x,y)=(Mx)^*y,\\
J(x_1,x_2)=(-x_2,x_1),\quad Cx=\bar x,\quad D(x_1,x_2)=(x_1,-x_2).
\end{gathered}
\]
We call a set stable if it is closed under multiplication by every complex scalar of modulus at most one, as well as under $J$ and $C$. In particular stability gives circular symmetry. Say that a set obeys the pairing constraint if $|b(x,y)|\le1$ for every ordered pair of its elements. The identities
\[
\begin{split}
 b(Jx,y)&=-b(x,Jy),\qquad b(Cx,y)=\overline{b(x,Cy)},\\
 b(y,x)&=-\overline{b(Jx,y)},\\
 \operatorname{Re} b(x,x)&=|x_1|^2+|x_2|^2=:q_0(x),\\
 \operatorname{Im} b(x,x)&=2\operatorname{Im}(\overline{x_1}x_2)
\end{split}
\]
follow by multiplication. Furthermore $b(x,Jx)=\overline{b(x,x)}$, and $b(x,Cx)=b(x,JCx)=\overline{x_1^2+x_2^2}$, whose modulus is at most $q_0(x)\le |b(x,x)|$.

For each $v$, put $O(v)=\{cv,cJv,cCv,cJCv:|c|\le1\}$. Since $J^2=-I$, $C^2=I$ and $JC=CJ$, it is stable. If $|b(v,y)|\le q$ on a stable set $A$, the first two identities and homogeneity give $|b(a,y)|\le q$ on $O(v)\times A$. Taking $A=O(v)$ and using the relative self-pair identities shows that $|b(a,y)|\le |b(v,v)|$ on the whole orbit squared. If $|b(v,y)|\le1$ on $K$, stable, then the swap identity gives also $|b(y,a)|\le1$ whenever $y\in K,a\in O(v)$.

### The seed and polarity completion

Choose the rational complex vectors
\[
z=(6+2i,3i)/8,\qquad w=(-2-2i,-4+5i)/8.
\]
Let $A_0$ be the union of $O(e_1),O(e_2),O(z),O(w)$. To verify the pairing constraint, the orbit observations reduce it to one seed $a$ against each of the four core vectors $v,Jv,Cv,JCv$ of each seed $v$. The following table gives, for each of the four possible seeds $a$ and $v$, the maximum of $4096|b(a,u)|^2$ over $u=v,Jv,Cv,JCv$:
\[
\begin{array}{c|rrrr}
 &e_1&e_2&z&w\\\hline
e_1&4096&4096&3904&3392\\
e_2&4096&4096&3904&3392\\
z&3904&3904&3697&3969\\
w&3392&3392&3969&3697
\end{array}
\]
Indeed $b(a,v)=\overline{a_1-a_2}v_1+\overline{a_1+a_2}v_2$. The entries follow from this formula by Gaussian-integer arithmetic; all are at most $4096$. In contrast,
\[
 b(z,Dw)=\frac{-11-64i}{64},\qquad |b(z,Dw)|^2=\frac{4217}{4096}>1.
\]
Consequently any set containing the seed and obeying the pairing constraint excludes $Dw$, so cannot be $D$-invariant.

The closed convex hull $H(A)=\overline{\operatorname{conv}_{\mathbb R}(A)}$ of a stable set is stable, since the maps involved are continuous and real-linear. If $A$ obeys the pairing constraint, so does $H(A)$: for fixed $x$, the sets of $y$ satisfying $|b(x,y)|\le1$ are closed and convex, and likewise after interchanging variables. Apply these two facts successively.

Consider all closed convex stable sets containing $A_0$ and obeying the pairing constraint. They exist by taking $H(A_0)$. For every nonempty chain, its union is stable and obeys the pairing constraint by nestedness. The closed convex hull of that union is an upper bound in the same class. Zorn's lemma gives a maximal member $K$. It contains $e_1,e_2,z,w$ and not $Dw$. It is compact: from $q_0(x)\le |b(x,x)|\le1$ on $K$, it is bounded, and it is closed.

We claim
\[
 x\in K\quad\Longleftrightarrow\quad |b(x,y)|\le1\quad\text{for all }y\in K.
\tag{1}
\]
Only the reverse implication needs proof. Suppose the right side holds, and put $q=|b(x,x)|$. If $q\le1$, the orbit inequalities above show that $K\cup O(x)$ is stable and obeys the pairing constraint in all four cases (old-old, old-new, new-old, new-new). Its closed convex hull is admissible and contains $K$, whence maximality gives $x\in K$. If $q>1$, let $x'=x/\sqrt q$. This point still satisfies the right side of (1), and its self pairing has modulus one, so the first case puts $x'\in K$. Then $|b(x,x')|=\sqrt q>1$, a contradiction. This proves (1).

### The norm and the dual identification

Put
\[
 n(x)=\max_{y\in K}|b(x,y)|.
\]
Compactness makes the maximum attained. It is nonnegative, satisfies $n(cx)=|c|n(x)$ and the triangle inequality by the corresponding properties of the absolute value. If $n(x)=0$, testing against $e_1,e_2$ gives $x_1-x_2=x_1+x_2=0$, so $x=0$. Thus $n$ is a complex vector-space norm, and (1) identifies its closed unit ball with $K$. With this norm $X=V$ is Banach by finite-dimensional completeness.

For $y\ne0$, $y/n(y)\in K$, giving $|b(x,y)|\le n(x)n(y)$; the zero case is immediate. Therefore $\Phi(x)=b(x,\cdot)$ is a continuous linear functional on $X$, and the attaining point in the defining maximum gives exactly $\|\Phi(x)\|=n(x)$. The form is conjugate linear in the first variable, so $\Phi$ is conjugate-linear and an isometry. It is onto: for a complex-linear functional $L$ with $a=L(e_1),b_0=L(e_2)$, take $x=((\bar a+\bar b_0)/2,(\bar b_0-\bar a)/2)$. The two coefficients in $\Phi(x)$ are then $a,b_0$. Moreover $\operatorname{Re}\Phi(x)(x)=q_0(x)>0$ for $x\ne0$.

Since $e_1,e_2\in K$ and $|b(e_i,e_i)|=1$, $n(e_i)=1$. Testing $e_1+e_2$ against $e_2$, and $e_1-e_2$ against $e_1$, gives $n(e_1+e_2)\ge2$ and $n(e_1-e_2)\ge2$; the triangle inequality gives equality. The left side of the parallelogram identity equals $8$, while the right side equals $4$. Hence this norm is not induced by an inner product.

### Why no Hermitian isometry exists

For any $x\in K$ with $q_0(x)=1$, tests against both axes give
\[
 |x_1-x_2|^2\le1,\qquad |x_1+x_2|^2\le1.
\]
They imply $\operatorname{Re}(\bar x_1x_2)=0$. The self-pair identity and $|b(x,x)|\le1$ imply $\operatorname{Im}(\bar x_1x_2)=0$. Thus one coordinate is zero. Conversely the unit circles on the axes are contained in $K$ by stability.

Let $T$ be any complex-linear onto $n$-isometry, and write $S=T^{-1}$. The columns of both $T$ and $S$ lie in $K$, because $T(K)=S(K)=K$. They each have Euclidean squared norm at most one. For complex numbers $u,v$ we have $2\operatorname{Re}(uv)\le |u|^2+|v|^2$, by the nonnegativity of $|u-\bar v|^2$. From $ST=I$,
\[
4=2\operatorname{Re}\operatorname{tr}(ST)
\le\sum_{i,j=1}^2 |T_{ij}|^2+\sum_{i,j=1}^2 |S_{ij}|^2\le4.
\]
All four column norm bounds are therefore equalities. In particular both columns of $T$ belong to the coordinate-axis circles just identified. Invertibility forces different axes, so $T$ is monomial: either $T(x_1,x_2)=(\alpha x_1,\beta x_2)$ or $T(x_1,x_2)=(\beta x_2,\alpha x_1)$ with $|\alpha|=|\beta|=1$.

If $b(Tx,y)=\overline{b(Ty,x)}$ for all $x,y$, substitute $x=y=e_1$ and then $x=e_1,y=e_2$. In the diagonal case these yield $\bar\alpha=\alpha$ and $\beta=-\alpha$, so $T=\pm D$. In the antidiagonal case they yield $\bar\alpha=\alpha$ and $\beta=\alpha$, so $T=\pm JD$. None can preserve $K$: $w\in K$, while $Dw\notin K$; both $J$ and $-I$ preserve $K$ in both directions. Thus no such $T$ gives Hermitian symmetry.

Finally suppose $\Psi:X\to X^*$ were a surjective isometry with Hermitian symmetry, without even assuming linearity. Symmetry and linearity of the functionals $\Psi(y)$ imply
\[
\Psi(x+x')(y)=\Psi(x)(y)+\Psi(x')(y),\quad
\Psi(cx)(y)=\bar c\Psi(x)(y).
\]
So $\Psi$ is conjugate-linear (in particular $\Psi(0)=0$). The composition $T=\Phi^{-1}\Psi$ is a complex-linear bijective isometry of $X$, and $b(Tx,y)=\Psi(x)(y)$ would be Hermitian, impossible by the preceding calculation. Thus neither composing $\Phi$ in its domain with an onto linear norm isometry nor precomposing its functionals with such an isometry can make it Hermitian: both operations preserve surjectivity and isometry. This proves the theorem and excludes the suggested normalization. $\square$

## Related work

Ordinary non-Hilbert isometric self-duality was already known, for example the direct sum in Capraro and Rossi [1], v3 Remark 3, p. 3. The real three-dimensional example of Sztencel and Zaremba [3] recalled by them on p. 8 instead has a vanishing diagonal at a nonzero vector and is cited against removal of condition (2). Drivaliaris and Yannakakis [2, Proposition 4.4] characterize the existence of an equivalent Hilbert norm on a real Banach space under a positive isomorphism to the dual and an additional accretivity hypothesis. This does not force the given norm to be Hilbertian. Our example retains nonvanishing and even strict positivity of the real diagonal part in the given norm and excludes Hermitian normalization; it does not address dropping condition (2). No historical priority claim is made.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/65f648a669bfa7dc3b408e3b8cb985a945e4c73f/results/analysis/capraro-rossi-nonhermitian-selfduality/lean) verifies the pairing and stability identities, the finite rational seed inequalities, the polarity completion by Zorn’s lemma, the actual normed complex vector space with continuous-linear dual, surjectivity and norm preservation, strict positivity of the real diagonal part, failure of the parallelogram law, and nonexistence of any Hermitian surjective isometry. The seed table reports maxima computed by the displayed Gaussian-integer formula; The Lean formalization verifies the requisite inequalities, rather than every displayed maximum equality. The final theorem uses the given norm, has complex dimension two, and has no external theorem parameters (grade A). All 12 accepted modules independently replayed successfully; all ten audited declarations use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the compatible rational seed, maximal polar body and obstruction to Hermitian isometries, and the Lean formalization.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched proof, checked both original formulations about condition (1), the earlier literature and exact formal scope, and independently replayed all accepted Lean sources. This is AI review.

## Revision history

The revision retains the rational seed and maximal polarity completion with a normalized form. A direct column-norm and inverse-matrix trace argument replaces the real-slice and covariance proof, and the obstruction covers arbitrary Hermitian surjective metric isometries. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/capraro-rossi-nonhermitian-selfduality/note.pdf) remains available.

## References

[1] Valerio Capraro and Stefano Rossi. Banach spaces which embed into their dual. *Colloquium Mathematicum*, 125(2):289–293, 2011.
[doi:10.4064/cm125-2-11](https://doi.org/10.4064/cm125-2-11)  [arXiv:0907.1813v3](https://arxiv.org/abs/0907.1813v3)

[2] Dimosthenis Drivaliaris and Nikos Yannakakis. Hilbert space structure and positive operators. *Journal of Mathematical Analysis and Applications*, 305(2):560–565, 2005.
[doi:10.1016/j.jmaa.2004.12.007](https://doi.org/10.1016/j.jmaa.2004.12.007)  [arXiv:0805.4721v1](https://arxiv.org/abs/0805.4721v1)

[3] R. Sztencel and P. Zaremba. On self-conjugate Banach spaces. *Colloquium Mathematicum*, 44(1):111–115, 1981.
[doi:10.4064/cm-44-1-111-115](https://doi.org/10.4064/cm-44-1-111-115)

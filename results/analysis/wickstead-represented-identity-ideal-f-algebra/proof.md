# When is the order ideal of a represented identity an $f$-algebra? (2014)

## Original question

A. W. Wickstead, *Ordered Banach algebras and multi-norms: some open problems*, Positivity 21 (2017), 817–823, Problem 16 on [p.819](https://link.springer.com/content/pdf/10.1007/s11117-017-0488-7.pdf#page=3), [DOI:10.1007/s11117-017-0488-7](https://doi.org/10.1007/s11117-017-0488-7). The problems were posed at the 2014 Leiden workshop. The [institutional publisher's version](https://pureadmin.qub.ac.uk/ws/portalfiles/portal/129830892/Banachart_3A10.1007_2Fs11117_017_0488_7.pdf#page=4) reproduces the exact question.

For a Banach lattice algebra with positive identity $e$ and a faithful lattice and algebra representation $\rho$ into the regular operators $\mathcal L^r(E)$, must the principal order ideal of $\rho(e)$ be an $f$-algebra? Here an $f$-algebra has the property that for all positive $x,y,z$, if $x\wedge y=0$, then $(zx)\wedge y=(xz)\wedge y=0$. The representation need not preserve the ambient identity: the question explicitly identifies the left regular representation, in which the image is $I_E$, as a special case. For $P\ge0$, write $J(P)=\{T:|T|\le cP\text{ for some }c\ge0\}$.

## Counterexample

Take $A=\mathbb R$ with usual multiplication, norm, and order. Give $E=\mathbb R^2$ its coordinate order and Euclidean norm. Let
$$
P=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad \rho(a)=aP.
$$
This is an injective lattice and algebra homomorphism since $P^2=P$ and $|aP|=|a|P$. It is isometric for the regular norm because $P$ is an orthogonal projection of norm one. But $J(P)$ is all of $M_2(\mathbb R)$ with its entrywise order, because every entry of $P$ is positive. The positive matrix units $E_{11},E_{12}$ are disjoint, while $E_{11}E_{12}=E_{12}$. Thus $J(P)$ is not an $f$-algebra.

## Exact characterization

**Theorem.** For a positive idempotent $P$ on a real Dedekind complete Banach lattice $E$, its principal order ideal $J(P)$ in $\mathcal L^r(E)$ is an $f$-algebra if and only if $P$ is band preserving, or equivalently is a band projection, $0\le P\le I_E$.

**Proof.** By the modulus inequality $|ST|\le |S||T|$, if $|S|\le aP$ and $|T|\le bP$ then $|ST|\le abP^2=abP$. Thus $J(P)$ is an inherited lattice subalgebra.

If $P$ fails to preserve bands, the projection property gives a band projection $Q$ (possibly exchanged with $I_E-Q$) such that $U=QP(I_E-Q)\ne0$. Then $0<U\le P$ and $U^2=0$. Set $V=P-U\ge0$. To see that $U$ and $V$ are disjoint, suppose $0\le T\le U,V$. Domination by $U$ gives $TQ=0$. For positive $x$ in $(I_E-Q)E$, we have $Tx\le Ux=QPx$ and $Tx\le Vx=(I_E-Q)Px$. These vectors are in complementary bands, so $Tx=0$. This annihilates both band components and proves $T=0$. Hence $U\wedge V=0$.

If $J(P)$ were an $f$-algebra, $UV,VU,V^2$ would all be disjoint from $U$. Since the disjoint complement is an order ideal and $U^2=0$, their sum $P^2=P$ would be disjoint from $U$, contrary to $0<U\le P$.

Conversely, if $P$ is band preserving, the classical central-operator theorem (Abramovich–Veksler–Koldunov; see Muñoz-Lahoz, [Theorem 2.8](https://arxiv.org/pdf/2407.09149v2#page=7)) gives $0\le P\le cI_E$ for some $c\ge1$. The positive powers
$$
(I_E-P/c)^n=I_E-[1-(1-1/c)^n]P
$$
converge in norm to $I_E-P$, hence $0\le P\le I_E$. This is equivalent to being a band projection. For $Z\ge0$ in $J(P)$, now $Z\le \lambda P\le\lambda I_E$ for suitable $\lambda$. If $X,Y\ge0$ in $J(P)$ are disjoint, $0\le XZ,ZX\le\lambda X$ makes both products disjoint from $Y$. This gives the $f$-algebra axiom. QED.

The same criterion holds for the norm-closed order ideal of $P$. The negative argument lies within $J(P)$; in the positive case its norm closure lies in the norm-closed center $Z(E)$, an $f$-algebra. No characterization beyond Dedekind complete hosts is asserted, but the original unrestricted yes/no question is settled by the finite-dimensional example.

## Related work

For the modulus, center and band-projection facts, see Muñoz-Lahoz, *Band projections and order idempotents in Banach lattice algebras*, [arXiv:2407.09149v2](https://arxiv.org/abs/2407.09149v2), [DOI:10.1016/j.jmaa.2024.129045](https://doi.org/10.1016/j.jmaa.2024.129045), especially Theorems 2.2, 2.7–2.8. Theorem 3.4 there and Muñoz-Lahoz–Tradacete, [arXiv:2409.18500v1](https://arxiv.org/abs/2409.18500v1), Theorem 3.1, treat ideals of the actual ambient identity. The later Muñoz-Lahoz paper [arXiv:2604.14697v3](https://arxiv.org/abs/2604.14697v3) answers the distinct representation question and the constant-diagonal positive-projection problem, not the $f$-algebra property considered here.

## AI Usage and Reviewers

OpenAI Dot developed the counterexample and criterion and prepared this argument. An independent OpenAI Dot researcher checked the proof, the exact source question, and scoped prior work. No human peer review or formal verification is claimed.

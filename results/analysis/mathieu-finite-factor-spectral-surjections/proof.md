# Spectrally bounded surjections from finite factors (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original questions and result

A complex-linear map $T:A\to B$ between Banach algebras is spectrally bounded if there is $M<\infty$ such that $r_B(Ta)\le M r_A(a)$ for all $a\in A$, where $r$ denotes spectral radius.

In [*A collection of problems on spectrally bounded operators*](https://arxiv.org/pdf/0810.2673v1#page=10), circulated 2008 and published in Asian-European Journal of Mathematics 2 (2009), 487–501, Mathieu asks (Problem 4, printed p. 496):

> Let $T$ be a spectrally bounded operator defined on a finite von Neumann factor (onto a semisimple unital Banach algebra $B$). Is $T1$ a non-zero complex multiple of the identity in $B$?

In [Problem 6, printed p. 499](https://arxiv.org/pdf/0810.2673v1#page=13), he asks whether every unital spectrally bounded surjection of a type $\mathrm{II}_1$ factor $A$ onto itself has the form

$$
T(a)=\gamma J(a)+(1-\gamma)\tau(a)1,
$$

where $J$ is a Jordan automorphism, $\gamma\in\mathbb C\setminus\{0\}$, and $\tau$ is the normalized trace. The same question appears in [2013, Question 10, p. 154](https://matematicas.unex.es/~extracta/Vol-28-2/28B2Berm.pdf#page=6) and [2016, Problem 2.6, p. 789](https://doi.org/10.7494/OpMath.2016.36.6.787). The latter refers to Proposition 2.5 with a printed parameter restriction $\gamma>0$. That restriction is false as printed: $T(a)=-a+2\tau(a)1$ is a spectrally bounded bijection, and for a projection $p$ of trace $1/3$, the spectrum of $p-\frac13 1$ is $\{-\frac13,\frac23\}$ while the spectrum of its image is $\{-\frac23,\frac13\}$. No positive scalar times a Jordan automorphism on the trace-zero hyperplane can have this spectrum. We prove the complex-parameter formulation of 2008 and 2013.

**Theorem.** Let $A$ be a nonzero finite von Neumann factor, $B$ a nonzero semisimple unital complex Banach algebra, and $T:A\to B$ a spectrally bounded complex-linear surjection. Then $T(1)=d1_B$ for some nonzero complex scalar $d$. Moreover, if $A$ is of type $\mathrm{II}_1$, exactly one of the following holds:

1. $B=\mathbb C1_B$ and $T(a)=d\tau(a)1_B$.
2. There is a unital Jordan isomorphism $J:A\to B$ and $\alpha,d\in\mathbb C\setminus\{0\}$ such that

$$
T(a)=\alpha J(a)+(d-\alpha)\tau(a)1_B.
\tag{1}
$$

Conversely, the maps in (1) and (2) are spectrally bounded surjections. For $B=A$ and $T$ unital, (1) is exactly the representation in Problem 6. Its sufficiency and uniqueness were already established in Mathieu's Remarks 5.5. We prove necessity, without assuming injectivity, normality or positivity, and without imposing a $C^*$-structure on $B$.

Write $a\circ c=(ac+ca)/2$ for the Jordan product. We will apply a factorization lemma twice to obtain a commuting functional identity and then a Jordan isomorphism.

## 2. Preliminaries

We use standard facts about finite factors, projection equivalence and the bidual of a C*-algebra. Here are the details particularly relevant to the absence of normality assumptions.

A finite factor A is algebraically simple. Indeed, a nonzero two-sided ideal contains a positive nonzero element $x x^*$ for some nonzero x in the ideal, hence a nonzero spectral projection of that element obtained by multiplying it by the bounded Borel function $t\mapsto t^{-1}\mathbf1_{[\epsilon,\infty)}(t)$ for a suitable $\epsilon>0$. In a finite factor, finitely many projections each subequivalent to this projection can partition 1. Partial isometries transfer the projection into the ideal and hence the ideal contains 1. This argument does not require the ideal to be closed.

For a II₁ factor put $K=\ker\tau$, where $\tau$ is the normalized normal trace. Its unique bounded tracial state is $\tau$: for any bounded tracial linear functional $\varphi$, equivalent projections have equal values, so $\varphi(p)$ is a bounded additive function of $\tau(p)$ on [0,1]. It equals $\tau(p)\varphi(1)$. Approximation of selfadjoint elements by finite spectral sums gives $\varphi=\varphi(1)\tau$. The same statement for $M_n(\mathbb C)$ follows immediately from matrix units.

The closed complex span of the selfadjoint symmetries $h=2p-1$ with $\tau(p)=1/2$ is K. To see this, suppose a continuous linear functional $\psi$ vanishes on all these symmetries. It assigns $\psi(1)/2$ to each projection of trace 1/2. For p,q of equal trace $t\le1/2$, their join has trace at most 2t, and there is a projection r orthogonal to both of trace $1/2-t$. Thus $\psi(p+r)=\psi(q+r)$. For $t>1/2$ use the complements. Again the resulting bounded additive function of trace yields $\psi=\psi(1)\tau$. Hahn–Banach proves the assertion. This argument uses diffuseness of the II₁ factor, including the existence of subprojections of arbitrary admissible trace.

Each such symmetry h anticommutes with a symmetry l, since the two equal-trace eigenprojections of h can be exchanged by a partial isometry. The two elements $(h+i l)/2,(h-i l)/2$ are square-zero and sum to h. Every square-zero element n is a commutator: if p is its left support projection, then $pn=n,\ np=0$. Thus K is also the norm closure of the spans of square-zero elements and of commutators. For a finite matrix factor the corresponding statements follow from off-diagonal matrix units and differences $e_{ii}-e_{jj}$, which likewise are sums of square-zero matrices in their 2-by-2 corner. Consequently a spectrally bounded scalar-valued functional on a finite factor, if continuous, is a scalar multiple of $\tau$.

We use automatic boundedness of spectrally bounded surjections onto semisimple Banach algebras and preservation of square-zero elements, without a unit-preserving hypothesis. Both are explicitly used in M. Mathieu and G. J. Schick, *Spectrally bounded operators from von Neumann algebras*, Journal of Operator Theory 49(2) (2003), 285–293, https://www.theta.ro/jot/archive/2003-049-002/2003-049-002-004.pdf, §3 Lemma 3.1 p.288 and Corollary 3.2 p.289 (automatic boundedness from Aupetit, cited there). In particular all T and their surjective spectrally bounded primitive-quotient compositions below are bounded.

Two simple consequences of Jacobson density will be useful. If Q is a primitive complex Banach algebra, choose a faithful algebraically irreducible representation on a complex Banach space V (the quotient by an appropriate closed maximal left ideal). The commutant of the action is $\mathbb C$: any algebraic module endomorphism is bounded, since it is determined by the image of the coset of 1, and its action on the coset of a is multiplication of that vector by a, bounded using the quotient norm. The commutant is then a complex Banach division algebra and Gelfand–Mazur applies. Thus Jacobson density gives arbitrary prescribed values on finitely many linearly independent vectors of V. In particular:
* If $c\notin\mathbb C1$ and $\dim V\ge2$, then the linear map $y\mapsto[c,y]$ has rank at least two. Choose $\xi$ with $\xi,c\xi$ independent (otherwise c is scalar). Prescribe $y\xi=0$, $y(c\xi)=v$ with v arbitrary. The commutator evaluated at $\xi$ gives $-v$.
* If $c\ne0$ and $\dim V\ge2$, the map $y\mapsto cy+yc$ has rank at least two, by the same construction in the nonscalar case and scalar multiplication in the scalar case.

Hence an element commuting with every element of a subspace of codimension at most one is scalar, and an element anticommuting with every member of such a subspace must be zero. No closedness of that subspace is needed for either consequence. When V has finite dimension m, density gives $Q=M_m(\mathbb C)$. Otherwise Q has elements $z$ for which $1,z,z^2$ are linearly independent: prescribe three different eigenvalues on three independent vectors.

Finally primitive complex Banach algebras are centrally closed prime algebras over $\mathbb C$, as recorded in M. Brešar and Yu. V. Turovskii, *Compactness conditions for elementary operators*, Studia Math. 178(1) (2007), 1–18, p.14, https://www.impan.pl/shop/publication/transaction/download/product/90566#page=14. The algebraic commuting-map theorem gives, for any complex-linear map $L:Q\to Q$ with $[L(x),x]=0$ for all x,
$$
L(x)=\alpha x+\ell(x)1
\tag{2}
$$
with a scalar $\alpha$ and linear functional $\ell$. This is the degree-one case of Brešar's commuting-trace result, for example M. Brešar and Š. Špenko, *Functional identities in one variable*, Journal of Algebra 401 (2014), 234–244, arXiv:1307.2260v1, Theorem 3.3, https://arxiv.org/pdf/1307.2260v1#page=4, with the original degree-one attribution in its Introduction. The theorem is algebraic; no continuity of L is required.

## 3. Trace-zero bilinear factorization

**Lemma.** Let A be a II₁ factor, E a complex Banach space, and $F:A\times A\to E$ a bounded symmetric complex-bilinear form with $F(n,n)=0$ for every $n^2=0$. There is a bounded linear map $S:A\to E$ such that
$$
F(a,c)=S(a\circ c)\qquad(a,c\in K).
\tag{3}
$$

The restriction to K is essential; forms $F(a,c)=\tau(a)\omega(c)+\tau(c)\omega(a)$ demonstrate the obstruction to unrestricted factorization. The proper infinite analogue is known; we need the finite-factor version.

**Step 1: a charge on projections.** In any nonzero projection corner pAp call a selfadjoint h balanced when $h^2=p$ and $\tau(h)=0$. Such symmetries exist. Any two balanced symmetries h,k in the same corner have a common balanced symmetry l anticommuting with both. For completeness, $w=i[h,k]$ is selfadjoint, and both h and k conjugate w to $-w$ in the corner. On its support e, $\operatorname{sgn}(w)$ is a selfadjoint symmetry anticommuting with both h and k by functional calculus. Since conjugation by this symmetry sends eh,ek to their negatives, both have trace zero. On $p-e$, h and k commute and their simultaneous sign projections $p_{++},p_{+-},p_{-+},p_{--}$ therefore satisfy $\tau p_{++}=\tau p_{--}$ and $\tau p_{+-}=\tau p_{-+}$. Pair each of these opposite-sign pairs by a partial isometry and add that partial isometry to its adjoint. The resulting symmetry on $p-e$ flips both h and k. The direct sum with $\operatorname{sgn}(w)$ is l, which has trace zero because h conjugates it to its negative.

Both $h+i l$ and $h-i l$ are square-zero. Expanding F on their diagonal gives $F(h,h)=F(l,l)=F(k,k)$. Consequently $c(p)=F(h,h)$ is well-defined independently of balanced h in pAp; set $c(0)=0$. It is bounded by $\|F\|$. For orthogonal projections p,q let h,k be their respective balanced symmetries. Each splits into a sum of two square-zero elements supported in its own corner. If n,m are square-zero from these mutually orthogonal corners, then $n+m$ is square-zero, so polarization gives $F(n,m)=0$. Thus $F(h,k)=0$, and h+k is balanced in $(p+q)A(p+q)$. This proves $c(p+q)=c(p)+c(q)$.

By L. J. Bunce and J. D. Maitland Wright, *The Mackey–Gleason problem*, Bull. Amer. Math. Soc. 26(2) (1992), 288–293, Theorem A, DOI 10.1090/S0273-0979-1992-00274-4, https://arxiv.org/pdf/math/9204228v1, this bounded finitely additive E-valued projection measure on A (with no type I_2 summand) has a unique bounded linear extension S. We show that this S satisfies (3). An argument using only norm approximations by equal-trace steps would not suffice; these steps are instead used in the normal finite summand of the bidual.

**Step 2: the bidual and the finite normal part.** Treat A temporarily as a C*-algebra. Its bidual splits as $A^{**}=A_{\mathrm{fin}}\oplus P$, where $A_{\mathrm{fin}}\cong A$ is the central summand of the canonical normal quotient $A^{**}\to A$; on the diagonal copy of A the first component is the identity. Its complementary summand P is properly infinite if nonzero. Indeed, if P contained a nonzero finite central summand, its normal center-valued trace followed by a normal state would give a normal tracial state on $A^{**}$ supported there. This and the normal trace supported on $A_{\mathrm{fin}}$ both restrict to the unique tracial state on A. Normal functionals agreeing on the weak*-dense canonical A agree on the bidual, an impossibility for disjoint supports. The general finite/properly infinite decomposition of von Neumann algebras proves the assertion.

Fix $f\in E^*$. The scalar form $fF$ has a unique separately weak*-continuous extension $V:A^{**}\times A^{**}\to\mathbb C$, jointly $\sigma$-strong*-continuous by U. Haagerup, *The Grothendieck inequality for bilinear forms on C*-algebras*, Adv. Math. 56 (1985), 93–116, Corollary 2.4 p.98, https://doi.org/10.1016/0001-8708(85)90026-X. It is bounded and symmetric. The bounded strong*-approximation of square-zero elements in the bidual by square-zero elements in the C*-algebra is exactly Lemma 3.4 of M. J. Colbrook and G. Stepaniants, *Spectral isometries of unital C*-algebras*, arXiv:2610.40470v1 (October 2026), https://arxiv.org/pdf/2610.40470v1#page=5. Thus $V(n,n)=0$ for every square-zero n in the bidual. (The extension and approximation argument for the proper infinite factorization is also employed in the next cited work.)

On P, if present, the restriction is $V_P(u,v)=S_P(u\circ v)$ for a bounded scalar linear functional $S_P$, by Ilja Gogić and Bojan Kuzma, *Square-zero preservers and tracial states on C*-algebras*, arXiv:2611.30109v1 (23 November 2026 submission; manuscript dated 24 November), Lemma 3.1, https://arxiv.org/pdf/2611.30109v1#page=4. This is the properly infinite lemma of that paper, not the global no-trace theorem applied to a finite factor. For square-zero elements in distinct central summands, the cross terms of V vanish by polarization. In $A_{\mathrm{fin}}$ the square-zero span is dense in K by §2, while every element of P is a sum of five square-zero elements (Fillmore's result, Mathieu–Schick 2003 Lemma 2.3). Thus $V(K\oplus0,0\oplus P)=0$.

**Step 3: factorization in the finite normal summand.** Apply Step 1 to $V_{\mathrm{fin}}$, the scalar restriction to $A_{\mathrm{fin}}$, obtaining $c_{\mathrm{fin}}$ and $S_{\mathrm{fin}}$. For a balanced h supported on p, $\|h\|\le1$ and $h^*h=hh^*=p$. Hence if $\tau(p)\to0$ such h tends to zero in the $\sigma$-strong* topology in the finite factor. On bounded sets this is equivalent to convergence in the tracial $L^2$ norm: for a positive normal functional written using an $L^1$ density relative to the trace, truncate this density and control the remaining tail by the uniform operator norm bound. Joint continuity of $V_{\mathrm{fin}}$ shows $c_{\mathrm{fin}}(p)\to0$ uniformly as $\tau(p)\to0$.

The extension $S_{\mathrm{fin}}$ is continuous on norm-bounded $L^2$-convergent nets. Here is a direct proof. For a selfadjoint x with $\|x\|\le C$ and $\|x\|_2$ small, let $p=\mathbf1_{(\epsilon,\infty)}(|x|)$. Then $\tau(p)\le\|x\|_2^2/\epsilon^2$ and $\|x(1-p)\|\le\epsilon$. Approximate the positive and negative parts of xp in norm by sums of nested spectral projections below p with nonnegative coefficients of total at most C for each part (use step approximants to their spectral integrals). Each such projection has trace at most $\tau(p)$. Hence
$$
|S_{\mathrm{fin}}(x)|\le \epsilon\|S_{\mathrm{fin}}\|+
2C\sup_{\tau(q)\le \|x\|_2^2/\epsilon^2}|c_{\mathrm{fin}}(q)|.
$$
First let $\|x\|_2\to0$, then $\epsilon\to0$. The complex case follows by real and imaginary parts.

For an equal-trace partition $p_1+\cdots+p_N=1$ and $x=\sum_i\lambda_i p_i$ with $\lambda_i$ real and $\sum_i\lambda_i=0$, expanding a symmetric bilinear form yields
$$
V_{\mathrm{fin}}(x,x)=-\sum_{i<j}\lambda_i\lambda_j V_{\mathrm{fin}}(p_i-p_j,p_i-p_j).
$$
Every $p_i-p_j$ is balanced on $p_i+p_j$, so the right-hand side equals
$$
-\sum_{i<j}\lambda_i\lambda_j S_{\mathrm{fin}}(p_i+p_j)
=S_{\mathrm{fin}}\Big(\sum_i\lambda_i^2p_i\Big)=S_{\mathrm{fin}}(x^2).
$$
Here the coefficient of $p_i$ is $-\lambda_i\sum_{j\ne i}\lambda_j=\lambda_i^2$.

Any selfadjoint $a\in K$ has norm-bounded equal-trace step approximants of trace zero in $L^2$. Explicitly, first approximate a in norm by a finite spectral sum with bounded real coefficients on a partition of k projections; split each cell into subprojections of trace 1/N and a remainder of trace <1/N. The total remainders have trace <k/N and can be partitioned into the requisite number of trace-1/N projections. Assign coefficient zero there, and retain the original coefficients on the other cells. The norm is bounded and the $L^2$ error of the modification is at most the uniform coefficient bound times $\sqrt{k/N}$. Subtract the scalar trace, whose absolute value is bounded by the $L^2$ error to a, to make the approximant trace zero. Let the original norm error tend to zero and choose N large at each step. Squares converge in $L^2$ on bounded sets, so the two continuity statements give $V_{\mathrm{fin}}(a,a)=S_{\mathrm{fin}}(a^2)$. Polarization on selfadjoint K and complex bilinearity give $V_{\mathrm{fin}}(a,c)=S_{\mathrm{fin}}(a\circ c)$ on K.

**Step 4: return to A.** For a projection p of A, take a balanced h with $h^2=p$. Its finite component h is traceless and its other component $h_\infty$ has square $p_\infty$. The cross terms vanish. Consequently $f(c(p))=S_{\mathrm{fin}}(p)+S_P(p_\infty)$, with the latter term absent when P=0. By uniqueness on the span of projections, $fS(a)=S_{\mathrm{fin}}(a)+S_P(a_\infty)$ for all a in A. For a,c in K, the cross terms again vanish, and the two factorization results give
$$
f(F(a,c))=S_{\mathrm{fin}}(a\circ c)+S_P((a\circ c)_\infty)
=f(S(a\circ c)).
$$
As $f\in E^*$ is arbitrary, this proves (3). ∎

## 4. Reduction to primitive infinite-dimensional codomains

Let P be a primitive ideal of B and write $Q=B/P$. Such ideals are closed in a unital Banach algebra; this follows from their realization as annihilators of simple modules obtained from maximal left ideals. The composition $T_Q:A\to Q$ is onto and spectrally bounded, since quotient spectra can only shrink. We work first in one such Q, abbreviating $T_Q$ to T and $T1$ to b.

If $Q=\mathbb C$, then T is a bounded scalar map vanishing on square-zero elements; §2 gives $T=d\tau$, with $d\ne0$ by surjectivity.

We next show that when $Q=M_m(\mathbb C)$ for $m\ge2$, A must be $M_m(\mathbb C)$, T is injective, and b is scalar and nonzero. Consider the quadratic form $q(a)=\operatorname{Tr}((Ta)^2)$, where Tr is ordinary matrix trace, not the square of the trace of Ta. For any u and a in A the function $z\mapsto q(e^{zu}a e^{-zu})$ is entire by boundedness of T and has modulus at most $mM^2 r(a)^2$ by the eigenvalue formula for the matrix trace and the spectral bound. Liouville's theorem makes it constant. Polarizing, the form $q(a,c)=\operatorname{Tr}(Ta\,Tc)$ is invariant under the simultaneous conjugation by $e^{zu}$. Since T is onto and the matrix trace pairing is nondegenerate, the radical of this form is exactly $\ker T$. It follows that $\ker T$ is invariant under these conjugations and is a norm-closed Lie ideal (differentiate at zero).

By I. N. Herstein, *The Lie ring of a simple associative ring*, Duke Math. J. 22 (1955), 471–476, Theorem 5, DOI 10.1215/S0012-7094-55-02253-5, a Lie ideal of a simple complex algebra is either central or contains all additive commutators. This classical statement is restated, with the characteristic-two exception irrelevant here, in E. Gardella, T.-K. Lee and H. Thiel, *Fully noncentral Lie ideals and invariant additive subgroups in rings*, arXiv:2409.03362v1, Introduction p.1, https://arxiv.org/pdf/2409.03362v1#page=1. Here A is algebraically simple (§2). The second possibility would imply $K\subseteq\ker T$, by the closedness of the kernel and §2, contradicting $\dim Q=m^2\ge4$. Thus $\ker T\subseteq\mathbb C1$. This is impossible for infinite-dimensional A with finite-dimensional image. In the matrix case $A=M_n(\mathbb C)$, the dimension gives $n^2-1\le m^2\le n^2$, hence m=n and T injective.

The bounded scalar functional $\operatorname{Tr}\circ T$ is spectrally bounded (absolute value at most $mM r(a)$), so it equals $\kappa \tau$ by §2 and $\kappa\ne0$ by surjectivity. In particular T maps K onto the traceless matrices. Invariance of q also makes $c\mapsto q(1,c)=\operatorname{Tr}(bTc)$ invariant under conjugations by $e^{zu}$; differentiating makes it tracial. It vanishes on K by §2. Therefore $\operatorname{Tr}(by)=0$ on the traceless matrices, which by the trace pairing means $b=d1$. Its trace is $\kappa\ne0$.

It remains to consider infinite-dimensional Q and type II₁ A; finite-dimensional A cannot map onto infinite-dimensional Q. We will prove (1) with this Q, obtaining injectivity.

## 5. The commuting relation on the trace-zero image

Throughout this section $A$ is II₁ and Q is infinite-dimensional primitive. Its faithful algebraically irreducible module has dimension at least three. As before T is onto and bounded. Put $X=T(K)$. Since $A=K+\mathbb C1$, X has algebraic codimension at most one in Q.

Apply the lemma of §3 to $F(a,c)=T(a)\circ T(c)$, using Mathieu–Schick square-zero preservation. Then for a,c in K,
$$
T(a)\circ T(c)=S(a\circ c).
\tag{4}
$$
Write $C=S(1)$. For every full balanced symmetry h ($h^2=1,\ \tau(h)=0$), $H=T(h)$ satisfies $H^2=C$. Thus C commutes with H, and since full balanced symmetries span K densely, with X. The rank observation in §2 shows $C=c_0 1$ for some scalar $c_0$ (possibly zero at this stage).

We will prove $[T(a),S(a)]=0$ on K. Consider
$$
G(a,c)=\tfrac12\big([T(a),S(c)]+[T(c),S(a)]\big).
$$
It is bounded symmetric bilinear. We verify its square-zero property on all of A before applying the lemma again.

If $n^2=0$ and its total support (sum of left and right support projections) has trace at most 1/2, choose a projection of trace 1/2 containing this support, and let k be the full balanced symmetry equal to $+1$ on that projection. Then $k\circ n=n$, and n is traceless. By (4), $S(n)=T(k)\circ T(n)$, so
$$
[T(n),S(n)]=\tfrac12[T(n)^2,T(k)]=0.
$$
For arbitrary square-zero n, its left and right supports are orthogonal with equal trace at most 1/2. With the polar decomposition $n=u|n|$, partition its right support into four equal-trace projections $e_i$ commuting with $|n|$. Such a partition exists in a maximal abelian subalgebra of the right support corner containing $|n|$. This subalgebra cannot have an atom, since the atom would have a scalar corner by maximal abelianness, contrary to the diffuseness of the factor. Then $n_i=n e_i$ are square-zero with pairwise mutually orthogonal total supports $e_i+u e_i u^*$. Each support has trace at most 1/4 and the sum of any two at most 1/2. Thus $G(n_i,n_i)=0=G(n_i+n_j,n_i+n_j)$ for all i,j, giving $G(n_i,n_j)=0$ by polarization, hence $G(n,n)=0$.

The lemma now gives a bounded linear R with
$$
[T(a),S(a)]=R(a^2)\qquad(a\in K).
\tag{5}
$$
For each full balanced symmetry $h$ with $H=T(h)$, let $\kappa=R(1)=[H,S(h)]$. Then $H\kappa+\kappa H=[H^2,S(h)]=[C,S(h)]=0$. By density and the rank assertion of §2 on X, $\kappa=0$.

Let p be any projection of trace 1/2, put $q=1-p$ and $k=2p-1$. Choose balanced local symmetries s in pAp and t in qAq. Then $k\circ s=s,\ k\circ t=-t$, and hence $S(s)=T(k)\circ T(s)$, $S(t)=-T(k)\circ T(t)$. From (4) and (5),
$$
[S(p),T(k)]=[T(s)^2,T(k)]=2R(p),\qquad
[S(q),T(k)]=[T(t)^2,T(k)]=-2R(q).
$$
As their left sides sum to $[C,T(k)]=0$ and $R(p)+R(q)=0$, it follows $R(p)=0$. Half-trace projections span a dense subspace of A by §2, so R=0. In particular
$$
[T(a),S(a)]=0\qquad(a\in K).
\tag{6}
$$

This argument only used the square-zero preservation of T together with surjectivity and boundedness. The next step uses spectral boundedness once more to handle the scalar normalization.

## 6. A resolvent normalization

For any $\lambda\in\mathbb C$ with $|\lambda|>M$, the map
$$
T_\lambda(a)=(\lambda 1-b)^{-1}T(a)
\tag{7}
$$
is again onto and spectrally bounded. Indeed $r(b)\le M$, so the inverse exists. If $0\ne\mu\in\sigma(T_\lambda(a))$, the factorization
$$
\lambda 1-T(1+\mu^{-1}a)=(\lambda 1-b)(1-\mu^{-1}T_\lambda(a))
$$
gives $\lambda\in\sigma(T(1+\mu^{-1}a))$. Therefore $|\lambda|\le M(1+|\mu|^{-1}r(a))$, proving $r(T_\lambda(a))\le M r(a)/(|\lambda|-M)$. Square-zero preservation for the map (7) gives, when $N=T(n)$ and $n^2=0$,
$$
N(\lambda 1-b)^{-1}N=0.
$$
The norm-convergent resolvent series for large $\lambda$ now implies $N b^j N=0$ for every nonnegative integer j by uniqueness of the analytic power series at zero in $\lambda^{-1}$. In particular
$$
N b N=0 \quad (n^2=0).
\tag{8}
$$

Apply (8) to $h+i l$ and $h-i l$ for full balanced h,l which anticommute. Expansion gives $T(h)bT(h)=T(l)bT(l)$. Any two full balanced symmetries have a common balanced anticommuter by §3; hence $D=H b H$ is independent of the full balanced h. Since $H^2=C=c_01$, one has $[H,D+Cb]=0$ for each H. Density and §2 imply $D+Cb=z1$ for some z. If $c_0\ne0$, multiply $D=z1-c_0b$ on the left by H and use $HD=c_0 bH$ to obtain
$$
H\big(b-\tfrac{z}{2c_0}1\big)+\big(b-\tfrac{z}{2c_0}1\big)H=0.
$$
Extend to X, use the rank assertion for the Jordan multiplication, and conclude
$$
C\ne0\ \Longrightarrow\ b \text{ is scalar.}
\tag{9}
$$

We now arrange a convenient algebraic decomposition. If X is proper and contains 1, then $b\notin X$ by surjectivity. For any $|\lambda|>M$, the image $X_\lambda=(\lambda-b)^{-1}X$ is a hyperplane not containing 1: indeed $\lambda 1-b\notin X$. Replace T by the spectrally bounded surjection (7) for this case. All of §§5–6 apply separately to this new T; we use the corresponding S,C,X,b. If the theorem holds for this replaced map then it holds for the original: writing $b_\lambda=d_\lambda 1$ with $d_\lambda\ne0$, the equation $b=(\lambda-b)b_\lambda$ gives $(1+d_\lambda)b=d_\lambda\lambda 1$. The coefficient $1+d_\lambda$ is nonzero (else $\lambda=0$); thus b is a nonzero scalar, and $\lambda-b$ is an invertible scalar, so multiplying (1) for $T_\lambda$ by it proves (1) for T. It suffices to prove the assertion under either $X=Q$ or $Q=X\oplus\mathbb C1$.

## 7. A Jordan isomorphism

Polarizing (6), if $a\in K\cap\ker T$, then $[T(c),S(a)]=0$ for all $c\in K$, so $S(a)$ is scalar by §2. Choose any algebraic linear right inverse $j:X\to K$ for $T|_K$. The linear map $L:X\to Q$, $L(x)=S(jx)$, satisfies $[L(x),x]=0$. If $X=Q$, it is a commuting linear map on Q. If $Q=X\oplus\mathbb C1$, extend by $L(1)=0$; it still commutes with its argument. Apply (2), and reinsert the scalar values $S(a-jT(a))$, to see that there is a scalar $\alpha$ with
$$
S(a)-\alpha T(a)\in\mathbb C1\qquad(a\in K).
\tag{10}
$$
The choice of the linear section need not be continuous because the commuting-map theorem is algebraic; all conclusions (4)–(6) were obtained beforehand from bounded maps.

We have $\alpha\ne0$. If $\alpha=0$, then S takes scalar values on K and also on 1, hence on A. By (4), $T(a)^2\in\mathbb C1$ for all a in K. If X=Q, every $x\in Q$ would have scalar square, so the same for $x+1$ would make every x scalar, impossible. If $Q=X\oplus\mathbb C1$, each $y=x+t1$ obeys $(y-t1)^2\in\mathbb C1$, so the unit, y and $y^2$ are always linearly dependent, contradicting the three-eigenvalue element from §2.

Define
$$
J(a)=\alpha^{-1}T(a-\tau(a)1)+\tau(a)1.
\tag{11}
$$
It is bounded, unital and onto Q in both decompositions under consideration. For $a=x+t1,\ x\in K$, compare $J(a)^2$ and $J(a^2)$ using $T(x)^2=S(x^2)$ from (4) and $S(x^2)-\alpha T(x^2-\tau(x^2)1)\in\mathbb C1$ from (10) and the scalar value S(1). The terms $2t\alpha^{-1}T(x)$ cancel. It follows that
$$
J(a)^2-J(a^2)\in\mathbb C1\qquad(a\in A).
$$
Polarize, defining a symmetric complex-bilinear scalar defect $\delta$ by
$$
J(a)\circ J(y)-J(a\circ y)=\delta(a,y)1.
\tag{12}
$$
We show that this defect vanishes, rather than assuming it.

The Jordan identity $(a^2\circ y)\circ a=a^2\circ(y\circ a)$ holds in every associative algebra with the symmetrized product. Apply J to its two sides and use (12) in both inner and outer products. Modulo scalars the result is
$$
\delta(a,y)J(a^2)-\delta(a^2,y)J(a)\in\mathbb C1.
$$
In this computation the terms $(J(a^2)\circ J(y))\circ J(a)$ and $J(a^2)\circ(J(y)\circ J(a))$ agree, since $J(a^2)$ differs from $J(a)^2$ by a scalar and the Jordan multiplication operators of $J(a)^2$ and $J(a)$ commute. Thus
$$
\delta(a,y)J(a)^2-\delta(a^2,y)J(a)\in\mathbb C1.
\tag{13}
$$

Choose $a_*$ with $J(a_*)=x_*$ such that $1,x_*,x_*^2$ are linearly independent; surjectivity and §2 ensure this. For each fixed a, the three elements $1,J(a+t a_*),J(a+t a_*)^2$ are linearly independent for all but finitely many complex t. Indeed choose three complex-linear coordinate functionals on Q for which the determinant on $1,x_*,x_*^2$ is nonzero (Hahn–Banach can make them bounded). The determinant on the stated three elements is a polynomial in t with its degree-three coefficient equal to this nonzero determinant. Equation (13) therefore gives $\delta(a+t a_*,y)=0$ for all but finitely many t. Bilinearity forces $\delta(a,y)=0$ for every a,y. J is a unital Jordan epimorphism.

Because Q is prime, Herstein's theorem on Jordan epimorphisms onto prime rings (characteristic different from 2 and 3) shows J is either an algebra homomorphism or an algebra antihomomorphism; see I. N. Herstein, *Jordan homomorphisms*, Trans. Amer. Math. Soc. 81 (1956), 331–341, https://doi.org/10.1090/S0002-9947-1956-0076751-6, as well as Theorem 5.6 of M. Brešar and E. Zelmanov, *Jordan homomorphisms: A survey*, arXiv:2510.16876v1 (2025), https://arxiv.org/pdf/2510.16876v1#page=8. This same theorem is invoked in Mathieu's Remarks 5.5. Its kernel is a two-sided ideal, which is zero by algebraic simplicity of A and unitality. So J is a Jordan isomorphism.

If X=Q, choose $a\in K$ with $T(a)=\alpha 1$. Then $J(a)=1=J(1)$, contradicting injectivity because $a\in K$ but $\tau(1)=1$. Thus $Q=X\oplus\mathbb C1$. For any full balanced h, $T(h)=\alpha J(h)$, giving $C= T(h)^2=\alpha^2 1\ne0$. By (9), $b=d1$. Since $X$ is proper and $T$ is onto, $d\ne0$. Equation (11) gives exactly $T(a)=\alpha J(a)+(d-\alpha)\tau(a)1$. Because $A=K\oplus\mathbb C1$ and $J(K)=X$ while $Q=X\oplus\mathbb C1$, this T is also injective. The resolvent replacement, if used, was transferred back at the end of §6.

## 8. Return to the semisimple codomain

Take the original B and T. If B has a noncommutative primitive quotient Q, its composition $T_Q$ with T has just been proved injective (matrix or infinite case). Since T is onto B, any $y\in\ker(B\to Q)$ has a preimage a with $T_Q(a)=0$, hence a=0, y=0. Therefore B itself is Q via the quotient and the conclusions proved there hold in B.

If all primitive quotients are scalar, each primitive character composed with T vanishes on K, as seen in §4. The intersection of the primitive ideals is the radical, zero by semisimplicity. Hence $T(K)=0$, and surjectivity makes $B=\mathbb C1_B$, with $T=d\tau(\cdot)1_B$ and $d\ne0$. This completes the necessity in the theorem, including the scalar and finite matrix cases.

For sufficiency in the type II₁ noncommutative case (1), apply Herstein to the unital Jordan epimorphism $J^{-1}:B\to A$ onto the prime algebra A. Thus J is an algebra isomorphism or anti-isomorphism and preserves spectra. The map $a\mapsto\alpha(a-\tau(a)1)+d\tau(a)1$ acts by the nonzero scalars $\alpha,d$ on the direct sum $K\oplus\mathbb C1$ and is bijective. Composing with J proves surjectivity. Since $|\tau(a)|\le r(a)$ (standard tracial spectral inequality, e.g. Gogić–Kuzma Eq.(2.3)), translation of spectra by a scalar gives
$$
r(T(a))\le |\alpha|r(a)+|d-\alpha||\tau(a)|
\le (|\alpha|+|d-\alpha|)r(a).
$$
The scalar branch is spectrally bounded by the same trace inequality. In the unital self-map case $d=1$, with the necessity above this is the exact characterization asked in the 2008/2009 Problem 6 and 2013 Question 10; the converse and uniqueness were already in the original Remarks 5.5. $\square$

## 9. Related work and scope

For properly infinite von Neumann algebras, [Mathieu–Schick (2003)](https://www.theta.ro/jot/archive/2003-049-002/2003-049-002-004.pdf) proved the unital characterization; [Mathieu (2009), Theorem 4.3 and Remark 4.4](https://arxiv.org/pdf/0810.2673v1#page=9) established the nonunital central-invertible normalization for properly infinite domains and for purely infinite $C^*$-algebras of real rank zero. [Garcés–Khrypchenko (2026), arXiv v3](https://arxiv.org/abs/2508.09052v3), Theorem 2.4 p. 6 and Theorem 4.1/Corollary 4.3 p. 9, prove square-zero factorization and weighted Jordan structure on infinite simple von Neumann algebras and their indicated sums. In that work *infinite* refers to the identity projection, not merely dimension. Other no-trace and real-rank-zero structure results include [Mathieu (2004)](https://doi.org/10.33232/BIMS.0054.33.40) and [Mathieu (2020)](https://doi.org/10.14232/actasm-020-067-7). The unital matrix classification is already in Mathieu (2009), Example 5.3, and the scalar branch is consistent with his [2003 characterization of spectrally bounded traces](https://doi.org/10.1017/S0004972700037527). As described in his [published thesis abstract](https://www.irishmathsoc.org/bull77/bull77.pdf), pp. 7–8, Young (2016) treats elementary operators (including a length-three result) and commutative cases.

[Gogić–Kuzma (2026), arXiv:2611.30109v2](https://arxiv.org/abs/2611.30109v2), Theorems 1.1 and 1.3 and Corollary 1.4, characterize square-zero preservers and spectrally bounded surjections from $C^*$-algebras without tracial states, solving the distinct 2016 Problem 2.4. We use their properly infinite bilinear lemma, but the absence-of-traces hypothesis excludes $\mathrm{II}_1$ factors. The substantive new step here is the restricted factorization on $\ker\tau$, followed by the commutator-valued factorization, resolvent normalization and Jordan identity.

The spectral-isometry conjecture (spectral radius *equality*, not one-sided boundedness) was resolved by [Colbrook–Stepaniants (2026)](https://arxiv.org/abs/2610.40470v2) for unital $C^*$-algebras, and [Aznay–Chabbabi (2026), Theorem 1.1](https://arxiv.org/pdf/2611.26462v1#page=1) for unital complex semisimple Banach algebras. We credit the square-zero approximation lemma of the former work, and do not claim a new solution of that conjecture. Related results of [Mathieu–Schulz (2023)](https://arxiv.org/abs/2301.00208v1), [Gogić–Kuzma (2026)](https://arxiv.org/abs/2611.29761v1), and [Badea (2026)](https://arxiv.org/abs/2611.27850v1) concern invertibility preservation or invertibility tests on exponentials. Such hypotheses do not follow from the spectral bound: for instance the trace-adjusted map $T(a)=-a+2\tau(a)1$ sends the invertible element $p+\frac14(1-p)$ with $\tau(p)=1/3$ to a singular element. The present theorem treats the one-sided spectral inequality in the finite-factor setting.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact source questions and the related literature within the stated scope. No formalization or human review is claimed.

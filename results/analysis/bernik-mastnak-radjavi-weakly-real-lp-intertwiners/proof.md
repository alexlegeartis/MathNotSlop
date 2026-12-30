# Weakly real semigroups without real intertwiners on $L^p$ (2007)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every finite $p\ne2$, $1\le p<\infty$, we construct an irreducible weakly real semigroup of operators of rank at most one with real spectra on $L^p([0,1],\mathbb C)$ that cannot be intertwined with a real collection by a bounded injective operator, even without requiring dense range. The construction gives a closed weak real form isomorphic to real $\ell^p$ and forces every nonzero separating invariant real subspace to be its scalar multiple. This refutes the proposed extension to $L^p$ of the Hilbert-space characterization by Bernik, Mastnak and Radjavi (2007 manuscript, published 2008).

## Original question

Let $X$ be a complex Banach space. A closed real subspace $R$ is a *weak real form* if $R\cap iR=\{0\}$ and $R+iR$ is dense in $X$. It is a *real form* if $R+iR=X$. A collection of operators is weakly real (respectively, real) if it preserves such a weak real form (respectively, a real form).

For $H=L^2(\Omega,\mu;\mathbb C)$, Proposition 2.7(2) of Bernik, Mastnak and Radjavi [BMR08] characterizes weakly real collections $\mathcal C\subset B(H)$ by the existence of a real collection $\mathcal C'$ and a bounded injective dense-range operator $T$ with $\mathcal CT=T\mathcal C'$, or equivalently by the existence of such an operator $T$ for which $T(L^2(\Omega,\mu;\mathbb R))$ is invariant under $\mathcal C$. Their author-hosted manuscript (2007 date indicated by its PDF metadata), [p. 5, Question 2.8](https://cs.smu.ca/~mmastnak/papers/realsemi.pdf#page=5), asks:

> Does the result hold for $L^p$ spaces.

We refute the forward implication of Proposition 2.7(2) in both formulations. The underlying idea is to construct a weak real form whose real Banach-space type differs from that of the standard real $L^p$ space.

## Theorem

**Theorem.** For every $1\le p<\infty$, $p\ne2$, the complex space $X=L^p([0,1],\mathbb C)$ admits an irreducible weakly real semigroup $\mathcal C$ of operators of rank at most one with real spectra such that no real collection $\mathcal C'\subset B(X)$ and bounded complex-linear injection $T:X\to X$ satisfy $\mathcal CT\subset T\mathcal C'$. In particular no bounded complex-linear injection $T$ makes $T(L^p([0,1],\mathbb R))$ invariant under $\mathcal C$.

### A closed weak real form

Write $X_{\mathbb R}^{\,0}=L^p([0,1],\mathbb R)$ and partition $(0,1]$ into the intervals $I_j=(2^{-j},2^{1-j}]$, $j\ge1$. Averaging a function on each interval is a bounded projection by Jensen's inequality. Its image $E$, consisting of the partition-constant real functions, is isometric to $\ell^p(\mathbb N,\mathbb R)$ via the normalized interval indicators. Its kernel $F$ consists of functions with zero integral on every interval. Thus $X_{\mathbb R}^{\,0}=E\oplus F$ and $X=E_{\mathbb C}\oplus F_{\mathbb C}$, with bounded coordinate projections, where the subscript $\mathbb C$ denotes complexification.

There is a bounded real-linear injection $D:E\to F$ with dense range. To construct one, enumerate the $L^p$-normalized nonconstant Haar functions of all dyadic subintervals of all the $I_j$ as $(h_n)_{n\ge1}$. These real functions belong to $F$, are pairwise orthogonal in $L^2$, and each is bounded. Their finite span is dense in $F$: first truncate to finitely many original intervals, then approximate by mean-zero dyadic step functions on them. Such a step function is a linear combination of nonconstant Haar functions. Identifying $E$ with $\ell^p$, set

$$
Da=\sum_{n\ge1}2^{-n}a_nh_n,\qquad a=(a_n)\in\ell^p.
$$

Absolute convergence in $L^p$ and boundedness follow from $\sup_n|a_n|\le\|a\|_{\ell^p}$ and $\|h_n\|_p=1$. The image contains every finite Haar combination, so it is dense. For each $m$, the bounded real functional $z\mapsto (\int zh_m)/(\int h_m^2)$ takes $Da$ to $2^{-m}a_m$ by orthogonality; it is bounded also for $p=1$ since $h_m$ is bounded. This proves injectivity. Write $D_{\mathbb C}$ for the bounded injective complexification.

Define a real subspace in the above direct sum by

$$
R=\{(x+iy,Dy):x,y\in E\}.
$$

It is closed and isomorphic over $\mathbb R$ to $E\oplus E\cong\ell^p$: convergence in $X$ implies convergence of the real and imaginary parts of the first component, and continuity of $D$ gives the second component. If $(x+iy,Dy)=i(x'+iy',Dy')$, then $Dy=iDy'$ with both $Dy,Dy'$ real, so injectivity gives $y=y'=0$ and then $x=x'=0$. Hence $R\cap iR=\{0\}$.

Also $R+iR$ contains $E_{\mathbb C}\oplus\{0\}$, and for $y\in E$,

$$
(0,Dy)=(iy,Dy)-i(y,0)\in R+iR.
$$

Density of $D(E)$ in $F$ now proves that $R+iR$ is dense in $X$. Thus $R$ is a weak real form.

### A semigroup with a rigid invariant real form

For each bounded real functional $\beta\in F^*$, use its complex-linear extension $\beta_{\mathbb C}$ to define

$$
g_\beta(h,z)=\beta_{\mathbb C}(z),\qquad
f_\beta(h,z)=-(\beta D)_{\mathbb C}(h)+i\beta_{\mathbb C}(z).
$$

Both functionals are bounded and real on $R$: at $(h,z)=(x+iy,Dy)$ their values are $\beta(Dy)$ and $-\beta(Dx)$. Let $\mathcal F$ consist of all $g_\beta$ and $f_\beta$. It separates points: vanishing of every $g_\beta$ implies $z=0$, and then vanishing of every $f_\beta$ implies $D_{\mathbb C}h=0$ and hence $h=0$. Moreover,

$$
R=\{w\in X:f(w)\in\mathbb R\text{ for every }f\in\mathcal F\}.
$$

Indeed, if every $g_\beta(h,z)$ is real, then the imaginary part of $z$ is zero by real dual separation. Writing $h=x+iy$, the imaginary parts of $f_\beta(h,z)$ give $\beta(z-Dy)=0$ for every $\beta$, so $z=Dy$.

Set

$$
\mathcal C=\{r\otimes f:r\in R,\ f\in\mathcal F\},
\qquad (r\otimes f)w=f(w)r.
$$

This rank-one construction uses the framework of [BMR08, Lemma 3.4, manuscript p. 8]. Since every $f\in\mathcal F$ is real on $R$, the product $(r\otimes f)(s\otimes g)=f(s)r\otimes g$ belongs to $\mathcal C$, and every operator preserves $R$. Each has real spectrum because its only possible nonzero spectral value is $f(r)$. If a nonzero closed complex subspace $M$ is invariant, choose $0\ne w\in M$ and $f\in\mathcal F$ with $f(w)\ne0$. Then $f(w)R\subset M$; complex linearity and density of $R+iR$ give $M=X$. Thus $\mathcal C$ is irreducible and weakly real.

The crucial property is that **every nonzero invariant real linear subspace $S$ satisfying $S\cap iS=\{0\}$ equals $cR$ for some nonzero complex scalar $c$**, even when $S$ is not assumed closed. Choose $0\ne s_0\in S$ and $f_0\in\mathcal F$ with $c=f_0(s_0)\ne0$. Invariance gives $cR\subset S$. For any $s\in S$, $f\in\mathcal F$ and $r\in R$, we likewise have $f(s)r\in S$. If $f(s)/c=a+ib$ with real $a,b$ and $b\ne0$, then for a nonzero $r\in R$,

$$
i\,cr=b^{-1}(f(s)r-a\,cr)\in S.
$$

Since $cr\in S$, this contradicts $S\cap iS=\{0\}$. Thus $f(s)/c$ is real for every $f\in\mathcal F$, and the displayed characterization of $R$ implies $s/c\in R$. Therefore $S=cR$.

### The Banach-space obstruction

We use the classical fact that real $L^p[0,1]$ cannot embed isomorphically into real $\ell^p$ when $p\ne2$. Here is a short argument that covers every finite $p\ge1$.

The independent Rademacher functions $(r_n)$ form a weakly null sequence in real $L^p$. In fact, for every dual function $v\in L^q$ (including $q=\infty$ when $p=1$), one has $v\in L^1$. Approximate $v$ in $L^1$ by a dyadic step function $v_m$ depending on the first $m$ binary digits. Then $\int r_nv_m=0$ for $n>m$ and $|\int r_n(v-v_m)|\le\|v-v_m\|_1$.

Suppose $B:L^p([0,1],\mathbb R)\to\ell^p(\mathbb N,\mathbb R)$ is an isomorphic embedding. The weakly null vectors $b_n=Br_n$ are coordinatewise null, bounded in norm, and have norms at least $\delta>0$. Choose a subsequence $(b_{n_j})$ and disjoint successive finite coordinate blocks by first making the initial segment of the next vector small and then truncating its tail. This gives block vectors $d_j$ with $\|b_{n_j}-d_j\|_p\le\varepsilon_j$, where $\varepsilon_j<\delta/2$ and $\sum_j\varepsilon_j<\infty$. Consequently

$$
\Big\|\sum_{j=1}^N d_j\Big\|_p^p
=\sum_{j=1}^N\|d_j\|_p^p\asymp N.
$$

The bounded total approximation error implies $\|\sum_{j=1}^N b_{n_j}\|_p\asymp N^{1/p}$ as $N\to\infty$. But Khintchine's inequality [H81] gives $\|\sum_{j=1}^N r_{n_j}\|_p\asymp_p\sqrt N$. Since $B$ is bounded above and below, the two growth rates must agree, impossible when $p\ne2$.

### Nonexistence of an intertwiner

Suppose now that $\mathcal C T\subset T\mathcal C'$ for a bounded complex-linear injection $T:X\to X$ and a real collection $\mathcal C'$ preserving a real form $R'$. Then $S=T(R')$ is a nonzero invariant real linear subspace with $S\cap iS=\{0\}$, by injectivity and complex linearity of $T$. Our rigidity result gives $S=cR$, which is closed. The restriction $T:R'\to cR$ is therefore a bounded real-linear bijection of Banach spaces; by the bounded inverse theorem, $R'\cong\ell^p$ over $\mathbb R$.

Because $R'$ is a real form, the bounded real-linear map $(x,y)\mapsto x+iy$ from $R'\oplus R'$ onto the underlying real space of $X$ is bijective. Its inverse is bounded. It follows that the underlying real space of $X$ is isomorphic to $\ell^p\oplus\ell^p\cong\ell^p$. In particular the standard real $L^p[0,1]$ would embed isomorphically into real $\ell^p$, which is impossible by the preceding argument.

If instead one merely assumes that $T(X_{\mathbb R}^{\,0})$ is invariant under $\mathcal C$, the same argument applies with $R'=X_{\mathbb R}^{\,0}$: its image is $cR$ and the restriction of $T$ is an isomorphism onto $cR\cong\ell^p$, again impossible. Dense range was not needed for either contradiction. This proves the theorem.

## Related work and scope

The existence of a weak real form on a separable Banach space follows from the biorthogonal-system theorem of Ovsepian and Pełczyński [OP75], as noted in [BMR08, manuscript p. 4, Theorem 2.3]. The source's Lemma 3.4 establishes scalar containment for closed invariant weak real forms of a rank-one semigroup, and Section 3.4 gives a weakly real nonreal semigroup on Hilbert space. Proposition 4.10 gives an injective dense-range transfer on Hilbert space using the isomorphism of its real forms and weak real forms. The present construction uses the rank-one mechanism but produces a weak form of the wrong real Banach-space type. Its explicit dual description forces equality for all separating invariant real subspaces, even if they are not initially known to be closed. The later paper of Mastnak and Radjavi [MR17] concerns realizability of finite-dimensional matrix semigroups and ring commutators.

This is a negative answer to the single general extension question 2.8, already for each finite $p\ne2$. We do not claim a characterization of all weakly real collections or other directions of Proposition 2.7 for general Banach spaces.

## References

- [BMR08] J. Bernik, M. Mastnak and H. Radjavi. *Realizing irreducible semigroups and real algebras of compact operators*. Journal of Mathematical Analysis and Applications 348(2), 692–707 (2008). [doi:10.1016/j.jmaa.2008.08.002](https://doi.org/10.1016/j.jmaa.2008.08.002); [Realizing irreducible semigroups and real algebras of compact operators (author manuscript, 2007)](https://cs.smu.ca/~mmastnak/papers/realsemi.pdf).
- [OP75] R. Ovsepian and A. Pełczyński. *On the existence of a fundamental total and bounded biorthogonal sequence in every separable Banach space, and related constructions of uniformly bounded orthonormal systems in L²*. Studia Mathematica 54, 149–159 (1975). [doi:10.4064/sm-54-2-149-159](https://doi.org/10.4064/sm-54-2-149-159).
- [H81] U. Haagerup. *The best constants in the Khintchine inequality*. Studia Mathematica 70, 231–283 (1981). [doi:10.4064/sm-70-3-231-283](https://doi.org/10.4064/sm-70-3-231-283).
- [MR17] M. Mastnak and H. Radjavi. *Matrix semigroups whose ring commutators have real spectra are realizable*. Semigroup Forum 95, 51–65 (2017). [doi:10.1007/s00233-016-9797-6](https://doi.org/10.1007/s00233-016-9797-6); [arXiv:1509.04970](https://arxiv.org/abs/1509.04970).

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.

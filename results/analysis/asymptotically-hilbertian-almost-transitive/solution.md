# Almost transitive renormings of asymptotically Hilbertian spaces (2020)

**Alexey Kravatskiy** · 16 December 2026

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Abstract

We answer Problem 5.11 of Cabello Sánchez, Ferenczi and Randrianantoanina. The weak Hilbert space $T^{(2)}$, the $2$-convexification of Tsirelson’s space, admits no equivalent almost transitive norm. More generally, a separable asymptotically Hilbertian Banach space admits such a norm if and only if it is isomorphic to a Hilbert space. The key step shows that every finite-dimensional subspace of a separable reflexive almost transitive space embeds almost isometrically into every finite-codimensional subspace.

## 1. The question

A Banach space is *almost transitive* if the orbit of each unit vector under its group of surjective linear isometries is norm dense in the unit sphere. Cabello Sánchez, Ferenczi and Randrianantoanina asked for a weak Hilbert space, an asymptotically Hilbertian space, or a near Hilbert space with no equivalent almost transitive norm [2, Problem 5.11].

A Banach space $X$ is *asymptotically Hilbertian* if there is a constant $C\ge 1$ such that for each $n\ge 1$, some closed finite-codimensional subspace $Y_n\subseteq X$ has the following property: every $n$-dimensional subspace of $Y_n$ has Banach–Mazur distance at most $C$ from $\ell_2^n$. This concerns all $n$-dimensional subspaces of $Y_n$, not only spans of disjoint or successive vectors.

**Theorem 1.** A separable asymptotically Hilbertian Banach space, over either field, admits an equivalent almost transitive norm if and only if it is isomorphic to a Hilbert space.

## 2. Finite-codimensional subspaces

**Lemma 2.** Let $X$ be separable, reflexive and infinite dimensional with an almost transitive norm. For every finite-dimensional $E\subset X$, every closed finite-codimensional $Y\subseteq X$, and every $\varepsilon>0$, there is a linear embedding $u:E\to Y$ with $\|u\|\|u^{-1}\|<1+\varepsilon$.

**Proof.** Let $G$ be the full group of surjective linear isometries of $X$. Fix a basis $x_1,\ldots,x_n$ of $E$ and let $G$ act diagonally on $X^n$. No nonzero tuple has a relatively norm compact orbit: the projection to any nonzero coordinate would give a relatively norm compact orbit of a nonzero vector in $X$, whereas its closure is an entire sphere.

The Jacobs–de Leeuw–Glicksberg decomposition for bounded groups on separable reflexive spaces [4, Theorem 4.10(b), p. 1798] gives a sequence $g_j\in G$ with $(g_jx_1,\ldots,g_jx_n)$ converging weakly to zero in $X^n$. The decomposition applies to the diagonal group without any amenability assumption and gives convergence along group elements themselves.

Take a bounded projection $Q$ onto a finite-dimensional complement of $Y$, with kernel $Y$. Each $Qg_jx_i$ converges in norm to zero, so $\eta_j=\|Qg_j|_E\|\to0$. For $u_j=(I-Q)g_j|_E:E\to Y$ we have $\big|\|u_jx\|-\|x\|\big|\le \eta_j\|x\|$ on $E$. Hence for large $j$, $u_j$ is an embedding of distortion at most $(1+\eta_j)/(1-\eta_j)<1+\varepsilon$. $\square$

**Proof of Theorem 1.** The finite-dimensional case is immediate. Asymptotically Hilbertian spaces are superreflexive [8, Chapter 14, pp. 220, 222; 6, proof of Proposition 2.4(a)]. The asymptotically Hilbertian property is preserved under equivalent norms, with the constant increased by at most the distortion of the identity. Use the almost transitive norm and denote its asymptotically Hilbertian constant by $C$.

For each $n$-dimensional $E\subset X$, Lemma 2 embeds $E$ with arbitrarily small distortion into the corresponding $Y_n$. Thus $d(E,\ell_2^n)\le C$. For each finite-dimensional $E$ choose an inner product $b_E$ with $\|x\|^2\le b_E(x,x)\le (C+1)^2\|x\|^2$ on $E$. Extend $b_E(x,y)$ by zero when either argument is outside $E$. Along the directed set of finite-dimensional subspaces, the compact product of bounded scalar disks gives a pointwise convergent subnet. Every finite set of vectors eventually belongs to $E$, so the limit is an inner product satisfying the same norm bounds. Conversely, a Hilbert norm is transitive, hence almost transitive. $\square$

**Corollary 3.** The $2$-convexification $T^{(2)}$ of Tsirelson’s space is a weak Hilbert space with no equivalent almost transitive norm.

**Proof.** Johnson’s construction [5] yields the separable weak Hilbert space $T^{(2)}$, which does not contain an isomorphic copy of $\ell_2$ [1, p. 1293; 8, Chapter 13]. Every weak Hilbert space is asymptotically Hilbertian: the weak Hilbert property implies property (H), which gives the finite-codimensional conclusion [8, Proposition 14.2 and Theorem 14.4]. Theorem 1 applies. $\square$

Morales and Suárez constructed a nontrivial twisted Hilbert space $Z(\mathcal J)$ which is asymptotically Hilbertian but not weak Hilbert [7, Theorem 1]. It also admits no equivalent almost transitive norm. The theorem uses asymptotic Hilbertianity, not merely the type and cotype bounds in the definition of near Hilbert spaces.

Johnson’s result on homogeneous asymptotically Hilbertian spaces, recorded by Casazza [3, Theorem 3.3 and Section 4], uses *homogeneous* to mean isomorphic to every infinite-dimensional subspace. Here the finite-dimensional transfer comes from almost transitivity.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the proof, check the references, and prepare the manuscript.

## References

1. S. A. Argyros, K. Beanland and T. Raikoftsalis, [*A weak Hilbert space with few symmetries*](https://www.numdam.org/item/CRMATH_2010__348_23-24_1293_0.pdf#page=1), C. R. Math. Acad. Sci. Paris **348** (2010), 1293–1296.
2. F. Cabello Sánchez, V. Ferenczi and B. Randrianantoanina, [*On Mazur rotations problem and its multidimensional versions*](https://www.ime.usp.br/~ferenczi/cfr.pdf#page=46), São Paulo J. Math. Sci. **16** (2022), 406–458, Problem 5.11, p. 451; [first preprint, 2020](https://arxiv.org/pdf/2012.08344v1#page=46).
3. P. G. Casazza, [*Some questions arising from the homogeneous Banach space problem*](https://arxiv.org/pdf/math/9205207#page=10), Contemp. Math. **144** (1993), 35–52.
4. V. Ferenczi and C. Rosendal, [*On isometry groups and maximal symmetry*](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=28), Duke Math. J. **162** (2013), 1771–1831.
5. W. B. Johnson, [*A reflexive Banach space which is not sufficiently Euclidean*](https://doi.org/10.4064/sm-55-2-201-205), Studia Math. **55** (1976), 201–205.
6. W. B. Johnson, J. Lindenstrauss and G. Schechtman, [*Banach spaces determined by their uniform structures*](https://arxiv.org/pdf/math/9701203#page=10), Geom. Funct. Anal. **6** (1996), 430–470.
7. D. Morales and J. Suárez de la Fuente, [*Some more twisted Hilbert spaces*](https://arxiv.org/pdf/2012.06411#page=8), Ann. Fenn. Math. **46** (2021), 819–837.
8. G. Pisier, [*The volume of convex bodies and Banach space geometry*](https://doi.org/10.1017/CBO9780511662454), Cambridge Tracts in Mathematics 94, Cambridge University Press, 1989.

# The question

The *midset* of distinct $p,q$ consists of all $z$ with $d(z,p)=d(z,q)$. There is no requirement that $z$ lie on a shortest path from $p$ to $q$. Itō, Ohta and Ono (Itō, Ohta, and Ono 1999) found compatible metrics with unique midsets on the Cantor set and the space of irrationals. They also asked for a realization using an ambient ordinary metric:

> “Is there a subspace $X$ of $\mathbb R^n$ or the Hilbert space” with one of these two topologies for which “the metric inherited from the usual metric has the UMP”? *Itō–Ohta–Ono (Itō, Ohta, and Ono 1999), as restated in Hattori, Question 4 (Hattori 2002, 157); see also Kitai, Question 4.1 (Kitai 2005, 36).*



**Theorem 1**. *There are bounded closed subsets of real $\ell^2$, one homeomorphic to Cantor space and the other to Baire space, with the following property: for each distinct pair exactly one point of the subset is equidistant from it, and that point completes the pair to an equilateral triangle.*



This answers the Hilbert-space alternative for both topologies. The existence of such examples in finite Euclidean dimensions $n\ge2$ is not asserted.

# Linear tests encoded by chord distances

Let $A$ be either the discrete field $\mathbb F_3$ or the countably infinite discrete group $\bigoplus_{k\ge1}\mathbb F_3$. Set $G=A^\mathbb N$ in the product topology. Thus an element of $G$ is a sequence of rows; in the second case each individual row is a finitely supported scalar sequence. The first product is Cantor space by the characterization of nonempty perfect zero-dimensional compact metrizable spaces. The second is Baire space since $A$ is countably infinite and discrete.

List the following countable family of additive maps as $T_j:G\to S_j$, $j\ge1$:

- all finite $\mathbb F_3$-linear combinations of the individual scalar entries, with $S_j=\mathbb F_3$;

- each full row projection $x\mapsto x_n$, with $S_j=A$.

In the Baire case the row projections distinguish discrete rows, not just individual entries that happen to be inspected. All the tests are continuous. In the countable real Hilbert sum $\mathcal H=\bigoplus_{j\ge1}\ell^2(S_j)$ let $e_s$ denote the standard basis vector of the indicated summand and put $$F(x)=\bigoplus_{j\ge1}3^{-j/2}e_{T_jx}.$$ Thus $\|F(x)\|^2=1/2$ and $$\label{bits}
 \|F(x)-F(y)\|^2
       =2\sum_{j\ge1}3^{-j}\,\mathbf1_{\{T_j(x-y)\ne0\}} .$$ At the first differing digit $j$, the coefficient $3^{-j}$ exceeds the sum $\sum_{k>j}3^{-k}=3^{-j}/2$ of the remaining coefficients. Thus two distances agree precisely when all their digits agree.



*Proof of Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.* First, $F$ is injective by the row tests and continuous by continuity of each test and the uniform tail estimate in <a href="#bits" data-reference-type="eqref" data-reference="bits">[bits]</a>. Distinct values of a fixed row whose test has index $j$ force squared distance at least $2\cdot 3^{-j}$. Thus the inverse on the image is continuous. A Cauchy sequence in the image stabilizes in each full row. Its resulting sequence of row values belongs to $G$, and continuity gives convergence to its image. Hence the image is closed in $\mathcal H\cong\ell^2$.

Now fix $p\ne q$ in $G$. Suppose $F(z)$ is equidistant from $F(p),F(q)$ and put $u=z-p$ and $v=z-q$. By <a href="#bits" data-reference-type="eqref" data-reference="bits">[bits]</a>, a finite scalar form vanishes on $u$ if and only if it vanishes on $v$. Neither vector can be zero: individual scalar coordinate tests would force the other to be zero as well. Choose a scalar coordinate $i$ with $u_i\ne0$, so $v_i\ne0$. At each scalar coordinate $h$, apply the finite form $w\mapsto u_iw_h-u_hw_i$. It vanishes on $u$, hence also on $v$. We obtain $v=(v_i/u_i)u$. As $u\ne v$ and the only nonzero scalars are $\pm1$, we must have $v=-u$. Therefore $z=-p-q$.

Conversely, take $z=-p-q$. Then $z-p=p-q$ and $z-q=q-p$ in characteristic three. Every additive test vanishes on a vector exactly when it vanishes on its negative. Formula <a href="#bits" data-reference-type="eqref" data-reference="bits">[bits]</a> shows that all three chord lengths are equal. This proves both existence and uniqueness. ◻



# Why the real line cannot suffice



**Proposition 1**. *A nontrivial completely metrizable subspace $E$ of the ordinary real line with unique midsets contains the interior of its interval closure. In particular it cannot be homeomorphic to Cantor or Baire space.*





*Proof.* The only possible equidistant point in $\mathbb R$ is the arithmetic midpoint. Iterating midpoint closure gives all dyadic interpolants, so $J=\overline E$ is an interval. Complete metrizability makes $E$ a dense $G_\delta$ in $J$. For $t\in\operatorname{int}J$ choose a nonempty open interval $I$ about $t$ symmetric under reflection $s\mapsto2t-s$ and contained in $J$. Both $E\cap I$ and its reflection are comeager in $I$. They intersect off $t$, making $t$ the midpoint of two distinct members of $E$. Hence $t\in E$. Neither Cantor nor Baire space contains a nondegenerate interval. ◻



# Related Work

The graph-coloring construction of Itō, Ohta and Ono (Itō, Ohta, and Ono 1999) supplies compatible uniquely bisecting metrics on countable products of discrete spaces of cardinal at most continuum. Compatibility alone does not prescribe Hilbert chord lengths. Kitai (Kitai 2005, Remark 4.1) also recalls their planar example for the disjoint sum of the rationals and irrationals, a different topological type. Here orthogonal basis vectors realize a weighted sum of discrete tests as a squared chord length; the full family of scalar tests turns equality of such lengths into proportionality in $\mathbb F_3$.

# AI Usage

OpenAI Dot’s research agent designed the ternary test construction, proved closedness and uniqueness, and derived the real-line obstruction.

# AI Reviewers

A separate OpenAI Dot agent checked the source question, the abstract-metric precedent, separation of proportionality classes by finite tests, the discrete-row topology, and the obstruction for Polish subspaces of the real line. No human review or Lean formalization is claimed.





Hattori, Yasunao. 2002. “Special Metrics.” In *Proceedings of the Ninth Prague Topological Symposium (2001)*, 155–64. Topology Atlas. <https://ftp5.gwdg.de/pub/EMIS/proceedings/TopoSym2001/15.pdf>.





Itō, Munehiko, Haruto Ohta, and Jin Ono. 1999. “A Graph-Theoretic Approach to the Unique Midset Property of Metric Spaces.” *Journal of the London Mathematical Society* 60 (2): 353–65. <https://doi.org/10.1112/S0024610799007887>.





Kitai, Yuri. 2005. “Unique Midpoint Property in Metrizable Spaces: A Survey.” *Memoirs of the Faculty of Science and Engineering, Shimane University, Series B* 38: 31–38. <https://www.math.shimane-u.ac.jp/memoir/38/KITAI.pdf>.





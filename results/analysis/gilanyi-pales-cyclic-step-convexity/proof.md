# Questions and result

Fix $n\ge2$ and $t=(t_1,\ldots,t_n)\in(0,\infty)^n$. Let $f:I\to\mathbb R$ on a nondegenerate interval. The $t$-test is $$[x,x+ht_1,\ldots,x+h(t_1+\cdots+t_n);f]\ge0$$ whenever $h>0$ and all the nodes belong to $I$. Brackets denote the ordinary divided difference of order $n$. Cyclic $t$-convexity tests all cyclic shifts of the tuple; symmetric $t$-convexity tests all permutations. After establishing equivalence for positive rational tuples, Gilányi and Páles ask:

> “It is an open problem if this remains valid without assuming the rationality of $t_1,\ldots,t_n$.” *Gilányi and Páles (2008), p. 281 (Gilányi and Páles 2008).*

The preceding paragraph of the same source asks whether cyclic and symmetric convexity are localizable. This is distinct from the question about characterizations by generalized derivatives.



**Theorem 1**. *Cyclic and symmetric $t$-convexity coincide for every positive tuple $t$. Both properties are local: if every $x\in I$ has a relative interval neighborhood on which the property holds, then it holds on $I$.*



The case $n=1$ merely says that monotonicity on an interval is local.

# Continuous coordinates on a rational slice

Write $J$ for the interior of $I$. Fix $b\in\mathbb R$, $h>0$, set $E=\operatorname{span}_{\mathbb Q}\{ht_1,\ldots,ht_n\}$, and choose a rational basis of $E$ from these positive generators. In coordinates the inclusion $E\hookrightarrow\mathbb R$ is the restriction to $\mathbb Q^d$ of a nonzero real linear functional $\ell:\mathbb R^d\to\mathbb R$. Write $v_i\in\mathbb Q^d$ for the coordinates of $ht_i$. Start with $F(q)=f(b+\ell(q))$ on the rational points of the open slab $U=\{u:b+\ell(u)\in J\}$.



**Lemma 1**. *If $f$ is cyclically $t$-convex, $F$ has a unique continuous extension to $U$.*





*Proof.* By (Gilányi and Páles 2008, Theorem 3.2), cyclic $t$-convexity implies every test with positive rational step ratios. Hence on each coordinate line through rational points all divided differences of order $n$ on rational abscissae are nonnegative: positive coordinate increments have positive physical length.

Here are explicit interior bounds. Work in a rational box with a larger concentric box inside $U$. In each coordinate choose $n$ fixed rational anchors in the larger interval but outside the smaller one, first all to the left, then $n-1$ on the left and one to the right. If $P$ interpolates the values at the anchors, the divided difference on the anchors and an interior $s$ is $(F(s)-P(s))/\prod_a(s-a)\ge0$. The two choices give opposite bounds. On the smaller interval all interpolation coefficients are uniformly bounded. Thus $|F(s)|$ is bounded by a fixed constant times the largest absolute anchor value. Iterating this in all coordinates bounds $|F|$ on a rational box by finitely many values on a larger rational grid.

After shrinking the box again, fix $n-1$ rational exterior anchors and take their interpolation polynomial $P$ (degree at most $n-2$) and $Q(s)=\prod_a(s-a)$. For $s<u$ in the smaller interval the divided difference with these anchors is $$\frac{(F(u)-P(u))/Q(u)-(F(s)-P(s))/Q(s)}{u-s}\ge0 .$$ Choose all anchors on the left for one bound and one on the right, with the others on the left, for the opposite bound. On the smaller interval $Q$ is bounded away from zero, its derivative is bounded, and $P,P'$ are bounded uniformly by the preceding bound on all function values in the larger box. Rearranging gives $|F(u)-F(s)|\le C|u-s|$, uniformly in the remaining rational coordinates. Joining points by successive coordinate segments gives a locally Lipschitz extension by density. ◻



# Periodic tests remove the extra dimensions



**Lemma 2**. *The continuous extension in Lemma <a href="#reg" data-reference-type="ref" data-reference="reg">1</a> is constant on each fiber of $\ell$. Thus $f$ on $(b+E)\cap J$ is the restriction of a continuous real function on $J$.*





*Proof.* Fix a cyclic shift of the $v_i$, denote its successive cumulative vectors by $u_0=0,u_1,\ldots,u_n$, and write $s_j=\ell(u_j)$. Put $d_j=1/\prod_{k\ne j}(s_j-s_k)$. In any rational translate and positive rational scaling of this mesh, cyclicity gives $\sum_j d_jF(a+\lambda u_j)\ge0$ for $a\in\mathbb Q^d$ and positive rational $\lambda$. The omitted divided-difference scale is $\lambda^{-n}$. Continuity gives the same inequality at any real base $a$ and real scale $\lambda>0$ when the nodes lie in $U$.

Mollify $F$ on interior balls. The same inequalities hold for $F_\varepsilon$ for sufficiently small $\lambda$, since they are invariant under translation and convolution uses a nonnegative kernel. At a fixed base point let $g=DF_\varepsilon(a)$. As $\sum_jd_j=0$, division by $\lambda$ and passage to the limit give $\sum_jd_j g(u_j)\ge0$ for every cyclic shift.

Form physical nodes $s_i$ for $i\in\mathbb Z$ by repeating the increments $\ell(v_1),\ldots,\ell(v_n)$, and data $p_i$ by repeating the increments $g(v_1),\ldots,g(v_n)$. Every consecutive divided difference of order $n$ is nonnegative by the preceding inequalities. Set $c=\sum_jg(v_j)/\sum_j\ell(v_j)$. The corrected data $z_i=p_i-cs_i$ are periodic, and subtracting an affine function preserves the inequalities since $n\ge2$. All consecutive divided differences $D_i^k=[s_i,\ldots,s_{i+k};z]$ are periodic in $i$. Because $$D_{i+1}^{k-1}-D_i^{k-1}=(s_{i+k}-s_i)D_i^k ,$$ nonnegativity for $k=n$ implies $D^{n-1}$ is constant. A constant $D^k$ for $k\ge1$ is zero: sum this identity over one period, using positivity of the spacings. Descending in $k$ gives constant $z_i$. Thus $g(v_i)=c\ell(v_i)$ for all $i$. Since the $v_i$ span $\mathbb R^d$, $g=c\ell$.

Consequently $F_\varepsilon$ is constant along every fiber segment in the interior ball of convolution; passing to the locally uniform limit gives the same for $F$. The whole fiber is convex, hence connected, giving the factorization. The factor is continuous, since $\ell$ has a continuous linear right inverse. ◻



# Permutations, boundaries and localization



*Proof of Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.* Take any permuted mesh with endpoints $a<b'$. All its nodes lie in $a+E$ for the original scale $h$. By Lemma <a href="#factor" data-reference-type="ref" data-reference="factor">2</a>, the interior data there depend continuously on the physical coordinate. Approximate each interior node by $a+q_j(b'-a)$ with rational $0<q_1<\cdots<q_{n-1}<1$, retaining both endpoints exactly. These rational-ratio divided differences are nonnegative by (Gilányi and Páles 2008, Theorem 3.2). Continuity at the interior nodes gives the desired inequality. No endpoint continuity was used.

Now assume only local cyclic convexity. On each relative neighborhood the preceding slice argument applies to the same $a+E$. The continuous factors agree on overlaps in $J$ because $a+E$ is dense there. Therefore the interior data still admit a single continuous factor. Any rational-ratio mesh on $[a,b']$ belongs to a uniform subdivision of that segment. Refine the subdivision until each $n+1$ consecutive fine nodes lie in a single cyclic-convex neighborhood, using a Lebesgue number for a finite open cover. Every such consecutive divided difference is nonnegative by the local rational-ratio implication. The divided difference of the original submesh is a nonnegative combination of consecutive ones by the refinement identity (Gilányi and Páles 2008, Lemma 3.1). This gives global nonnegativity on every rational-ratio mesh. The fixed-endpoint approximation proves the full conclusion as before. ◻



# The field of admissible ratios in the polynomial system

Let $\mathcal C_f$ be the set of positive $n$-tuples on which $f$ passes all cyclic tests. Assume $\mathcal C_f\ne\varnothing$. Then all rational-ratio tests hold by (Gilányi and Páles 2008, Theorem 3.2). Define $K$ to be the set of reals $r$ such that, for every $u\ne0$ and $b\in\mathbb R$, $f$ restricted to $(b+u(\mathbb Q+\mathbb Qr))\cap J$ is the restriction of a continuous real function on $J$.



**Theorem 2**. *$K$ is a subfield of $\mathbb R$, and $\mathcal C_f=\mathbb R_+(K\cap(0,\infty))^n$.*





*Proof.* The proof of Lemma <a href="#reg" data-reference-type="ref" data-reference="reg">1</a> applies to any finite-dimensional rational subspace $E$ (choose a basis of positive elements). Denote the coordinate vector of $w\in E$ by $v_w$. If $r\in K$ and $u,ru\in E$, the continuous extension $F$ for any coset $b+E$ is locally constant along $v_{ru}-rv_u$. Indeed in the real span of $v_u,v_{ru}$ through any rational base point, the rationally parametrized values agree with a single continuous function of $\ell$. By density the same holds on the whole plane in the slab. Approximation of arbitrary base points by rational ones proves the period assertion everywhere (for segments inside the slab). Conversely, such constancy when $E=\operatorname{span}_{\mathbb Q}\{u,ru\}$ gives the defining property for this $b,u,r$, because those directions span the kernel of $\ell$ there. When $r$ is rational the kernel is zero; in particular $\mathbb Q\subseteq K$.

For $r,s\in K$, take $E=\operatorname{span}_{\mathbb Q}\{u,ru,su\}$. The sum of the two period directions is $v_{(r+s)u}-(r+s)v_u$. Local constancy in two directions implies local constancy in their span, so $r+s\in K$. Negation is immediate. In the span of $u,su,rsu$, add the direction $v_{rsu}-r v_{su}$ to $r(v_{su}-s v_u)$; this proves closure under products (the case $s=0$ is trivial). For $r\ne0$, replace $u$ by $u/r$ and multiply its period by $-1/r$ to get the period for $1/r$. Thus $K$ is a field.

If $t\in\mathcal C_f$, Lemma <a href="#factor" data-reference-type="ref" data-reference="factor">2</a> applied at arbitrary scale yields $t_i/t_1\in K$ by restriction to the two-generator slices (for negative $u$ change its sign). Conversely if all $t_i/t_1\in K$, the vectors $v_i-(t_i/t_1)v_1$ span the kernel of $\ell$ on the realified increment space. The period assertion gives fiber constancy. Fixed-endpoint rational approximation as above proves all permuted tests. ◻



This proves the field statement discussed in (Páles and Székelyné Radácsi 2016, 7 of the preprint) for the standard polynomial system in every order. The question there also concerns general positive Chebyshev systems; we do not claim that broader result.

# A lower derivative on meshes generated by the tuple

Put $V=\operatorname{span}_{\mathbb Q}\{t_1,\ldots,t_n\}$. Call an increasing mesh admissible if its gaps belong to a common dilate $hV$, $h>0$. For $p\in I$, define an extended-real lower derivative by $$\begin{aligned}
 \underline D_t^n f(p)&=\lim_{\delta\downarrow0}\inf
 \big\{[x_0,\ldots,x_n;f]:\\
 &\qquad x_j\in I,\ x_0\le p\le x_n,\ x_n-x_0<\delta,\\
 &\qquad (x_0,\ldots,x_n)\ \mathrm{admissible}\big\}.
 \end{aligned}$$ Cyclic $t$-convexity is equivalent to $\underline D_t^n f(p)\ge0$ at every $p\in I$. Indeed Lemma <a href="#factor" data-reference-type="ref" data-reference="factor">2</a> and the endpoint-fixed rational approximation establish nonnegativity on every admissible mesh, not only permutations of $t$. For the converse, divide each gap of an admissible mesh into $2n$ equal parts. Each fine step still belongs to $hV$. Some consecutive fine divided difference of order $n$ is at most the initial one by the refinement identity (Gilányi and Páles 2008, Lemma 3.1) (its coefficients sum to one, as seen by testing $x^n$). The interval for those consecutive nodes has diameter at most half the original diameter. Iterating gives nested intervals with a common point $p$ and shrinking admissible meshes on which the divided differences are at most the original one. Thus $\underline D_t^n f(p)$ is at most that original value. This is a derivative test on the rational span of the prescribed tuple, not a limit restricted to the original tuple alone.

# Related Work

The rational-ratio implication and the divided-difference refinement lemma are prior (Gilányi and Páles 2008). Páles and Székelyné Radácsi (Páles and Székelyné Radácsi 2016) extended the rational-ratio implication to Chebyshev systems and established localization in particular for two prescribed steps. We address ordinary polynomial divided differences in all orders with arbitrary positive real steps. We do not assert the corresponding statements for arbitrary Chebyshev systems; the derivative above uses the rational span of the mesh, not a single prescribed ordering.

# AI Usage

OpenAI Dot developed the rational-slice and periodic first-variation argument, checked the cited primary statements, and drafted the note.

# AI Reviewers

An independent OpenAI Dot agent checked the rational-coordinate bounds, periodic recursion, endpoint and localization arguments, subfield criterion and rational-span derivative. No human or formal verification is claimed.





Gilányi, Attila, and Zsolt Páles. 2008. “On Convex Functions of Higher Order.” *Mathematical Inequalities & Applications* 11 (2): 271–82. <https://doi.org/10.7153/mia-11-19>.





Páles, Zsolt, and Éva Székelyné Radácsi. 2016. “Characterizations of Higher-Order Convexity Properties with Respect to Chebyshev Systems.” *Aequationes Mathematicae* 90 (1): 193–210. <https://doi.org/10.1007/s00010-015-0377-8>.





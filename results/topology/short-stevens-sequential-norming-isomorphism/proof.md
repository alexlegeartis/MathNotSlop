# An isomorphism criterion for sequentially normed groups (2010)

Alexey Kravatskiy

Research led by OpenAI Dot.

## The question

Short–Stevens (2010/2011), Section 5, p. 364: for a given sequential-norming triple, which other triples with the same rate sequence define isomorphic topological groups? The primary source was published electronically on 24 October 2010 and in *Topology Proceedings* 37 (2011), 349–366; see [p. 364](http://topology.nipissingu.ca/tp/reprints/v37/tp37021.pdf#page=17), following Theorem 5.3. An earlier one-dimensional version appeared in [their AMS abstract received 29 September 2005](https://jointmathematicsmeetings.org/meetings/national/jmm-archive/1014-22-1636.pdf).

A homomorphism between groups on real vector spaces defined by sequential-norming triples is continuous exactly when it is a real linear map $A$ and its values on the source generators satisfy $\sup_i\mu(Av_i)/p_i<\infty$. Such maps are globally Lipschitz. Applying the criterion to an invertible matrix and its inverse characterizes topological isomorphism by finite inequalities at each generator index. Every prescribed triple has a same-rate, locally isometric counterpart that is not isomorphic as a topological group.

## Definitions and theorem

Write $\|\cdot\|$ for the Euclidean norm. An SNT on $\mathbb R^n$ consists of nonzero vectors $v_i$ with nondecreasing norms, positive nonincreasing $p_i\to0$, and
$$
 a_v=\inf_{i\geq1}\frac{p_{i+1}\|v_{i+1}\|}{\|v_i\|}>0 .
$$
The invariant groupnorm from Stevens (1982, Proposition 4.1), restated in Short–Stevens (2011, Proposition 2.2, p.352), is
$$
 \nu(x)=\inf_{c\in\mathbb Z^{(\mathbb N)}}\left\{
  \sum_i |c_i|p_i+\left\|x-\sum_i c_iv_i\right\|\right\},
$$
where the integer sequences have finite support. In particular $\nu\leq\|\cdot\|$ and $\nu(v_i)\leq p_i$. Analogously define $\mu$ from $u_j,q_j$ on $\mathbb R^m$.

### Theorem
 A homomorphism $f:(\mathbb R^n,\nu)\to(\mathbb R^m,\mu)$ is continuous if and only if it is a real linear transformation $A$ and
$$
 \sup_i\frac{\mu(A v_i)}{p_i}<\infty. \tag{1}
$$
Every such map is globally Lipschitz for the given groupnorm metrics. In particular equal-dimensional groups are topologically isomorphic exactly when there exists $A\in GL_n(\mathbb R)$ satisfying (1) and
$$
 \sup_j\frac{\nu(A^{-1}u_j)}{q_j}<\infty. \tag{2}
$$
For $A=I$ this characterizes equality (and each direction individually characterizes one-sided comparison) of the topologies without requiring that the two rate sequences coincide.

The conditions (1) and (2) are explicit small-representation tests; one need not test continuity on arbitrary sets. More precisely, for a fixed $A$, (1) holds iff for some $C>0$ and every sufficiently large $i$ there exist finite-support integers $c_j^{(i)}$ such that
$$
 \sum_j |c_j^{(i)}|q_j+
 \left\|Av_i-\sum_jc_j^{(i)}u_j\right\|< C p_i. \tag{3}
$$
For all large $i$ it suffices to check finitely many choices: one need only use the indices $\|u_j\|\leq 2(\|Av_i\|+Cp_i)$ and coefficients $|c_j^{(i)}|<Cp_i/q_j$. The symmetric criterion applies to (2). Thus a proposed matrix and bound can be checked index by index through purely Euclidean finite inequalities, rather than a reformulation as equality of unspecified topologies. No finite global decision algorithm for arbitrary infinite real sequences is claimed.

### A local additivity lemma

We make the short-representation mechanism explicit. This is closely related to Stevens (1982), Lemma 4.2, quoted in Short–Stevens (2004), Lemma 4. The 2003 author preprint of Short–Stevens (2004), Lemma 13 and Proposition 14, uses uniqueness of short representations in the generated subgroup with its intermediate norm. We credit those established local facts rather than claim them new. The following elementary proof also includes the Euclidean residual and constants needed for a homomorphism test.

Let $a=\inf_j q_{j+1}\|u_{j+1}\|/\|u_j\|>0$. Choose $r>0$ satisfying $3r<\min(a/2,\|u_1\|/2)$. If a nonzero finite integer vector $c$ has largest supported index $k$ and weighted cost $S(c)=\sum_j|c_j|q_j<a/2$, then for $k>1$
$$
 \left\|\sum_j c_j u_j\right\|\geq
 \|u_k\|-\sum_{j<k}|c_j|\|u_j\|
 \geq\|u_k\|-\frac{S(c)}{q_{k-1}}\|u_{k-1}\|
 >\tfrac12\|u_k\|.
 \tag{4}
$$
Here $q_{k-1}\geq q_k$, and $q_k\|u_k\|/\|u_{k-1}\|\geq a$. If $k=1$, the bound holds trivially. All $\|u_k\|\geq\|u_1\|>0$. Also $\|u_k\|\to\infty$, because $q_k\to0$ and the ratios $\|u_{k+1}\|/\|u_k\|\geq a/q_{k+1}$ eventually exceed 2.

A representation of $x$ is a pair $(c,z)$, $x=\sum c_ju_j+z$, with cost $S(c)+\|z\|$. If two representations of the same $x$ have costs whose sum is $<3r$, their coefficient difference has weighted cost $<a/2$, but its vector sum equals the difference of the residuals, of norm $<3r<\|u_1\|/2$. Inequality (4) forces the coefficient difference to be zero, hence residuals equal. If $\mu(x)<r$, a representation of cost $<r$ exists and is unique; all representations in an approximating sequence with costs $<r$ agree with it, so its cost is exactly $\mu(x)$.

If $x,y,x+y$ all have $\mu$-norm $<r$, adding the unique representations of $x$ and $y$ gives one of $x+y$ with cost $<2r$. Comparison with the unique short representation of $x+y$ has sum of costs $<3r$; hence these are the same pair. In particular, if $\mu(jx)<r$ for each $1\leq j\leq k$, the short pair of $jx$ is $j$ times the pair of $x$, by induction. Integers and Euclidean residuals scale exactly for positive integer $j$, yielding
$$
 \mu(kx)=k\mu(x). \tag{5}
$$
This is a local multiple estimate, not a claim that the norm is globally homogeneous under integer multiplication.

### Proof of the theorem

Every continuous additive $f$ is linear: write $y_\ell=f(e_\ell)$ on the standard basis of the domain. Additivity gives $f(te_\ell)=t y_\ell$ for rational $t$. If rational $t_k\to t$, usual Euclidean convergence implies convergence in the domain's weaker topology and $t_k y_\ell\to t y_\ell$ in the target weaker topology, so target Hausdorffness gives $f(te_\ell)=t y_\ell$. This is the argument of source Proposition 5.1, with no restriction that dimensions coincide.

Suppose $A$ continuous. Choose $\delta>0$ such that $\nu(z)<\delta$ implies $\mu(Az)<r$. For all sufficiently large $i$, choose $k_i=\lfloor\delta/(2p_i)\rfloor\geq\delta/(4p_i)\geq1$. For all $1\leq j\leq k_i$, $\nu(jv_i)\leq jp_i\leq\delta/2<\delta$, so $\mu(jAv_i)<r$. By (5), $k_i\mu(Av_i)=\mu(k_iAv_i)<r$, giving
$$
 \mu(Av_i)<4r p_i/\delta .
$$
Finite earlier indices have finite ratios since every $p_i>0$. This proves necessity (1).

Conversely, let $A$ linear and take $L\geq \max(\|A\|_{\mathrm{op}},\sup_i\mu(Av_i)/p_i)$. For every representation of $x$,
$$
 \mu(Ax)\leq \sum_i|c_i|\mu(Av_i)+\mu(Az)
 \leq L\left(\sum_i|c_i|p_i+\|z\|\right).
$$
Infimizing gives $\mu(Ax)\leq L\nu(x)$ for every $x$. Translation invariance gives global Lipschitz continuity. A continuous isomorphism is linear and invertible, so applying the criterion to both directions proves the characterization. This also proves bi-Lipschitz equivalence for any two topologically equal SNT groupnorms.

Equivalence of (1) and (3) follows from the defining infimum and allowing a slightly larger constant. For large $i$, $Cp_i<a/2$. Any nonzero coefficient vector in (3) has largest index $k$ satisfying $\|u_k\|/2<\|\sum c_j u_j\|\leq\|Av_i\|+Cp_i$, by (4). All smaller indices have no larger norm, and $|c_j|q_j<Cp_i$. Since $\|u_j\|\to\infty$, both indices and coefficient domains to check are finite. This proves the claimed finite arithmetic test. The zero vector of coefficients is also included.

### Nonisomorphic locally isometric examples with an arbitrary prescribed source

Fix an arbitrary SNT $v_i,p_i,\nu$ on $\mathbb R^n$. Use the same rate sequence, and choose a target SNT with each $u_j$ on the first coordinate ray, with strictly increasing norms such that
$$
 \|u_j\|> j \max\{\|v_i\|:p_i\geq p_j/j\},\qquad
 p_{j+1}\|u_{j+1}\|/\|u_j\|\geq1 .
 \tag{6}
$$
At step $j$ the maximum is over a finite nonempty set (contains $i=j$); all requirements can be met by increasing the chosen norm. The resulting same-rate groups are locally isometric by Short–Stevens (2011), Theorem 3.2. No nonisomorphism of their completions is asserted.

Suppose an invertible linear $A$ were continuous from source to target. By (3), take $C>0$ and for all large $i$ a representation of $Av_i$ with cost $<Cp_i$. Since $\|Av_i\|\geq\sigma_{\min}(A)\|v_i\|\to\infty$, its integer coefficient vector is nonzero for large $i$. Let $k=k_i$ be its largest nonzero index. Then $p_k<Cp_i$ and $k_i\to\infty$, since for each finite set of indices the $p_k$ have positive minimum. For $k>C$, $p_i>p_k/C>p_k/k$, so the maximum in (6) at $k$ includes $\|v_i\|$, yielding $\|u_k\|>k\|v_i\|$. For large $i$, (4) applies and yields
$$
 \tfrac12 k_i\|v_i\|< \tfrac12\|u_{k_i}\|
 <\left\|\sum_jc_j^{(i)}u_j\right\|
 \leq\|A\|_{\mathrm{op}}\|v_i\|+Cp_i.
$$
Division by $\|v_i\|>0$ contradicts $k_i\to\infty$. Thus no continuous invertible linear map, hence no topological isomorphism, exists.

An especially simple explicit pair for each $n\geq1$ is
$$
 p_i=q_i=1/i,\quad v_i=i!e_{1+((i-1)\bmod n)},\quad u_i=2^{2^i}e_1.
$$
Both meet the SNT growth condition. In fact there is no nonzero continuous homomorphism from the first to the second. For nonzero linear $A$, choose a coordinate $e_\ell$ with $Ae_\ell\neq0$, so $\|Av_i\|=i!\|Ae_\ell\|\to\infty$ along the corresponding congruence class. If continuity held, short representations (3) there would have nonzero coefficient vector with largest $k$ satisfying $1/k<C/i$, hence $k>i/C$. By (4), $2^{2^k}/2<\|A\|_{\rm op}i!+C/i$, an impossibility as $i\to\infty$ along this class. For $n=1$ this answers the initial 2005/2006 question in particular, and for all dimensions (6) works for any prescribed SNT.

## Related work

- [Stevens (1982), *Decisive subgroups of analytic groups*](https://doi.org/10.1090/S0002-9947-1982-0670922-9), Proposition 4.1 gives the groupnorm construction; Lemma 4.2 gives short-weighted-representation separation.
- [Short and Stevens (2004), *Weakened Lie groups and their locally isometric completions*](https://doi.org/10.1016/S0166-8641(03)00134-2) establish local isometry and uniqueness for the intermediate groupnorm on the generated subgroup (author preprint of 22 April 2003, Lemma 13 and Proposition 14). The argument here includes the Euclidean residual and uses local multiplication to obtain the necessary generator bound.
- [Short and Stevens (2011)](http://topology.nipissingu.ca/tp/reprints/v37/tp37021.pdf#page=17), Propositions 3.3 and 3.4, give sufficient equality criteria; Proposition 5.1 establishes linearity and Theorem 5.3 reduces the isomorphism problem to equality after an invertible change of coordinates. Theorem 3.2 gives same-rate local isometry. The complete cross-generator weighted test, global Lipschitz consequence and arbitrary fixed-source same-rate nonisomorphism are the contributions of this note.
- [Stevens (2012), *Rates of convergence in weakened group topologies for R^n*](https://doi.org/10.1016/j.topol.2011.07.033) gives a necessary-and-sufficient comparison of rates for the same generator sequence, already announced as Theorem 6.1 of Short–Stevens (2011). The published abstract confirms this scope; the full 2012 article could not be inspected, so no priority claim is made over statements in its inaccessible text.
- [Stevens (2014), *Continuous characters of weakened group topologies for R^n*](http://topology.nipissingu.ca/tp/reprints/v43/tp43018.pdf#page=6), Lemma 4.1, gives a sufficient bound on character values for circle-valued homomorphisms. Here exact local multiplication yields necessity for arbitrary SNT targets.
- [Martín-Peinador and Stevens (2015), *Completeness properties of group topologies for R*](https://doi.org/10.1016/j.topol.2015.05.079) concern completeness and dual groups, not this comparison.

## AI Usage

OpenAI Dot developed the generator criterion, the local multiplication argument, and the same-rate nonisomorphism construction, consulted the cited literature, and prepared this note.

## AI Reviewers

An independent OpenAI Dot research agent checked the exact primary question, both directions of the generator criterion, the finite-index bounds, the nonisomorphism construction, and related literature. No machine-checked formalization or human review is claimed.

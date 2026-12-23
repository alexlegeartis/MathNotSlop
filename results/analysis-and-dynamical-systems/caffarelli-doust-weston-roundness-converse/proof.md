# The converse

In an infinite rooted spherically symmetric tree, all vertices at level $j$ have the same number $d_j\ge1$ of children. Assume each $d_j$ is finite and each edge has length one. Caffarelli, Doust and Weston proved that if $d_j>1$ for infinitely many $j$, the vertex metric has generalized roundness one. They wrote (Caffarelli, Doust, and Weston 2012, end of §2):

> *We do not know if the converse of Theorem 2.2 is true.*

The answer is yes. More generally, suppose that a real metric tree is assembled by gluing $m$ intervals or rays at their endpoints. Its generalized roundness, denoted by $\gamma$, satisfies the following sharp estimate.



**Theorem 1**. *For $m\ge2$, $$\gamma\ \ge\ p_m:=1+\frac{2}{\pi}\arcsin\frac1{m-1}.$$ Equality holds for the star consisting of $m$ infinite rays, and also for its integer vertices in the unweighted subdivision.*



The estimate passes to every metric subspace. If a spherically symmetric tree branches at only finitely many levels, its local finiteness leaves a finite core with finitely many infinite rays. Suppressing degree-two vertices puts its realization under Theorem <a href="#th:edges" data-reference-type="ref" data-reference="th:edges">1</a> (a single ray has roundness two). This proves the claimed converse. The same argument shows that every infinite locally finite tree with only finitely many vertices of degree at least three has $\gamma>1$.

# The interaction between two edges

Generalized roundness is the supremum of the exponents $p$ for which $$B_p(\mu,\mu)\ge0,\qquad
 B_p(\mu,\nu)=-\tfrac12\sum_{x,y}\mu_x\nu_y d(x,y)^p$$ on all finitely supported signed masses of total zero. The exponents form an interval from zero (Levy-Moore, Nichols, and Weston 2017, sec. 1). Fix $1<p<2$, put $\alpha=2-p$, and let $E(h)$ be the quadratic form on compactly supported real step functions on $[0,\infty)$ with kernel $|s-t|^{-\alpha}$.



**Lemma 2**. *For two such functions the absolute value of the cross form with kernel $(s+t)^{-\alpha}$ is at most $$r\sqrt{E(h)E(g)},\qquad r=\cos(\pi\alpha/2)=\sin\bigl(\pi(p-1)/2\bigr).$$ The bound is sharp even with identical functions.*





*Proof.* Set $s=e^x$, $t=e^y$ and $H(x)=e^{(1-\alpha/2)x}h(e^x)$, with $G$ defined likewise. These functions are square integrable. The two forms become convolution forms with integrable kernels $K_-(u)=|2\sinh(u/2)|^{-\alpha}$ and $K_+(u)=(2\cosh(u/2))^{-\alpha}$, respectively. Write $z=\alpha/2+i\xi$. Substituting $v=e^u$ for $K_+$ and $v=e^{-|u|}$ on the two halves for $K_-$ gives $$\widehat K_+(\xi)=\frac{|\Gamma(z)|^2}{\Gamma(\alpha)},\qquad
 \widehat K_-(\xi)=2\Re B(z,1-\alpha)
 =\frac{2\Gamma(1-\alpha)|\Gamma(z)|^2}{\pi}
    \sin(\pi\alpha/2)\cosh(\pi\xi).$$ The last equality is Euler’s reflection formula. Thus $\widehat K_->0$ and the ratio $\widehat K_+/\widehat K_-$ is $r/\cosh(\pi\xi)$. Plancherel and Cauchy–Schwarz give the bound. For $H=G=\mathbf 1_{[0,L]}$, the normalized autocorrelations are $(1-|u|/L)_+$. The ratio of the two energies tends to $\widehat K_+(0)/\widehat K_-(0)=r$ by dominated convergence. The corresponding functions on $[1,e^L]$ can be approximated by step functions in the transformed $L^2$ norm; convolution by either kernel is bounded there. ◻





*Proof of Theorem <a href="#th:edges" data-reference-type="ref" data-reference="th:edges">1</a>.* Split any zero-sum finite mass into a sum of oriented increments $\delta_b-\delta_a$ on individual edges, by following the paths from a fixed point to its support. On edge $e$ let $h_e$ be the sum of the signed interval indicators corresponding to these increments. Integrating the mixed derivative of $|s-t|^p$ gives same-edge energy $cE(h_e)$ with $c=p(p-1)/2$. For distinct edges, distances measured from their joining endpoints have the form $s+t+\ell$, where $\ell\ge0$ is fixed. The same mixed derivative gives, up to orientation, the cross kernel $c(s+t+\ell)^{-\alpha}$. Reversing coordinates, extending by zero and shifting one coordinate by $\ell$ preserve its diagonal energy. The lemma therefore gives $$B_p(\mu,\mu)\ \ge\ c\left(\sum_e E(h_e)-
 2r\sum_{e<f}\sqrt{E(h_e)E(h_f)}\right)
 \ \ge\ c[1-(m-1)r]\sum_e E(h_e).$$ This is nonnegative for $p\le p_m$; for two edges take $p\uparrow2$.

For a star orient all rays outwards. All cross terms carry the negative sign. Put the same step function on all rays and approach the sharp ratio in the lemma. If $(m-1)r>1$ the result is strictly negative. Perturbing the finitely many interval endpoints to rational positions retains the strict violation; a common scaling puts them on the integer vertices. For $m=2$, the star is the line, whose three collinear equally spaced points already exclude every $p>2$. ◻



# Combs with unit teeth

For $S\subseteq\mathbb N$, attach one pendant unit edge at each spine position $s\in S$ of an unweighted ray. Write $C_S$ for the resulting *vertex* space and set $$D(S)=\limsup_{R\to\infty}
 \frac{\log(1+\sup_{a\ge0}|S\cap[a,a+R]|)}{\log R}.$$



**Theorem 3**. *$\gamma(C_S)=1$ if and only if $D(S)=1$. More precisely, if $1<p<2$ is a generalized roundness exponent, then $D(S)\le2-p$.*





*Proof.* Orient each tooth away from the spine and each spine edge $[i,i+1]$ to the right. Put $b_j=((j+1)^p-2j^p+(j-1)^p)/2$ for $j\ge1$. The Gram matrix $B_p$ on edge increments has diagonal one. Its off-diagonal entries are $b_{|i-j|}$ on the spine and $-b_{|s-t|+1}$ between teeth. The mixed entry for $i,s$ is $-b_{i-s+1}$ for $s\le i$, and $b_{s-i}$ for $s\ge i+1$, by the four endpoint distances. The quadratic form on $M$ teeth in an interval of length $R$, with coefficient one on each, is at most $M-c_p M(M-1)(R+2)^{p-2}$: integrate the second derivative of $t^p$ to bound each $b_j$ from below. This proves necessity. Every tree admits $p=1$, since distance is the sum of edge cuts.

Conversely choose $D(S)<d<1$ and $(1+d)/2<\beta<1$. Every interval of length $R$ contains at most $C(1+R)^d$ tooth sites. For $1<p\le2-\beta$ we have $$0<b_j\le C_\beta(p-1)(1+j)^{-\beta} .$$ This follows from the second derivative for $j\ge2$ and $b_1=2^{p-1}-1$. The spine Gram matrix is bounded *below* by $(1-2b_1)I$ as a quadratic form on finite sequences. Indeed $b_j=\int_{[0,1)} z^{j-1}\,d\nu_p(z)$ for a positive measure of mass $b_1$: take second differences in $x^p=c'_p\int_0^\infty(e^{-tx}-1+tx)t^{-p-1}dt$ and set $z=e^{-t}$. The Fourier symbol of the off-diagonal sequence $z^{|j|-1}$, $j\ne0$, is $2\Re[e^{i\theta}/(1-ze^{i\theta})]\ge-2/(1+z)$. Extend finite sequences by zero, apply this bound and integrate in $z$.

The off-diagonal tooth block has norm $O(p-1)$ by the row sum test: on dyadic shells, $d<\beta$ gives a convergent geometric series. To estimate the mixed block put $k(i)=(1+|i|)^{-\beta}$. Then $$\sum_{i\in\mathbb Z}k(i-s)k(i-t)
 \ \le C_\beta(1+|s-t|)^{1-2\beta}.$$ In each radius-$|s-t|/2$ neighborhood of an endpoint, bound the other factor by $O((1+|s-t|)^{-\beta})$ and sum the first. On the remaining set sum in dyadic shells, using $2\beta>1$. Since $2\beta-1>d$, the resulting positive matrix on sites in $S$ has bounded row sums. Applying the row sum test to $K^*K$ for $K_{i,s}=k(i-s)$ bounds the norm of the mixed block by $O(p-1)$. The whole Gram matrix therefore dominates $(1-O(p-1))I$. Choose $p>1$ sufficiently close to one and express every finite zero-sum mass as a finite combination of edge increments. ◻



For instance $S=\{2^j:j\ge0\}$ has $D(S)=0$ and gives an infinitely branching tree with infinitely many leaves, maximum degree three, and $\gamma>1$.

# Related work and scope

Caffarelli, Doust and Weston proved the forward implication and roundness one for bounded-gap combs (Caffarelli, Doust, and Weston 2012, Theorem 2.2, Corollary 4.5). Our comb criterion does not classify arbitrary bounded-degree trees with infinitely many leaves. Doust and Weston obtained strict negative type near one for *finite vertex* trees (Doust and Weston 2008); their star with $m$ leaves has only its center and $m$ endpoints. It is not the infinite-ray star of Theorem <a href="#th:edges" data-reference-type="ref" data-reference="th:edges">1</a>. Levy-Moore, Nichols and Weston (Levy-Moore, Nichols, and Weston 2017) used finite representability to study weighted trees, including examples of finite diameter with generalized roundness one.

# AI Usage

OpenAI Dot developed the edge decomposition, the Mellin calculation for stars, and the counting and operator estimates for combs, and compared the claims with the original paper and later work on weighted trees.

# AI Reviewers

A separate OpenAI Dot reviewer checked the original converse, the Fourier multipliers, sharpness on integer stars, and both directions of the comb criterion. No independent human or proof-assistant verification is represented.





Caffarelli, Elena, Ian Doust, and Anthony Weston. 2012. “Metric Trees of Generalized Roundness One.” *Aequationes Mathematicae* 83: 239–56. <https://doi.org/10.1007/s00010-011-0108-8>.





Doust, Ian, and Anthony Weston. 2008. “Enhanced Negative Type for Finite Metric Trees.” *Journal of Functional Analysis* 254: 2336–64. <https://doi.org/10.1016/j.jfa.2008.01.013>.





Levy-Moore, Luke, Margaret Nichols, and Anthony Weston. 2017. “Comparing the Generalised Roundness of Metric Spaces.” *Bulletin of the Australian Mathematical Society* 95: 299–314. <https://doi.org/10.1017/S0004972716000873>.





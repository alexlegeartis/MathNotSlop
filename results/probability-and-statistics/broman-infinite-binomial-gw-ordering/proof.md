# Original question

On the complete rooted $d$-ary tree with fixed child slots, let $T_\infty(p)$ be the root cluster of Bernoulli site percolation conditioned on being infinite, so its offspring law before conditioning on survival is $\operatorname{Bin}(d,p)$. At $p=1/d$, use the critical Kesten tree: a uniform infinite spine with independent unconditioned critical slot trees off the spine. Broman proved monotone inclusion and finite-tree embedding when $d=2,3$, then asked:

> “Is it possible to generalize the results of this paper to all $d\ge4$?” *[Broman, Open Problem 4.1, p. 226](https://alea.impa.br/articles/v11/11-07.pdf#page=18) (Broman 2014)*



**Theorem 1**. *For every integer $d\ge2$ and $1/d\le p_1\le p_2\le1$, there is a coupling in which $T_\infty(p_1)\subseteq T_\infty(p_2)$ in the fixed labelled slots. For each fixed $1/d\le p\le1$, the nested uniform finite $d$-ary trees can also be coupled as subtrees of $T_\infty(p)$.*



This extends both Theorems 1.3 and 1.4 of (Broman 2014).

# A marked infinite child

In an occupied root’s $d$ child slots, the unconditioned trees are independent, allowing the empty tree when the slot itself is closed. Let $\eta_j(p)$ be the probability of size $j$, and set $q=\eta_\infty(p)$, $r=1-q$. For finite $j\ge0$, a specified shape has $j$ open sites and $(d-1)j+1$ closed external slots. Thus $$\eta_j(p)=(1-p)c_j[p(1-p)^{d-1}]^j,$$ where $c_j$ counts the size-$j$ shapes and $c_0=1$. Given size $j$, the shape is uniform; write $U_j$ for this law. Since an occupied slot survives if at least one of its children does, $q=p(1-r^d)$. For $1/d<p<1$, this means $$p=1/S_d(r), \qquad S_d(r)=1+r+\cdots+r^{d-1}.$$ Thus $r$ decreases from $1$ to $0$ as $p$ increases from $1/d$ to $1$.

At the surviving root choose one of its infinite children uniformly and mark its slot $J$. The mark is uniform among the $d$ labels by symmetry. Given $J$, the $d-1$ unmarked sizes have their independent law tilted by a factor proportional to $1/(K+1)$, where $K$ counts their infinite sizes. This factor is the probability of marking the specified slot, which is itself infinite. Given the sizes and mark, the child trees remain independent, uniform of their respective finite sizes or distributed as $T_\infty(p)$ in an infinite slot.

The identity $(K+1)^{-1}=\int_0^1 u^K\,du$ gives a convenient mixture: sample $W\in[r,1]$ with density $d w^{d-1}/(1-r^d)$. Given $W=w$, the unmarked sizes are independent, with masses $\eta_j(p)/w$ at finite $j$ and $(w-r)/w$ at infinity. To check this, for an unmarked size vector with $K$ infinite entries, integration cancels the $w^{d-1}$ and contributes the factor $$\frac{d}{1-r^d}\int_r^1(w-r)^K\,dw
 =\frac{d q}{(1-r^d)(K+1)}\,q^K.$$ The remaining factors are exactly the finite masses. At criticality take $W=1$: the marked child is the spine child and all other slots have independent critical laws. At $p=1$ every slot is infinite.

# Ordering the unmarked sizes

Reveal the unmarked sizes in a fixed order. Suppose $m$ have been revealed, of which $k$ are infinite, and put $n=d-1-m\ge1$ when another remains. For $0<r<1$, the posterior density of $W$ is proportional to $w^n(w-r)^k$. Hence for finite $L$ the next-size distribution function is $$\frac{A_p(L)}{M_{n,k}(r)},\qquad
 A_p(L)=\sum_{j=0}^L\eta_j(p),\qquad
 M_{n,k}(r)=\frac{\int_r^1 w^n(w-r)^k\,dw}
                  {\int_r^1 w^{n-1}(w-r)^k\,dw}.
 \tag{1}$$ Increasing $k$ increases this mean $M_{n,k}$, since it tilts the denominator measure by an increasing function of $w$. Thus the distribution function decreases with $k$.

To compare $r$, set $W=r+(1-r)t$ and let expectations be under the denominator measure, which has density proportional to $t^kW^{n-1}$ on $0<t<1$. This density is increasing, so $\mathbb E t\ge1/2$ and $M\ge(1+r)/2$. Differentiating the normalized mean, $$M'(r)=\mathbb E(1-t)+(n-1)\operatorname{Cov}\bigl(W,(1-t)/W\bigr)
 \le \frac12.$$ The covariance is nonpositive because its two arguments are oppositely monotone in $t$. Differentiation is valid for interior $r$ since $W\ge r$ on the compact integration interval. Therefore $(\log M)'(r)\le1/(1+r)$.

Now $1-p=rS_{d-1}(r)/S_d(r)$. Put $y=-\log r$ and $H(a)=a/(e^{ay}-1)$ for $a>0$. The function $H$ is convex because the second derivative of $x/(e^x-1)$ is $$\frac{e^x[(x-2)e^x+(x+2)]}{(e^x-1)^3}\ge0 \qquad(x>0).$$ The bracket and its derivative vanish at zero and its second derivative is $xe^x$. Convexity gives $H(d-1)-H(d)\le H(1)-H(2)=r/(1+r)$. Using $S_a(r)=(1-r^a)/(1-r)$ for integer $a$, $$\frac{d}{dr}\log\frac{S_d(r)}{S_{d-1}(r)}
   =\frac{H(d-1)-H(d)}{r}\le\frac1{1+r}.$$ It follows that $(\log(1-p))'\ge1/[r(1+r)]\ge(\log M)'$. The ratio $A_p(L)/(1-p)$ is also increasing in $r$: it is a polynomial with nonnegative coefficients in $p(1-p)^{d-1}$, which decreases with $p\ge1/d$. Consequently (1) increases with $r$, including the critical endpoint where $M\to1$.

Use the same mark and the same sequential uniform random variables for the two values of $p$. If the sizes already drawn for the smaller $p$ are no larger, their number of infinite entries is no greater. The next-size distribution function for the larger $p$ is no larger, by both monotonicities in (1). Inverse distribution functions therefore order the entire size vectors. The case $p=1$ is immediate.

# From sizes to trees

Łuczak and Winkler’s nested uniform finite trees have union distributed as $T_\infty(1/d)$ (Łuczak and Winkler 2004; Broman 2014). Prove the desired inclusion through depth $R$ simultaneously for all parameter pairs by induction on $R$. It is immediate for $R=0$. To pass to depth $R+1$, couple the child sizes as above and independently couple the slot shapes, conditional on both size vectors. Two finite sizes use the Łuczak–Winkler coupling. Two infinite sizes use the induction hypothesis at depth $R$. For a finite size $j$ paired with an infinite one, use the inclusion of $U_j$ in the critical tree and, at depth $R$, the inclusion of the critical tree in the larger infinite law. Glue these two couplings over their common critical truncation. Thus the mixed case does not assume the coupling at depth $R+1$.

In every case each side has its prescribed shape law in each slot, independently conditional on its own size vector: conditioning on the partner vector does not change those marginals. Adding the matched slots to the common root gives inclusion at depth $R+1$. Lift each finite-depth coupling to full tree laws by sampling tails conditional on the truncations. A weak subsequential limit on the compact space of pairs of vertex-indicator sequences has the correct marginals and satisfies every fixed finite-depth order, which is a closed condition. The full trees are therefore ordered. Gluing the entire nested finite sequence to the full coupling of $T_\infty(1/d)$ with $T_\infty(p)$ proves the embedding claim.

# Related Work

Broman (Broman 2014) used a marked infinite branch for $d=2,3$ and singled out the general joint size coupling as the difficulty in Open Problem 4.1. The conditional mixture and derivative bound above are the parts that work uniformly in $d$; the nested finite tree construction is due to Łuczak and Winkler (Łuczak and Winkler 2004). The Poisson and geometric offspring versions are known (Lyons, Peled, and Schramm 2008; Broman 2016). Fleurat’s 2025 revision (Fleurat 2025) extends nesting in the *conditioned finite size*, rather than monotonicity in the retention probability under survival conditioning. A targeted search through 2026 did not locate an earlier proof for all $d$. We make no claim about Broman’s other questions on general offspring families or lattice percolation.

# AI Usage

OpenAI Dot developed the conditional mixture and derivative comparison for the joint branch sizes, combined them with a finite-depth coupling, and drafted the proof.

# AI Reviewers

An independent OpenAI research agent checked the marked-slot law, the derivative and ordering arguments, the critical and full-tree couplings, and the original question and related literature.





Broman, Erik I. 2014. “Stochastic Ordering of Infinite Binomial Galton–Watson Trees.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 11 (1): 209–27. <https://alea.impa.br/articles/v11/11-07.pdf>.





———. 2016. “Stochastic Ordering of Infinite Geometric Galton–Watson Trees.” *Journal of Theoretical Probability* 29 (3): 1069–82. <https://doi.org/10.1007/s10959-015-0608-x>.





Fleurat, William. 2025. “Growing Conditioned BGW Trees with Log-Concave Offspring Distributions.” arXiv:2411.03065v3. <https://arxiv.org/abs/2411.03065v3>.





Łuczak, Malwina, and Peter Winkler. 2004. “Building Uniformly Random Subtrees.” *Random Structures & Algorithms* 24 (4): 420–43. <https://doi.org/10.1002/rsa.20011>.





Lyons, Russell, Ron Peled, and Oded Schramm. 2008. “Growth of the Number of Spanning Trees of the Erdős–Rényi Giant Component.” *Combinatorics, Probability and Computing* 17 (5): 711–26. <https://arxiv.org/abs/0711.1893>.





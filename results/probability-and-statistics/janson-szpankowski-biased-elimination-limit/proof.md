# Original question

Start with $n$ contestants. In each round, each remaining contestant survives independently with probability $p$. If none survives, the round is counted but the same contestants continue. The procedure ends when one contestant remains. For its duration $H_n$, Janson and Szpankowski’s Theorem 2 gives $$\mathbb P(H_n\le k)=F_p(np^k)+O(n^{-1})$$ uniformly in integer $k$ at fixed $p$ (Janson and Szpankowski 1997). Writing $F$ for the function $F_p$, they ask:

> “We conjecture that $F(x)$ is always decreasing, as it is for $p=0.5$ by the explicit formula in (ii).” *Janson and Szpankowski, Remark (iii): [1996 preprint](https://www.cs.purdue.edu/homes/spa/papers/janson.pdf) and [1997 journal, p. 6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r17/pdf).*

Since $x=p^{k-\log_{1/p}n}$, this is exactly the question of whether $y\mapsto F_p(p^y)$ is a distribution function for every $p$. Janson, Lavault and Louchard established the positive result for $p\ge1/2$ and reiterated the question for $p<1/2$ (Janson, Lavault, and Louchard 2008, Example 3.5).

# First two intervals of the profile



**Theorem 1**. *For every $p\in(0,1)$ and $x>0$, $$0\le F_p(x)-xe^{-x}\le
 \bigl(1+(1-p)x/p\bigr)e^{-x/p}.$$ In particular $F_p(2/5)<F_p(1)$ for every $0<p\le1/10$, and $F_p(x)\to xe^{-x}$ as $p\downarrow0$, uniformly on compact subsets of $(0,\infty)$.*





*Proof.* The original profile is $F_p(x)=x\int e^{-xt}\,d\mu_p(t)$. Write $r=(1-p)/p$. The measure $\mu_p$ places weight $\lvert I_j\rvert=r^{s_2(j)}$ at the right endpoint of each successive interval $I_j$, where $s_2(j)$ counts binary ones. The first $2^m$ intervals have total length $(1+r)^m$, so these intervals fill the positive half-line. The first two have endpoints $(0,1)$ and $(1,1/p)$. Their exact contributions to $F_p(x)$ are $xe^{-x}$ and $rxe^{-x/p}$.

On each remaining interval, its length times $e^{-xt}$ at its right endpoint is at most the integral of $e^{-xt}$ over that interval. Thus their combined contribution is at most $x\int_{1/p}^{\infty}e^{-xt}\,dt=e^{-x/p}$, proving the bound. Uniformity on compact subsets follows since $(1+y)e^{-y}$ decreases with $y\ge0$, applied to $y=x/p$.

For $p\le1/10$ and $x=2/5$, the error bound is $(1+y-2/5)e^{-y}$ with $y=x/p\ge4$. It decreases in this range, so $$F_p(2/5)\le \tfrac25e^{-2/5}+\tfrac{23}5e^{-4}
       <\tfrac{10}{37}+\tfrac{23}{270}
       < \tfrac4{11}< e^{-1}\le F_p(1).$$ Here $e^{2/5}>37/25$, $e^4>(163/60)^4>54$ and $e<11/4$ all follow from the exponential series. ◻



# Related work and scope

Fill, Mahmoud and Szpankowski (Fill, Mahmoud, and Szpankowski 1996) give the symmetric duration asymptotics. The full asymmetric profile is due to Janson and Szpankowski (Janson and Szpankowski 1997); only the monotonicity decision and the small-$p$ estimate are addressed here. The nonmonotone illustration of Janson, Lavault and Louchard (Janson, Lavault, and Louchard 2008, Remark 4.3) concerns a different initialization of the Franklin algorithm. The present result is a refutation of the universal conjecture, not a classification of all $p$.

# AI Usage

OpenAI Dot identified the low-survival obstruction and extracted the quantitative bound by separating the first two atoms from the remaining endpoint sum. No simulation or Lean proof was used.

# AI Reviewers

An independent OpenAI research agent checked the original Remark (iii), Theorem 2’s endpoint measure, the uniform profile bound and the exact inequalities for $p\le1/10$.





Fill, James Allen, Hosam M. Mahmoud, and Wojciech Szpankowski. 1996. “On the Distribution for the Duration of a Randomized Leader Election Algorithm.” *The Annals of Applied Probability* 6 (4): 1260–83. <https://doi.org/10.1214/aoap/1035463332>.





Janson, Svante, Christian Lavault, and Guy Louchard. 2008. “Convergence of Some Leader Election Algorithms.” *Discrete Mathematics and Theoretical Computer Science* 10 (3). <https://doi.org/10.46298/dmtcs.437>.





Janson, Svante, and Wojciech Szpankowski. 1997. “Analysis of an Asymmetric Leader Election Algorithm.” *The Electronic Journal of Combinatorics* 4 (1): R17. <https://doi.org/10.37236/1302>.





# Original question

For a Sperner family $\mathcal F\subseteq 2^{[n]}$, its one-step lower shadow $\partial\mathcal F$ consists of sets obtained by deleting one element from a member of $\mathcal F$. Füredi, Kahn and Kleitman explicitly conjectured that some $c<1$ satisfies $|\partial\mathcal F|<c2^n$ for every $n$ and every Sperner family (Füredi, Kahn, and Kleitman 1990, 130). Kostochka (Kostochka 1989, Theorem 1) had already proved the affirmative answer in print in 1989, with constant $0.724$ for large $n$. The issue here is an improved upper bound. Let $N(\mathcal F)$ denote the union of the one-step lower and upper shadows, the open Hamming neighbourhood.



**Theorem 1**. *With $\Phi$ the standard normal distribution function, $$\limsup_{n\to\infty}
 \max_{\mathcal F\ \text{Sperner in }2^{[n]}}
 \frac{|\partial\mathcal F|}{2^n}
 \le 2\Phi(\sqrt{\pi}/2)-1 .$$ The same maximum with $N(\mathcal F)$ in place of $\partial\mathcal F$ has limsup at most $2\Phi(\sqrt\pi)-1$.*





*Proof.* Fix $\mathcal F$, and for each $x\in\partial\mathcal F$ choose a witness $i(x)\notin x$ with $x\cup\{i(x)\}\in\mathcal F$. If $x\subseteq y$ are in the shadow, then $i(x)\notin y$: otherwise $y$ contains a member of $\mathcal F$ and is properly contained in another. Also, if $x\subsetneq y$, the two witnesses differ, since the same extra element would give properly nested members of $\mathcal F$.

Let $X_j$ be the first $j$ elements of a uniform random permutation of $[n]$. Put $$a=\max(0,\lfloor n/2-n^{2/3}\rfloor),\qquad
 b=\min(n,\lceil n/2+n^{2/3}\rceil),\qquad M=n-a .$$ Let $K$ count the shadow visits at ranks $a,\dots,b$. At the rank $\tau_j$ of the $j$-th visit, all $j$ recorded witnesses are distinct and still absent from $X_{\tau_j}$. Picking any of them on the next step would make the chain contain a member of $\mathcal F$ and prevent every later shadow visit. Conditional on the chain prefix at $\tau_j$, the next element is uniform on the remaining $n-\tau_j$ elements. Thus, whenever the $j$-th visit occurs, the conditional probability of a further visit is at most $$1-\frac{j}{n-\tau_j}\le 1-\frac{j}{M};$$ if the rank window has ended, the probability of another visit in it is zero. No visit can occur at rank $n$. Iterating, and using $1-u\le e^{-u}$, gives $$\Pr(K\ge k)\le \prod_{j=1}^{k-1}(1-j/M)
 \le \exp\!\left(-\frac{(k-1)^2}{2M}\right)
 \qquad (1\le k\le M+1).$$ For $k>M+1$ there cannot be $k$ visits. The decreasing Gaussian sum yields $$\mathbb E K\le 1+\int_0^\infty e^{-t^2/(2M)}\,dt
 =1+\sqrt{\pi M/2}
 =\left(\frac{\sqrt\pi}{2}+o(1)\right)\sqrt n .$$

Write $u_j=\Pr(X_j\in\partial\mathcal F)$, and let $B\sim\operatorname{Bin}(n,1/2)$. The shadow fraction is $\sum_j\Pr(B=j)u_j$. Ranks outside $[a,b]$ contribute $o(1)$ by Chebyshev’s inequality; inside, $\sum_{j=a}^b u_j=\mathbb E K$. For any rank-density budget $\sum u_j\le(\lambda+o(1))\sqrt n$ in this window, with $0\le u_j\le1$, a linear allocation fills the largest binomial probabilities first. These lie at the central ranks by symmetry and unimodality, within $(\lambda/2+o(1))\sqrt n$ of $n/2$. The binomial central limit theorem then bounds the limsup by $2\Phi(\lambda)-1$. Apply this with $\lambda=\sqrt\pi/2$.

For the upper shadow, complement the ground-set subsets and repeat the same rank-budget estimate. The resulting bound is again $(\sqrt\pi/2+o(1))\sqrt n$, since the rank window is symmetric. The sum of the two budgets bounds that for $N(\mathcal F)$, whose rank densities are at most one. Apply the same allocation with $\lambda=\sqrt\pi$. ◻



# Related work

Füredi, Kahn and Kleitman (Füredi, Kahn, and Kleitman 1990) construct shadows larger than $0.1\cdot2^n$ for all sufficiently large $n$; Chukhrov (Chukhrov 1989) obtains $0.2\cdot2^n$ in a 1989 paper. Kostochka’s discharging proof (Kostochka 1989, Theorems 1 and 2) gives upper fractions $0.724$ and $0.9987$ for the two notions, and remarks that his lower-shadow bound can be reduced to $0.7$. His 1990 note (Kostochka 1990) gives a shorter discharging sketch. Our bounds improve on the cited upper estimates; they do not determine the optimal constants or address the separate request for an explicit lower-bound construction.

# AI Usage

OpenAI Dot identified the exact source conjecture and developed the random-chain witness argument, its visit-count bound, and the conversion from layer densities to cube measure. It checked the original definition and searched later papers and public problem indexes for overlap.

# AI Reviewers

An independent OpenAI agent checked the source interpretation, witness persistence and distinctness, the conditional visit bound, and the binomial allocation argument.





Chukhrov, I. P. 1989. “On the Maximum Cardinality of the Shadow of an Antichain.” *Diskretnaya Matematika* 1 (4): 78–85. <https://www.mathnet.ru/eng/dm942>.





Füredi, Zoltán, Jeff Kahn, and Daniel J. Kleitman. 1990. “Sphere Coverings of the Hypercube with Incomparable Centers.” *Discrete Mathematics* 83 (1): 129–34. <https://doi.org/10.1016/0012-365X(90)90229-B>.





Kostochka, A. V. 1989. “An Upper Bound on the Capacity of the Boundary of an Antichain in an $n$-Dimensional Cube.” *Diskretnaya Matematika* 1 (3): 53–61. <https://www.mathnet.ru/eng/dm923>.





———. 1990. “Maximal Capacity of the Boundary of the Sperner Family.” *Doklady Akademii Nauk SSSR* 310 (3): 536–38. <https://www.mathnet.ru/eng/dan6771>.





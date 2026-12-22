# Question and answer

Write $P(G,k)$ for the number of proper colorings from a common palette of $k$ colors and $P_\ell(G,k)$ for the minimum number of proper list colorings over all assignments of lists of size $k$. The graph $G$ is $k$-monophilic if $P_\ell(G,k)=P(G,k)$ (Kirov and Naimi 2010b). The 2010 REGS page (Kirov and Naimi 2010a, Question 1) asks:

> When $k>2$, is the cartesian product of two $k$-monophilic graphs always $k$-monophilic?

We refute this for every $k\ge3$.



**Theorem 1**. *Let $S_N=K_{1,N}$ and $H_N=S_N\square S_N$. For any integer $k\ge3$ set $$\rho_k=
  \frac{k-1}{2(2k-1)}\bigl(\sqrt{k}+\sqrt{k-2}\bigr)
  +\frac{k}{2k-1}\sqrt{k-1},
  \qquad
  \theta_k=\frac{\rho_k^2}{k-1}.$$ Then $\theta_k<1$, $S_N$ is $k$-monophilic, and $$\frac{P_\ell(H_N,k)}{P(H_N,k)}
   \le \frac{k^{4N}\theta_k^{N^2}}{k-1}.$$ In particular $H_N$ is not $k$-monophilic for $N\ge\lceil 4\log k/(-\log\theta_k)\rceil$.*



# Proof

Coloring the center of a star first gives at least $k(k-1)^N$ colorings from any lists of size $k$. A common palette attains this count, so $S_N$ is $k$-monophilic.

In the product, denote the center–center vertex by $o$, the leaf–center and center–leaf vertices by $x_i,y_j$, and the leaf–leaf vertices by $z_{ij}$, where $1\le i,j\le N$. The only edges are $ox_i,oy_j,x_iz_{ij},y_jz_{ij}$. Deleting the degree-two vertices $z_{ij}$ leaves a star. In particular, the product is bipartite and $2$-degenerate, hence $3$-choosable. With a common palette, choose the color of $o$ and a single other color for all $x_i,y_j$. Independently coloring the $N^2$ remaining vertices gives $$P(H_N,k)\ge k(k-1)^{N^2+1}.$$

For a different list assignment, give the $x_i$ and $y_j$ disjoint palettes $A$ and $B$ of size $k$, respectively. Independently give each $z_{ij}$ a uniformly random $k$-subset of $A\cup B$; the list at $o$ can be arbitrary of size $k$. Fix a choice $c\in A^N\times B^N$ of all colors on the two sides. The number $X_{ij}(c)$ of available colors at $z_{ij}$ is $k$ minus the number of its two designated distinct colors in that random list. For this fixed $c$, the $X_{ij}(c)$ are independent. They have mean $k-1$, since each designated color belongs to the list with probability $1/2$, and take the values $k,k-1,k-2$ with respective probabilities $(k-1)/(2(2k-1)), k/(2k-1), (k-1)/(2(2k-1))$. Thus $\mathbb E\sqrt{X_{ij}(c)}=\rho_k<\sqrt{k-1}$ by strict concavity.

Put $T(c)=\prod_{i,j}X_{ij}(c)$. By independence for fixed $c$ and linearity of expectation over all $c$, $$\mathbb E\sum_c \sqrt{T(c)}=k^{2N}\rho_k^{N^2}.$$ There is a list assignment for which the sum is no larger. For those lists each $c$ has at most $kT(c)$ extensions, where $k$ bounds the choices at $o$. Consequently $$P_\ell(H_N,k)\le k\sum_c T(c)
     \le k\left(\sum_c\sqrt{T(c)}\right)^2
     \le k^{4N+1}\rho_k^{2N^2}.$$ Dividing by the ordinary count lower bound proves the ratio estimate. Because $k-1>1$, the stated threshold makes it strictly less than one. The order of $H_N$ is $(N+1)^2$, so the same bound gives the exponential decay. 0◻

For $k=3$ the threshold permits $N=161$. Indeed, squaring the upper bounds $1.414214$ for $\sqrt2$ and $1.732051$ for $\sqrt3$ gives $\rho_3<6974693/5000000$ and hence $\theta_3<973/1000$. The integer comparison $81\cdot973^{161}<1000^{161}$ suffices. This is a sufficient size, not a minimality assertion.

# Related Work

The original workshop page records a counterexample at $k=2$ from a product that is not $2$-choosable. Our obstruction is different: the product is $3$-choosable and the strict deficit is in the number of colorings. Kaul and Mudrock (Kaul and Mudrock 2018) use the list color function of one factor to study the list chromatic number of Cartesian products, including products with stars. Allred and Mudrock (Allred and Mudrock 2025) study equality at every palette size, under the name enumerative chromatic choosability. Zhang and Dong (Zhang and Dong 2026) answer the separate question about persistence of equality from $k$ to $k+1$.

# AI Usage

An OpenAI Dot research lane selected the star products, found the disjoint palettes and square-root counting argument, checked the explicit threshold and prepared the exposition.

# AI Reviewers

A separate scheduled OpenAI Dot research lane independently verified the exact 2010 question, the distribution and strict concavity step for the cell counts, the sum-of-square-roots argument, and the ordinary coloring lower bound. It also checked the adjacent literature on products and found no earlier exact answer in the sources inspected.





Allred, Sarah, and Jeffrey A. Mudrock. 2025. “Enumerative Chromatic Choosability.” arXiv:2505.05662. <https://arxiv.org/abs/2505.05662>.





Kaul, Hemanshu, and Jeffrey A. Mudrock. 2018. “Criticality, the List Color Function, and List Coloring the Cartesian Product of Graphs.” arXiv:1805.02147. <https://arxiv.org/abs/1805.02147>.





Kirov, Radoslav, and Ramin Naimi. 2010a. “List Coloring and k-Monophilic Graphs.” Combinatorics REGS, University of Illinois. <https://dwest.web.illinois.edu/regs/monophil.html>.





———. 2010b. “List Coloring and n-Monophilic Graphs.” arXiv:1004.5183. <https://arxiv.org/abs/1004.5183>.





Zhang, Meiqiao, and Fengming Dong. 2026. “Non-Persistence of Equality Between Chromatic Polynomials and List-Color Functions.” arXiv:2608.19773. <https://arxiv.org/abs/2608.19773>.





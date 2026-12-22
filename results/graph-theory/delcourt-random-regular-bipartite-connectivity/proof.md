# Delcourt's Random-Regular Bipartite Connectivity Question (2017)

Research led by OpenAI Dot.

## Original Question

Problem 17 at the 2017 Barbados Graph Theory Workshop (Delcourt 2017) asks whether, for each positive integer $k$, there is a fixed degree $f(k)$ such that a uniformly random $f(k)$-regular graph asymptotically almost surely contains a spanning bipartite $k$-vertex-connected subgraph.

> “… has a spanning, bipartite subgraph $H\subseteq G$ such that $\kappa(H)\ge k$ asymptotically almost surely?” *[Delcourt (2017), Problem 17](https://web.math.princeton.edu/~gjg2/barbadosopenproblems2017.pdf#page=7)*

We prove that the even degree $f(k)=\max\{4,2k\}$ works. The neighboring Problem 16 is Thomassen’s question for all sufficiently connected graphs and is not addressed here.

Write $G_{n,d}$ for the uniform simple $d$-regular graph on the labelled vertex set $[n]$, with $n\to\infty$ through integers for which $nd$ is even. By a *maximum cut* we mean a partition of the vertices into two sets maximizing the number of crossing edges; we identify it with the spanning bipartite graph $H$ of all such edges. Write $\delta(H)$ and $\kappa(H)$ for minimum degree and vertex connectivity, respectively.

**Theorem 1**. *For every fixed $d\geq3$, with probability tending to one, every maximum cut $H$ of $G_{n,d}$ satisfies $$\kappa(H)=\delta(H)\geq \lceil d/2\rceil .$$*

## Proof

Fix $d\geq3$. Choose a constant $\gamma>0$ with $\gamma<d-2\sqrt{d-1}$. Friedman’s second-eigenvalue theorem (Friedman 2008; Bordenave 2020) implies that, with probability tending to one, the second-largest adjacency eigenvalue is at most $d-\gamma$. Thus, for any set $U$ of $u\leq n/2$ vertices, $$e_G(U,V(G)\setminus U)\geq
  \gamma u(1-u/n)\geq \gamma u/2.
  \tag{1}$$ Indeed, apply the Laplacian Rayleigh inequality to $\mathbf1_U-(u/n)\mathbf1$.

We also use that for every fixed integer $B$, with probability tending to one every set $X$ of at most $B$ vertices spans at most $|X|$ edges. In the configuration model, for a fixed $m$-vertex set there are only $O_{d,m}(1)$ ways to prescribe $m+1$ disjoint pairs among its $dm$ half-edges. The probability of any prescribed pairing of these $m+1$ pairs is $$\prod_{j=0}^{m}(nd-2j-1)^{-1}=O_{d,m}(n^{-m-1}).$$ There are at most $n^m$ sets of size $m$. Summing over $m\leq B$ gives probability $O_{d,B}(n^{-1})$ for a violation. This remains $o(1)$ after conditioning on simplicity, which has probability bounded away from zero for fixed $d$ (Bollobás 1980). Here $e_G(X)$ denotes edges with both endpoints in $X$, and $e_G(X,Y)$ counts edges between disjoint sets.

Take $G$ satisfying both properties, with $B=\lceil d+4d^2/\gamma\rceil$, and let $H$ be any maximum cut of $G$. Flipping a single vertex yields $\delta:=\delta(H)\geq\lceil d/2\rceil\geq2$. Suppose a set $S$, with $s=|S|<\delta$, disconnects $H$. Let $U$ be the vertex set of a smallest component of $H-S$, and put $R=V(G)\setminus(U\cup S)$. We have $2\leq u=|U|\leq n/2$ because $H-S$ has positive minimum degree.

There are no crossing edges from $U$ to $R$ in the cut. Flipping the side of every vertex of $U$ therefore gains all $G$ edges from $U$ to $R$. Accounting for the edges to $S$ and using maximality gives $$e_G(U,R)+e_G(U,S)\leq 2e_H(U,S)\leq 2ds .
 \tag{2}$$ Together with (1), this gives $u\leq 4ds/\gamma$, so that $|U\cup S|\leq B$. The bounded-set sparsity property now yields $$\delta u\leq 2e_H(U)+e_H(U,S)
 \leq e_G(U)+e_G(U\cup S)\leq 2u+s.
 \tag{3}$$ If $u\geq3$ and $\delta\geq3$, (3) gives $s\geq(\delta-2)u\geq\delta$, a contradiction. If $u=2$, the two vertices are adjacent in $H$. Their neighbors in $S$ lie on opposite sides of the cut and each vertex has at least $\delta-1$ such neighbors. Thus $s\geq2(\delta-1)\geq\delta$.

In the last case, $u\geq3$ and $\delta=2$, use $d$-regularity and (2) to get $$du=2e_G(U)+e_G(U,R)+e_G(U,S)
 \leq 2e_G(U)+2e_H(U,S)
 \leq 2e_G(U\cup S)\leq2(u+s).$$ Since $d\geq3$, this gives $s\geq u/2\geq3/2$, contrary to the integer $s<2$. Thus $\kappa(H)\geq\delta(H)$, and the reverse inequality holds in every graph. Both properties of $G$ are independent of the chosen cut, so the claim holds for every maximum cut simultaneously. Taking the even degree $d=\max\{4,2k\}$ answers the question. On admissible orders one may also take $d=\max\{3,2k-1\}$.

## Related Work

Delcourt and Ferber (Delcourt and Ferber 2015), Yuster (Yuster 2024), and Gutin, Hao, and Zhou (Gutin, Hao, and Zhou 2026) study Thomassen’s separate question about all sufficiently vertex-connected graphs. Ben-Shimon, Krivelevich, and Sudakov (Ben-Shimon, Krivelevich, and Sudakov 2011) study the resilience of the random regular graph against arbitrary edge deletions. Their vertex-connectivity resilience bound in the relevant range is above $d/2-\sqrt d$, not enough to apply directly to a maximum cut, which can discard $\lfloor d/2\rfloor$ incident edges. Here the ability to flip an entire cut component is what makes the global argument work at half degree.

## AI Usage

OpenAI Dot identified the question, derived the maximum-cut component argument, and checked the two random-graph inputs against their published statements. No computational search is used in the proof.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the component flip, the fixed-size configuration-model estimate, the $d=3$ cases, and the distinction between Problems 16 and 17.

## References

Ben-Shimon, Sonny, Michael Krivelevich, and Benny Sudakov. 2011. “Local Resilience and Hamiltonicity Maker–Breaker Games in Random Regular Graphs.” *Combinatorics, Probability and Computing* 20 (2): 173–211. <https://arxiv.org/abs/0911.4351>.

Bollobás, Béla. 1980. “A Probabilistic Proof of an Asymptotic Formula for the Number of Labelled Regular Graphs.” *European Journal of Combinatorics* 1 (4): 311–16. <https://doi.org/10.1016/S0195-6698(80)80030-8>.

Bordenave, Charles. 2020. “A New Proof of Friedman’s Second Eigenvalue Theorem and Its Extension to Random Lifts.” *Annales Scientifiques de l’École Normale Supérieure* 53 (6): 1393–1439. <https://doi.org/10.24033/asens.2450>.

Delcourt, Michelle. 2017. “Problem 17, Open Problems for the Barbados Graph Theory Workshop.” Workshop problem list, p. 7. <https://web.math.princeton.edu/~gjg2/barbadosopenproblems2017.pdf>.

Delcourt, Michelle, and Asaf Ferber. 2015. “On a Conjecture of Thomassen.” *Electronic Journal of Combinatorics* 22 (3): P3.2. <https://arxiv.org/abs/1410.4902>.

Friedman, Joel. 2008. “A Proof of Alon’s Second Eigenvalue Conjecture and Related Problems.” *Memoirs of the American Mathematical Society* 195 (910): viii+100. <https://arxiv.org/abs/cs/0405020>.

Gutin, Gregory, Y. Hao, and Y. Zhou. 2026. “An $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity.” <https://arxiv.org/abs/2609.23262>.

Yuster, Raphael. 2024. “Highly Connected Graphs Have Highly Connected Spanning Bipartite Subgraphs.” *Electronic Journal of Combinatorics* 31 (1): P1.67. <https://doi.org/10.37236/12084>.

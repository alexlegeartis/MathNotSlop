# Complete Graphs Maximize Antivoter Variance (1994)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

In the antivoter model, each vertex updates independently at rate one by choosing a uniform neighbour and taking the opposite of that neighbour’s spin. On a connected regular graph, let \(S\) be the stationary sum of the spins. Aldous and Fill ask:

> The open problem is to show that \(\mathrm{var}\ S\) is in fact maximized on the complete graph.

[Aldous and Fill, §14.4.1, immediately after Proposition 14.22, p. 478](https://www.stat.berkeley.edu/users/aldous/RWG/book.pdf#page=478); [HTML](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S4.html). The count of positive spins is \((n+S)/2\), so its variance is one quarter that of \(S\).

## Theorem and proof

Let \(P\) be a symmetric irreducible stochastic \(n\times n\) matrix with zero diagonal, \(n\ge2\). In the weighted antivoter model, site \(i\) chooses site \(j\) with probability \(P_{ij}\). For every stationary law,
\[
\operatorname{Var}S\le\frac{n(n-2)}{2n-3},
\]
with equality if and only if \(P_{ij}=1/(n-1)\) for all \(i\ne j\). This includes simple random walk on every connected regular graph.

For \(n=2\), the only matrix is the complete kernel, and the spins are opposite at stationarity. If the support is bipartite, summing \(P_{ij}\) across the cut in both directions shows that the two parts have equal sizes. Changing the sign on one part transforms the process into the voter model. A prescribed sequence of parent-to-child copies along a rooted spanning tree yields consensus with uniformly positive probability in a fixed time from every initial state. Iteration and absorption then imply that every original stationary law is a mixture of the two checkerboards, both with \(S=0\).

In the nonbipartite case put \(A=I+P\). This is positive definite, since \(z^{\mathsf T}Az=\frac12\sum_{i,j} P_{ij}(z_i+z_j)^2\) and a null vector would have to alternate along an odd cycle. Stationarity gives \(A\,\mathbb E\xi=0\), hence \(\mathbb E\xi=0\). Put \(C=\mathbb E[\xi\xi^{\mathsf T}]\), whose diagonal is identically one. For each distinct \(i,j\), stationarity of \(\xi_i\xi_j\) gives \((AC+CA)_{ij}=0\). In fact
\[
 AC+CA=D,\qquad D_{ii}=2\left(1+\sum_j P_{ij}C_{ij}\right),
\]
with \(D\) diagonal.

For any edge \(ij\), \(C_{ij}=-1\) would mean that all states in the stationary support are opposite on that edge. The support is closed under a legal update. Updating either endpoint from any neighbour would force opposite spins on every incident edge; propagating this to every edge contradicts an odd cycle. Thus \(C_{ij}>-1\) on every edge and \(D_{ii}>0\) at every site.

Since \(A\mathbf1=2\mathbf1\), summing the equation gives \(\sum_iD_{ii}=4\operatorname{Var}S\). Multiplying by \(A^{-1}\) and taking the trace gives \(\sum_i D_{ii}(A^{-1})_{ii}=2\operatorname{tr}C=2n\). The spectral measure at \(e_i\) has mass \(1/n\) at eigenvalue 2 from the constant vector and mean \(A_{ii}=1\); the rest has normalized mean \(m=(n-2)/(n-1)\). Jensen’s inequality yields
\[
 (A^{-1})_{ii}\ge \frac1{2n}+\frac{1-1/n}{m}=\frac{2n-3}{2(n-2)}.
\]
Substitution proves the bound. Equality, since all \(D_{ii}>0\), forces equality in Jensen at every vertex, so all \(e_i-n^{-1}\mathbf1\) lie in the \(m\)-eigenspace. The complement of the constants is their span, so \(P_{ij}=1/(n-1)\) for \(i\ne j\). Conversely, that matrix has exactly this spectrum and attains equality.

## Related Work

Donnelly and Welsh, “The antivoter problem: random 2-colourings of graphs” (1984), study the dual description by meeting walks and the parity of their jump counts. Aldous and Fill use that description in Proposition 14.22 for the general upper bound \(n/2\), and compute the exact variance on the complete graph. The present proof uses the covariance equation and a vertexwise inverse bound. [Rinott and Rotar (1997)](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/antivoter.pdf) study normal approximation. [Lipowski et al. (2025)](https://doi.org/10.1103/PhysRevE.111.024317) study phase transitions in a mixed Ising and voter–antivoter model on directed regular graphs. Those results do not give the finite-graph variance extremum. The normal-approximation question is separate from the variance problem treated here.

## AI Usage

OpenAI Dot derived the covariance equation, the vertexwise spectral bound, and the weighted extension and equality case.

## AI Reviewers

A separate OpenAI Dot agent checked the exact original scope, the matrix identities, and the bipartite and equality arguments.

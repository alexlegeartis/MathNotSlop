# A counterexample to Descartes’ rule for definite-coefficient matrix polynomials (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A real symmetric $2\times2$ matrix polynomial of degree $15$ with strictly definite or zero coefficients has just two coefficient sign alternations but at least six distinct positive eigenvalues. This disproves the unrestricted matrix-polynomial extension of Descartes' rule conjectured by Cameron and Psarrakos in 2019. The counterexample has integer coefficients, and its eigenvalue count is certified by seven rational evaluations of its scalar determinant. Reflection gives a counterexample to the negative-eigenvalue bound as well.

## Original conjecture
Cameron and Psarrakos ([Cameron–Psarrakos 2019](https://doi.org/10.7153/oam-2019-13-48)) consider the class $\mathcal S$ of Hermitian matrix polynomials whose coefficients are positive definite, negative definite, or zero. Let $P$ have size $n$, let $z_+(P)$ and $z_-(P)$ denote its numbers of positive and negative real eigenvalues counted with algebraic multiplicity, and let $\alpha(P)$ be the number of alternations in the coefficient signs, ignoring zero coefficients. The permanence count is $\pi(P)=\alpha(P(-\cdot))$. Their Theorem 3, p. 646, proves
$$
 z_+(P)\le n\alpha(P),\qquad z_-(P)\le n\pi(P)
\tag{1}
$$
for the hyperbolic subclass. On pp. 647, 650 and 651 they conjecture that (6), the pair of inequalities (1), holds throughout $\mathcal S$. We disprove this conjecture.

**Theorem.**
There is a real symmetric $2\times2$ matrix polynomial $P\in\mathcal S$ of degree $15$ with $\alpha(P)=2$ and $z_+(P)\ge6$. Its reflection disproves the negative-eigenvalue inequality in (1).


## An integer-coefficient example
Write
$$
 P(t)=A_0+A_{11}t^{11}+A_{12}t^{12}+A_{14}t^{14}+A_{15}t^{15},
 \qquad A_j=\begin{pmatrix}a_j&b_j\\b_j&d_j\end{pmatrix},
$$
with the following coefficients:

| $j$ | $a_j$ | $b_j$ | $d_j$ | $\det A_j$ |
|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 325 | 325 |
| 11 | 74 | −111 | 173 | 481 |
| 12 | −533 | −296 | −166 | 862 |
| 14 | −1 | 2 | −10 | 6 |
| 15 | 696 | 123 | 22 | 183 |


All unlisted coefficients are zero. Sylvester's criterion gives positive definiteness at indices $0,11,15$ and negative definiteness at $12,14$. The sign sequence of nonzero coefficients is therefore $+,+,-,-,+$, so $\alpha(P)=2$. In particular the proposed bound would be $z_+(P)\le4$. The leading coefficient is nonsingular, so $P$ is regular and its determinant has degree $30$.

Put $D(t)=\det P(t)$. Direct expansion gives
$$
\begin{aligned}
D(t)={}&325+24223t^{11}-173391t^{12}-335t^{14}+226222t^{15}\\
 &+481t^{22}-170205t^{23}+862t^{24}-469t^{25}\\
 &+156022t^{26}-54446t^{27}+6t^{28}-7474t^{29}+183t^{30}.
\end{aligned}
$$
Indeed, writing $D(t)=\sum_{\ell=0}^{30}c_\ell t^\ell$, each coefficient is
$$
 c_\ell=\sum_{i+j=\ell}(a_i d_j-b_i b_j),
$$
with zero triples at unlisted indices.

For nonnegative integers $p$ and positive integers $q$, set
$$
 N(p,q)=\sum_{\ell=0}^{30}c_\ell p^\ell q^{30-\ell},
 \qquad M(p,q)=\max(p,q)^{30}.
$$
Thus $N=q^{30}D(p/q)$, with $p^0=1$ also for $p=0$. The following exact rational substitutions certify alternating signs. The middle column is the integer $k$ defined by $kM\le N<(k+1)M$, which can be checked directly from the displayed coefficients.

| $t=p/q$ | $\lfloor N/M\rfloor$ | Sign of $D(t)$ |
|---:|---:|:---:|
| 0 | 325 | + |
| 2/3 | −228 | − |
| 1 | 2004 | + |
| 6/5 | −685 | − |
| 4/3 | 493 | + |
| 2 | −1930 | − |
| 50 | 33 | + |


Consequently the intermediate value theorem gives at least one root in each of the six disjoint open intervals
$$
 (0,2/3),\ (2/3,1),\ (1,6/5),\
 (6/5,4/3),\ (4/3,2),\ (2,50).
$$
These are six distinct strictly positive eigenvalues of $P$, so the bound $n\alpha(P)=4$ fails. For $Q(t)=P(-t)$ the coefficient definiteness condition is preserved, $\pi(Q)=\alpha(P)=2$ and $z_-(Q)=z_+(P)\ge6$, disproving the second bound.

## A version with no zero coefficients
The null coefficients are allowed in the original problem, but can also be eliminated. Replace $A_j$ by $\varepsilon I$ for $1\le j\le10$ and $A_{13}$ by $-\varepsilon I$, where $\varepsilon=1/1000$. This retains two sign alternations. At each of the seven evaluation points, write $s=\max(1,t)^{15}$ and $B=P(t)/s$. The normalized perturbation is $\tau I$ with $|\tau|\le11/1000$, and $|\operatorname{tr} B|\le326+247+699+11+718=2001$. Hence
$$
 |\det(B+\tau I)-\det B|
 =|\tau\operatorname{tr} B+\tau^2|<23.
$$
At those points $\det B=N/M$, whose absolute values are all at least $33$ by the table. The signs remain unchanged, proving the same counterexample with every coefficient strictly positive or negative definite.

## Related results and scope
Cameron's 2016 dissertation ([Cameron 2016](https://rex.libraries.wsu.edu/esploro/outputs/doctoral/On-the-computation-of-eigenvalues-spectral/99900581832701842)) identifies a matrix-polynomial generalization of Descartes' rule as a research direction, and the same-title work was presented in 2017 and 2018 before publication ([Cameron–Psarrakos 2018](https://jointmathematicsmeetings.org/meetings/national/jmm2018/1135_san_diego_prog.pdf#page=116)). The precise unrestricted definite-coefficient inequalities are documented in the 2019 article ([Cameron–Psarrakos 2019](https://doi.org/10.7153/oam-2019-13-48)), received in June 2018.

The original paper already proves (1) in the hyperbolic case (Theorem 3), for simultaneous diagonalization by congruence (Proposition 4 and its preceding argument), and for degree at most three (Theorem 7). Lemma 6 treats $\alpha=0,1,m$ for degree $m$. Its Example 5 on p. 648 disproves the different derivative-root-count bound (3), but does not disprove (6). The present example disproves (6) itself. The parity theorem in the original article is independent of these upper bounds and is not challenged.

Other work uses scalar Descartes' rule in the study of positive univariate polynomials ([Hong–Riggs 2023](https://arxiv.org/abs/2301.00331v4)), scalar characteristic polynomials in quantum systems ([Sauer et al. 2021](https://doi.org/10.1088/1751-8121/ac3469)), and scalar equilibrium equations ([Safitri et al. 2024](https://doi.org/10.55719/mv.v6i1.1094)). The multivariate signomial extension of Feliu and Telek ([Feliu–Telek 2022](https://doi.org/10.1016/j.aim.2022.108582)), and eigenvalue-containment results for matrix polynomials of Cameron and Psarrakos ([Cameron–Psarrakos 2020](https://doi.org/10.1016/j.laa.2019.09.037)), likewise address different problems. The construction above concerns the unrestricted definite-coefficient matrix-polynomial conjecture only. The positive and negative inequalities form one linked question; we claim neither the smallest degree of a counterexample nor the exact maximum number of positive roots.

## AI Usage
OpenAI Dot developed the counterexample, its exact arithmetic certificate, and the exposition.
## AI Reviewers
A separate OpenAI Dot research agent independently checked the original question, the mathematical proof and arithmetic certificate, and related literature.

# Sharp absolute inverse-LU bounds for tridiagonal matrices (1990)

Note 1885. Alexey Kravatskiy. Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027.

## Abstract

For a nonsingular real row-diagonally dominant tridiagonal matrix, the product of the entrywise absolute inverse LU factors is at most three times the absolute inverse, entrywise. The factor three is sharp in every dimension at least two, even as a supremum over strictly dominant matrices and strictly positive right-hand sides. The dimension-independent norm bound asked for by Higham in 1990 was already established by Huang, Liu and Zhu in 2014. We give a self-contained derivation of the sharp entrywise estimate using finite continued fractions, without asserting novelty relative to that earlier solution.

We write $|A|$ for the matrix of entrywise absolute values and use the infinity norm for vectors. For a nonsingular real tridiagonal matrix $A=LU$ that is weakly diagonally dominant by rows, Higham [1, p. 527, Theorem 4.2] proved that

$$
\bigl\||U^{-1}||L^{-1}|y\bigr\|_\infty
 \le (2N-1)\bigl\||A^{-1}|y\bigr\|_\infty
 \qquad(y\ge0),
$$

where $N$ is the order of the matrix. For the condition-estimation vector $y=|A||x|$ he also used the lower inequality $|A^{-1}|y\le|U^{-1}||L^{-1}|y$, which follows for all $y\ge0$ by the triangle inequality. He then asked:

> Can the factor $2N-1$ be replaced by an absolute constant independent of the dimension?
>
> [Higham, p. 527 (1990), paraphrased](https://eprints.maths.manchester.ac.uk/354/1/0611036.pdf#page=8).

The 2014 paper of Huang, Liu and Zhu [2] settled this conjecture, as its abstract and Janovská's review [3] attest. We establish the following comparison directly. Unlike the quoted norm question, it controls each matrix entry.

**Theorem 1**. Let $A$ be a nonsingular real tridiagonal matrix of order $N\ge1$ that is weakly diagonally dominant by rows. Then a no-pivot factorization $A=LU$ with unit lower triangular $L$ exists. For every lower–upper triangular factorization of $A$,

$$
|A^{-1}|\le |U^{-1}||L^{-1}|\le 3|A^{-1}|
$$

entrywise. Consequently the requested norm inequality holds with factor three for every $y\ge0$. If $N\ge2$, both the entrywise upper constant and the norm constant are sharp; the latter remains sharp as a supremum under strict row dominance and strictly positive $y$. For $N=1$ the absolute products agree.

*Proof.* *Positive pivots and inverse chains.* A zero diagonal entry of a row-dominant matrix would force its whole row to vanish, contradicting nonsingularity. Scale each row by the reciprocal diagonal entry, so the normalized matrix $B$ has diagonal 1, superdiagonal $-a_i$ and subdiagonal $-b_i$ (indices $0\le i<N$, with $b_0=a_{N-1}=0$), and $|a_i|+|b_i|\le1$. Extend $a_i,b_i$ by zero outside these indices, and write $p_i=a_i b_{i+1}$. The usual elimination pivots are

$$
d_0=1,\qquad d_{i+1}=1-p_i/d_i.
$$

They are positive even for weak dominance. Indeed, before any first nonpositive pivot, induction gives $d_i\ge1-|b_i|\ge|a_i|$: the correction $|p_{i-1}/d_{i-1}|\le|b_i|$ follows from the preceding bound and positivity. Thus a first nonpositive pivot would be zero and force $a_i=0$. Solve $Bx=e_i$, extending $x_N=0$. Forward elimination in the first $i$ rows yields $d_jx_j-a_jx_{j+1}=0$ for $j<i$, and the next row becomes $d_i x_i-a_i x_{i+1}=1$, impossible. All pivots are positive.

The normalized factors have $L_{ii}=1$, $L_{i+1,i}=-b_{i+1}/d_i$, and $U_{ii}=d_i$, $U_{i,i+1}=-a_i$. Direct multiplication proves $B=LU$. Define $u_{ij}=\prod_{s=i}^{j-1}(a_s/d_s)$ and $l_{ij}=\prod_{s=i}^{j-1}(b_{s+1}/d_s)$ for $i\le j$, empty products one. Their actual inverse entries are $U^{-1}_{ij}=u_{ij}/d_j$ for $i\le j$ and $L^{-1}_{ji}=l_{ij}$ for $i\le j$, with the other triangular entries zero, by multiplication and neighboring-term cancellation. These are Higham's inverse-chain formulas [1, p. 525, (3.6)–(3.7)]; he also factors the inverse-entry sum at $\max(i,j)$ in Theorem 3.3. Define, for $0\le m\le N-1-i$, the partial sum of the signed diagonal product

$$
g_i(m)=\sum_{k=i}^{i+m} T_{ik},\qquad T_{ik}=u_{ik}l_{ik}/d_k .
$$

*Finite continued fractions.* First assume strict dominance. Define the signed right return by the continued fraction $R_i(0)=0$, $R_i(m+1)=p_i/(1-R_{i+1}(m))$. Define $Q_i$ similarly with $|p_i|$. Induction using strict dominance gives $0\le Q_i(m)\le |a_i|$, $|R_i(m)|\le Q_i(m)$, and $Q_i(m+1)\ge Q_i(m)$. For example, the comparison denominator $1-Q_{i+1}(m)>|b_{i+1}|\ge0$, so $|p_i|/(1-Q_{i+1}(m))\le |a_i|$. The signed denominator is at least the comparison denominator. Subtracting successive fractions gives

$$
\left|R_i(m+1)-R_i(m)\right|\le Q_i(m+1)-Q_i(m).
$$

For $m=0$ this is equality. For the induction step use the difference formula $p/(1-y)-p/(1-x)=p(y-x)/((1-x)(1-y))$ and the comparison of both positive denominators and the preceding increment. Thus no infinite walk expansion is needed.

Set $l_i=1-d_i$. The same pivot estimate gives $|l_i|\le|b_i|$. The diagonal sum satisfies

$$
g_i(0)=1/d_i,\qquad g_i(m+1)=1/d_i+(p_i/d_i^2)g_{i+1}(m).
$$

The full signed diagonal entry is $g_i(N-1-i)$. The recurrence follows from the product formulas by separating the first term. Substituting $d_{i+1}=1-p_i/d_i$ verifies inductively

$$
g_i(m)=\frac1{d_i-R_i(m)}=\frac1{1-l_i-R_i(m)}.
$$

All denominators are positive by strict dominance.

*Controlling the variation.* Put $r_m=l_i+R_i(m)$, $V_m=|l_i|+Q_i(m)$ and $P_m=(V_m+r_m)/2$. Then $|r_0|\le V_0$, $|r_{m+1}-r_m|\le V_{m+1}-V_m$, and $V_m<1$. In particular $r_m\le P_m<1$, $P$ is nondecreasing, and each increase of $r$ is bounded by the corresponding increase of $P$. For $G(x)=1/(1-x)$, if $r$ decreases then the following left side is zero; if it increases use the same difference-of-reciprocals formula and $r\le P$:

$$
|G(r_{m+1})-G(r_m)|+G(r_{m+1})-G(r_m)
\le2(G(P_{m+1})-G(P_m)).
$$

Summing and using $G(r_0)\le G(P_0)$ yields

$$
G(r_0)+\sum_{j=0}^{m-1}|G(r_{j+1})-G(r_j)|+G(r_m)\le2G(P_m)\le4G(r_m),
$$

where the last inequality follows from $1-P_m\ge (1-r_m)/2$ since $V_m<1$. The sum $g_i$ starts with its positive term $1/d_i$ and successive increments $T_{ik}$; hence its total variation is $\sum_{k=i}^{i+m}|T_{ik}|\le3g_i(m)$. In particular the diagonal entry of $|U^{-1}||L^{-1}|$ is at most three times the (positive) diagonal entry of $B^{-1}$.

*Off-diagonal entries and weak dominance.* For general entries let $h=\max(i,j)$. Terms with $k<h$ vanish. For $k\ge h$, chain concatenation gives $U^{-1}_{ik}L^{-1}_{kj}=u_{ih}l_{jh}U^{-1}_{hk}L^{-1}_{kh}$. The whole signed sum and the whole sum of absolute values are respectively the diagonal sums at $h$ multiplied by $u_{ih}l_{jh}$ and its absolute value. Thus the same factor three holds entrywise, even when some links vanish. The triangle inequality proves the lower estimate.

For weak dominance replace $a_i,b_i$ by $t a_i,t b_i$ for $0\le t<1$, and let $t\uparrow1$. The pivots at 1 are positive by the earlier argument. The finite rational pivot recurrences and inverse entries are continuous at 1, so the inequality passes to the limit. To undo the row scaling, let $D$ denote the original diagonal matrix, so $A=DB$. If $B=L_0U_0$ is the normalized factorization, use $A=(DL_0)U_0$, or equivalently the unit-lower factors $DL_0D^{-1}$ and $DU_0$. For the former pair $A^{-1}=U_0^{-1}L_0^{-1}D^{-1}$ and the product of the absolute inverse factors is $|U_0^{-1}||L_0^{-1}||D^{-1}|$. Thus each column of both inverse absolute expressions is multiplied by the same nonnegative scalar, preserving the comparison. Any two nonsingular triangular LU factorizations differ by a diagonal matrix $C=L^{-1}L'=UU'^{-1}$, since this matrix is both lower and upper triangular. Indeed $U'^{-1}=U^{-1}C$ and $L^{-1}=CL'^{-1}$, so $|U'^{-1}||L'^{-1}|=|U^{-1}||C||L'^{-1}|=|U^{-1}||L^{-1}|$. This establishes the stated comparison for the original matrix and any no-pivot normalization. Multiplication by a nonnegative vector preserves the coordinate inequalities, and taking the largest coordinate gives Higham's infinity-norm estimate.

*Sharpness.* For sharpness let $0\le s\le1$, and take the $2\times2$ block $\left(\begin{smallmatrix}1&s\\-s&1\end{smallmatrix}\right)$ with identity entries appended in every larger dimension. The two triangular factors of the leading block are $L=\left(\begin{smallmatrix}1&0\\-s&1\end{smallmatrix}\right)$ and $U=\left(\begin{smallmatrix}1&s\\0&1+s^2\end{smallmatrix}\right)$. Direct inversion gives the first inverse column $(1,s)^T/(1+s^2)$ followed by zeros; the first diagonal entry of $|U^{-1}||L^{-1}|$ is $(1+2s^2)/(1+s^2)$. The norm $\||A^{-1}|e_1\|_\infty$ is exactly $1/(1+s^2)$ and $\||U^{-1}||L^{-1}|e_1\|_\infty\ge(1+2s^2)/(1+s^2)$. The bound just proved makes the norm ratio exactly three at $s=1$. Given any $c<3$, choose $0<s<1$ with $1+2s^2>c$. The matrix is then strictly dominant and the strict inequality against $c$ holds for the first coordinate vector. Replacing that vector by its sum with $t$ times the all-ones vector for sufficiently small $t>0$ preserves the strict inequality by continuity. The denominator is positive for a strictly positive right-hand side, since no row of $A^{-1}$ vanishes. This proves sharpness in every dimension at least two under the stronger restrictions. In dimension one the absolute inverse-factor product equals the absolute inverse, so the ratio is one whenever it is defined. ◻

## Related work and scope

Higham [1, p. 527] already exhibited a norm ratio approaching three: $A=\left(\begin{smallmatrix}1&1\\-\alpha&\alpha+1\end{smallmatrix}\right)$, $y=(1,1)^T$, $\alpha\to\infty$.

The 2014 abstract [2] and Janovská's review [3] confirm the earlier answer for real nonsingular row-dominant tridiagonal matrices with positive diagonal entries. The latter restriction is removable by row sign scaling. Our entrywise estimate is stronger than Higham's norm question, but the full article was unavailable for comparison; we claim no novelty relative to it. Dense and column-dominant matrices are outside our scope.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/13a9bb1d04524ace805cc56bc511f92f2d1b534c/results/analysis/higham-tridiagonal-absolute-lu-inverse-sharp/lean) verifies factorization existence, both entrywise bounds for arbitrary triangular normalizations, the norm bound for all nonnegative right-hand sides, sharpness (including strict dominance and positive right-hand sides) in each $N\ge2$, and dimension-one equality. The proof uses Mathlib without additional assumptions. All 22 modules were independently replayed; the six main axiom reports are standard-only.

Higham [1, p. 526, Theorem 4.1] proved the distinct direct-factor bound $|L||U|\le3|A|$ for row or column dominance. The earlier [`flpoint` formalization](https://github.com/BlueFatWhale/flpoint/blob/d5c0fa90c69c36f794f176c96f2dd4d293bb5aa3/LeanFpAnalysis/FP/Algorithms/LU/TridiagonalRecurrence.lean#L529) handles the column-dominant case under additional hypotheses; it is not an inverse-factor bound and is not imported.

## AI Usage

OpenAI Dot developed the proof and Lean code under Alexey Kravatskiy's direction.

## AI Reviewers

AI reviewers independently checked the sources, proof and Lean code. No human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/84db3add32d8b4e5a032620d7e53236736b4c507/results/analysis/higham-tridiagonal-absolute-lu-inverse-sharp/note.pdf) used signed walks. We now use continued fractions and a weak-pivot argument.

## References

[1] Nicholas J. Higham. Bounding the error in Gaussian elimination for tridiagonal systems. *SIAM Journal on Matrix Analysis and Applications* 11(4):521–530, 1990. [DOI](https://doi.org/10.1137/0611036), [author archive](https://eprints.maths.manchester.ac.uk/354/1/0611036.pdf)

[2] Rong Huang, Jianzhou Liu and Li Zhu. Accurate solutions of diagonally dominant tridiagonal linear systems. *BIT Numerical Mathematics* 54(3):711–727, 2014. [DOI](https://doi.org/10.1007/s10543-014-0481-5)

[3] Drahoslava Janovská. Review of Huang, Liu and Zhu, “Accurate solutions of diagonally dominant tridiagonal linear systems”. zbMATH Open, Zbl 1310.65032. [Review reproduced in MaRDI](https://portal.mardi4nfdi.de/wiki/Item:Q466809)

# Recovery bounds and matching variance for pair-capacity dictionaries (2008/2010)

## Historical questions and decisive idea

Joseph Shtok and Michael Elad, *Analysis of Basis Pursuit via Capacity Sets*, J. Fourier Anal. Appl. 14 (2008), 688–711 [DOI](https://doi.org/10.1007/s00041-008-9036-y). The two exact questions are verified in the authors' [arXiv version, April 2010](https://arxiv.org/abs/1004.4329v1), pp. 14–15. The full journal text was not accessible.

Let \(D\) be a real full-row-rank \(N\times L\) matrix with \(N<L\), all columns of Euclidean norm one. Write \(\Omega=\{1,\ldots,L\}\) for its column labels, and \(E=\{\{i,j\}:i,j\in\Omega,i<j\}\) for the set of unordered distinct pairs of size \(M=\binom L2\). For a signal \(v\in\mathbb R^N\), problem \((P_0)\) minimizes the number \(\|\alpha\|_0\) of nonzero entries under \(D\alpha=v\); problem \((P_1)\) minimizes \(\|\alpha\|_1=\sum_i|\alpha_i|\) under the same constraint. In the source's Definition 1.1 and preceding definition, pp. 2–3, \(S(D)\) consists of signals having a unique \(P_0\) minimizer. The source's Definition 1.1 refers to signals in \(S(D)\) admitting a representation with a specified support. We use its intended sparse-support convention in proving the positive bound: a support is reconstructible when \(P_1\) and \(P_0\) have that same unique minimizer for every such signal whose unique sparse solution has that support. The strict nullspace criterion assures recovery of a representation on that support, not that an arbitrary nonsparsest representation is sparsest. The negative witnesses in §5 are themselves unique sparse representations, so the negative conclusions are valid in both conventions. Write \(P(\ell)\) for the probability of reconstructibility of a uniformly chosen support of size \(\ell\).

For each pair define the capacity
\[
 Q_{ij}=\max\{|\delta_i|+|\delta_j|:\delta\in\ker D,\ \|\delta\|_1=1\}.
\]
The maximum is attained by compactness, since the nontrivial nullspace has a nonempty compact unit sphere. Extend the array symmetrically for \(i\ne j\). Write
\[
 \mu=\frac1M\sum_{i<j}Q_{ij},\qquad \sigma^2=\frac1M\sum_{i<j}(Q_{ij}-\mu)^2.
\]
Let \(\ell=2n\) be even, \(2\le\ell\le L\), let \(\Gamma\) be a uniformly chosen \(\ell\)-element subset of \(\Omega\), and conditional on \(\Gamma\) take a uniform perfect matching \(\mathcal I\) of its vertices into \(n\) unordered pairs. The original random variable \(x_\ell=\sum_{e\in\mathcal I}Q_e\) is the cost of this matching. The comparison variable \(y_\ell=\sum_{r=1}^nQ_{E_r}\) uses independent uniform unordered edges \(E_r\in E\) with replacement. This is the independent-pair convention used in the original variance. Both expectations are \(n\mu\) (the source's Appendix B); \(\operatorname{var}(y_\ell)=n\sigma^2\).

Conjecture B [p. 14, Eq. (3.7)](https://arxiv.org/pdf/1004.4329v1#page=14) asserts, for \(\ell\mu<1\), the strict bound
\[
 P(\ell)>\frac{(1/2-n\mu)^2}{n\sigma^2+(1/2-n\mu)^2}.
\]
The separate explicit open question [p. 15, Eq. (3.8)](https://arxiv.org/pdf/1004.4329v1#page=15) is whether \(\operatorname{var}(x_\ell)\le\operatorname{var}(y_\ell)\).

Positive correlations can arise between disjoint pair weights even for actual dictionary capacities. However if a support admits any matching with cost below \(1/2\), it is reconstructible by the known strict nullspace criterion. Thus one may first average all matchings conditional on the support and apply a one-sided probability inequality to that average, rather than to the noisy choice of one matching. This average is an order-two finite-population statistic whose variance can be computed exactly by separating additive row effects from row-zero interactions.

## 2. Exact matching variance and failure of original Eq. (3.8)

Set \(c_{ij}=Q_{ij}-\mu\) for distinct indices (centered pair capacities), \(U=\sum_{i<j}c_{ij}^2=M\sigma^2\), and \(r_i=\sum_{j\ne i}c_{ij}\). Thus \(\sum_{i<j}c_{ij}=0\) and \(\sum_i r_i=0\). For L≥4 define \(H=\binom{L-2}{2}\), the number of possible unordered edges disjoint from a given edge. If \(n\ge2\) take a uniformly random ordering of the matching. Its first two edges form a uniform ordered pair of disjoint edges, by permutation symmetry; similarly every pair of distinct slots. For a fixed edge \(\{i,j\}\),
\[
 \sum_{\{k,l\}\cap\{i,j\}=\varnothing}c_{kl}
 =-(r_i+r_j-c_{ij})=c_{ij}-r_i-r_j.
\]
This follows because all edges meeting \(i\) or \(j\) have total weight \(r_i+r_j-c_{ij}\) (their shared edge counted once). Multiplying by \(c_{ij}\) and summing over unordered edges gives
\[
 \sum_{\text{ordered disjoint }e,f}c_ec_f
 =U-\sum_i r_i^2,
\]
since \(\sum_{i<j}c_{ij}(r_i+r_j)=\sum_i r_i\sum_{j\ne i}c_{ij}=\sum_i r_i^2\). Hence the covariance of two distinct matching slots is
\[
  \frac{U-\sum_i r_i^2}{M H}.
\]
Individual matching slots are uniform edges, so the exact variance identity is
\[
 \operatorname{var}(x_\ell)
 =n\sigma^2+n(n-1)\frac{U-\sum_i r_i^2}{M H}. \tag{1}
\]
For \(n=1\) the random pair sum equals a single uniform edge in law, so the variance comparison is equality for all L. Formula (1) shows, for n≥2, the disputed inequality holds iff \(\sum_i r_i^2\ge U\). In general there is instead the sharp universal bound
\[
 \operatorname{var}(x_\ell)\le n\sigma^2\left(1+\frac{n-1}{\binom{L-2}{2}}\right). \tag{2}
\]
Equality holds if all centered row sums vanish. This factor is sharp among all nonconstant symmetric arrays on unordered pairs for each L≥4 where matching size n≥2: a centered array taking alternating signs around a fixed 4-cycle and zero on other edges has U>0 and every row sum zero. Shifting by a constant gives a nonnegative weight example. For actual dictionary capacity matrices, equality is also attained by the explicit family below for infinitely many dimensions; no claim that every L admits a nonconstant actual capacity array attaining equality.

## 3. Actual normalized dictionaries giving counterexamples within the original threshold

Choose integers \(g\ge2,s\ge3\), and form a real dictionary from g mutually orthogonal copies of the s vertices of a regular simplex in its \((s-1)\)-dimensional hyperplane, each column normalized to unit length. Explicitly, in the hyperplane \(\{v\in\mathbb R^s:\sum_jv_j=0\}\) take columns \(\sqrt{s/(s-1)}(e_i-\mathbf 1/s)\), where \(e_i\) is the ith coordinate vector and \(\mathbf 1\) is the all-one vector. Represent the g orthogonal hyperplanes in orthonormal coordinates in \(\mathbb R^{g(s-1)}\). Then D is a real full-row-rank dictionary of \(L=gs\) unit columns in \(N=g(s-1)<L\) rows. Its nullspace consists exactly of vectors \(\delta\) constant on each of g groups, with that constant \(a_j\) on group j; \(\|\delta\|_1=s\sum_j|a_j|\). This follows because each simplex block has kernel precisely the span of its all-one coefficient vector, and different blocks lie in mutually orthogonal subspaces.

Directly from the capacity definition,
\[
 Q_{ij}=
 \begin{cases}
 2/s,&i,j\text{ in the same group},\\
 1/s,&i,j\text{ in different groups}.
 \end{cases} \tag{3}
\]
For the same group, \(2|a|\le2/s\) attained placing all normalized nullspace mass there. For distinct groups, \(|a|+|b|\le1/s\) attained placing all mass in one of them. Every row has exactly \(s-1\) high entries and \(L-s\) low entries, so the centered row sums vanish and \(\sigma^2>0\). The high-pair frequency is
\[
 f=\frac{g\binom{s}{2}}{\binom L2}=\frac{s-1}{L-1}\in(0,1).
\]
Thus \(\mu=(1+f)/s\), \(\sigma^2=f(1-f)/s^2\). This family satisfies equality in (2) and strictly contradicts Eq. (3.8) whenever n≥2. It also satisfies the source's relevant regime: take \(s=8,g=2,L=16,N=14,\ell=4,n=2\). Then \(\mu=(1+7/15)/8=11/60\), \(\ell\mu=11/15<1\). Also \(\sigma^2=7/1800>0\) and \(H=\binom{14}{2}=91\). Hence \(\operatorname{var}(x_4)=(1+1/91)\operatorname{var}(y_4)\), contradicting the original open comparison strictly even with a feasible \(\ell\) and nondegenerate capacity matrix.

## 4. Corrected Conjecture B by averaging the matching, not changing its variance

Define the conditional mean of the matching sum on a support:
\[
 Z_\Gamma=\mathbb E[x_\ell\mid\Gamma]
 =\frac{1}{\ell-1}\sum_{i<j,\ i,j\in\Gamma}Q_{ij}. \tag{4}
\]
Each pair inside \(\Gamma\) belongs to its uniform matching with probability \(1/(\ell-1)\), proving the equality. Every matching covers \(\Gamma\), so for a nullspace vector of normalized \(\ell_1\) mass 1,
\[
  \sum_{i\in\Gamma}|\delta_i|
  \le \sum_{\{i,j\}\in\mathcal I}Q_{ij}.
\]
The right hand side dominates the source criterion for every matching. A support with \(Z_\Gamma<1/2\) therefore has some matching of cost below \(1/2\), implying the strict nullspace criterion and uniform \(\ell_1\) recovery. Equivalently a support failing reconstructibility must have \(Z_\Gamma\ge1/2\). This argument uses the known sufficient nullspace criterion, not new combinatorial characterization of all supports.

We compute the variance of \(Z_\Gamma\), which is averaged over a uniform subset \(\Gamma\). For L≥4 put
\[
 a_i=\frac{r_i}{L-2},\quad
 b_{ij}=c_{ij}-a_i-a_j,\qquad
 \sigma_A^2=\frac1M\sum_{i<j}(a_i+a_j)^2,\quad
 \sigma_B^2=\frac1M\sum_{i<j}b_{ij}^2.
\]
Then \(\sum_i a_i=0\), \(\sum_{j\ne i}b_{ij}=r_i-[(L-1)a_i+\sum_{j\ne i}a_j]=r_i-(L-2)a_i=0\), and the edge arrays \(a_i+a_j\) and \(b_{ij}\) are orthogonal under the uniform edge inner product, since \(\sum_{i<j}(a_i+a_j)b_{ij}=\sum_i a_i\sum_{j\ne i}b_{ij}=0\). Hence \(\sigma^2=\sigma_A^2+\sigma_B^2\). It follows from (4) that
\[
 Z_\Gamma-n\mu=\underbrace{\sum_{i\in\Gamma} a_i}_{A_\Gamma}
 +\underbrace{\frac1{\ell-1}\sum_{i<j,\ i,j\in\Gamma} b_{ij}}_{B_\Gamma}.
\]
Both means are zero: the support is uniform, the a_i have zero sum, and summing b's zero-row conditions gives zero total over unordered pairs.

For integers j between 1 and 4 let \(p_j=(\ell)_j/(L)_j\), with falling factorial \((x)_j=x(x-1)\cdots(x-j+1)\); if \(j>\ell\), put \(p_j=0\). This is the probability that a fixed set of j distinct indices belongs to \(\Gamma\). Orthogonality under the subset draw follows by expanding the cross term:
\[
 (\ell-1)\mathbb E[A_\Gamma B_\Gamma]
 =\sum_{i<j} b_{ij}\left[p_2(a_i+a_j)+p_3\sum_{k\notin\{i,j\}}a_k\right]
 =(p_2-p_3)\sum_{i<j}b_{ij}(a_i+a_j)=0.
\]
The additive part's variance is the elementary sampling-without-replacement variance,
\[
 \operatorname{var}(A_\Gamma)=(p_1-p_2)\sum_i a_i^2
 =\frac{\ell(L-\ell)}{L(L-1)}\sum_i a_i^2,
\]
as the sum over ordered distinct index products is \(-\sum_i a_i^2\). Also \(\sum_{i<j}(a_i+a_j)^2=(L-2)\sum_i a_i^2\), by expansion and \(\sum a_i=0\). Hence
\[
 \operatorname{var}(A_\Gamma)=n\sigma_A^2\frac{L-\ell}{L-2}. \tag{5}
\]

For the residual array let \(B=\sum_{i<j}b_{ij}^2=M\sigma_B^2\). The ordered sum of products of two distinct edges sharing a vertex equals
\[
 \sum_i\left[\left(\sum_{j\ne i}b_{ij}\right)^2-\sum_{j\ne i}b_{ij}^2\right]=-2B.
\]
Since the residual array also has zero total, the ordered product sum of two disjoint edges is \(B\) (the total squared sum is diagonal B plus overlapping -2B plus disjoint). Consequently
\[
 \operatorname{var}(B_\Gamma)=\frac{B}{(\ell-1)^2}(p_2-2p_3+p_4).
\]
Using \(Mp_2=\ell(\ell-1)/2=n(\ell-1)\), and
\[
 1-2\frac{\ell-2}{L-2}
       +\frac{(\ell-2)(\ell-3)}{(L-2)(L-3)}
 =\frac{(L-\ell)(L-\ell-1)}{(L-2)(L-3)},
\]
gives
\[
 \operatorname{var}(B_\Gamma)
 =n\sigma_B^2
  \frac{(L-\ell)(L-\ell-1)}{(\ell-1)(L-2)(L-3)}. \tag{6}
\]
The formula is valid at \(\ell=2\) or \(\ell=L,L-1\) with the indicated zero factors; for \(\ell=2\) the \((\ell-2)(\ell-3)\) numerator is zero. The exact combined formula for \(\operatorname{var}(Z_\Gamma)\) is the sum of (5) and (6). In particular
\[
 V:=\operatorname{var}(Z_\Gamma)\le n\sigma^2 , \tag{7}
\]
with strict inequality if \(\ell>2\) and \(\sigma^2>0\), since then both ratios in (5),(6) are strictly less than 1. The proof for L<4 is already immediate as every positive even allowed support size is \(\ell=2\) so \(Z_\Gamma\) is one uniform edge and \(V=\sigma^2\). For L≥4, \(\ell=2\) also gives equality in (7). This is the standard order-two finite-population orthogonal decomposition (see prior Zhao–Chen1990 and Bloznelis–Götze2001), supplied explicitly to make the application self-contained. No new ANOVA identity asserted.

Let \(d=1/2-n\mu>0\) be the original feasibility condition \(\ell\mu<1\) (since \(\mu>0\) for a nontrivial dictionary nullspace). From (4) and the nullspace criterion,
\[
 P(\ell)\ge\Pr(Z_\Gamma<1/2).
\]
Cantelli's one-sided inequality for the centered variable \(Z_\Gamma-n\mu\) gives
\[
 \Pr(Z_\Gamma\ge1/2)\le\frac{V}{V+d^2}
\]
(in case V=0 the event is impossible as d>0). Indeed for every \(b\ge0\), on \(Z_\Gamma-n\mu\ge d\) the nonnegative square \((Z_\Gamma-n\mu+b)^2\) is at least \((d+b)^2\), yielding \((V+b^2)/(d+b)^2\); choosing \(b=V/d\) proves the stated inequality. Therefore
\[
 P(\ell)\ge\frac{d^2}{V+d^2}
 \ge\frac{(1/2-(\ell/2)\mu)^2}{(\ell/2)\sigma^2+(1/2-(\ell/2)\mu)^2}. \tag{8}
\]
This is the intended bound with the exact source’s right-hand side, even though its attempted variance comparison for a randomly sampled partition is false. The first inequality in (8) with explicit V from (5),(6) is a stronger corrected bound. It can be evaluated from the known pair capacities plus centered row sums, without sampling any matchings. No runtime/empirical performance claim beyond the finite formula.

When \(\ell>2,\ \sigma^2>0\), the strict comparison V<nσ² makes the final inequality in (8) strict, proving the source's printed strict conjecture in that nondegenerate range. If \(\sigma^2=0\), then the right hand side is 1 and P=1, so it cannot be strict. There is also a nondegenerate literal strictness failure at \(\ell=2\), as follows.

## 5. Nondegenerate sharp counterexample to the printed strict sign

Use the real normalized simplex-block dictionary (3) with \(s=4,g=2,L=8,N=6\) and \(\ell=2\). The proportion of pairs within one block is \(f=3/7\), hence their capacity is \(1/2\) and the other \(4/7\) have capacity \(1/4\). All cross-block pairs are reconstructible by the strict nullspace criterion even under the literal broader representation convention: any representation with one nonzero entry per block is already the unique sparsest representation, because a nonzero constant shift in either block creates at least three nonzeros instead of one. Every same-block pair is **not** uniformly reconstructible in the source's precise sense, which restricts to signals with a unique \(\ell_0\) minimizer (the set \(S(D)\) defined on p2). Take distinct positive coefficients 1 and 2 on the selected pair, and zero elsewhere. Every feasible vector with the same measurement is obtained by adding a constant independently on each block. A shift \(t\neq0\) on the first block creates two nonzeros at the complementary pair; in addition it retains at least one of the selected two coefficients (they cannot both be canceled by the same shift). Thus its support size is at least three. A nonzero shift on the other block adds four nonzeros. Consequently the original vector is the unique sparsest feasible vector, of size exactly two, and its signal belongs to \(S(D)\).

For the first block the \(\ell_1\) norm after translation is \(|1+t|+|2+t|+2|t|\ge3\), by the two triangle inequalities \(|1+t|+|t|\ge1\) and \(|2+t|+|t|\ge2\). Equality holds throughout \(t\in[-1,0]\). The other block attains its minimum only at shift zero. Hence the \(\ell_1\) minimizers include an entire segment, whereas the unique \(\ell_0\) minimizer corresponds to \(t=0\). The source's reconstructible condition fails even when restricted to \(S(D)\), and a vector with exactly the specified support supplies the witness. 

Consequently \(P(2)=4/7\). Here \(\mu=5/14<1/2\), \(\sigma^2=(1/2-1/4)^2(3/7)(4/7)=3/196>0\), and \(d=1/2-\mu=1/7\). The source's right side is \(d^2/(\sigma^2+d^2)=(4/196)/(3/196+4/196)=4/7\) exactly. The literal strict sign is therefore false, in its threshold regime \(2\mu<1\), without relying on the trivial zero-variance endpoint. This proves sharpness of the non-strict corrected Conjecture B on the original dictionary class.

## Related Work

The sufficient recovery criterion is classical (Donoho–Elad, 2003). The finite-population orthogonal decomposition and exact variance of the conditional mean are instances of the order-two theory of Zhao–Chen (1990) and Bloznelis–Götze (2001), Eq. (2.6). The new content here is its use to bypass the disproved random-matching variance step, and explicit normalized dictionary examples attaining the sharp comparisons. The source's 2008 journal full text could not be inspected; the exact two questions are verified in the authors' 2010 arXiv version. No absolute historical firstness is asserted.

Research led by OpenAI Dot. Independent mathematical, source and scoped-priority review by OpenAI Dot. No human or proof-assistant verification is claimed.

# Original question

In 1989 Álvarez discussed the problem of obtaining better-than-exponential bounds in the Euclidean $L^p$ setting (Álvarez 1989, 155–57). Her question appears as Problem 1 of Derrick’s report of the 1989 singular integral operators conference (Derrick 1993, 23–24). For an element $K$ of the stated class that is self-adjoint on $L^2$, Problem 1 asks:

> “Is it possible to find” $C>0$ and $\mu\in\mathbb R$ such that $$\|e^{2\pi itK}\|_{\mathcal M}\le C(1+|t|)^\mu
>              \qquad(t\in\mathbb R)?$$ *Álvarez, in Derrick, Problem 1, p. 24 (Derrick 1993).*

Here the Euclidean algebra norm takes an infimum over representations $S=\operatorname{Op}(\rho)+R$ of the sum of finite symbol seminorms and remainder norms. The latter test $R$, $D_jR$, and $RD_j$ on the fixed conjugate $L^p$ range. The symbol contribution in Derrick’s display is printed with an inner infimum over derivative constants, rather than a sum or maximum. Our lower bound will use only the remainder norm, so it applies both to the natural norm in (Álvarez 1989, sec. 1) and to the literal printed quantity. Each fixed admissible symbol still has finite zeroth and first frequency-derivative bounds (the required derivative order is at least one). The proof also applies to the Euclidean class in (Álvarez 1989, sec. 1), whose endpoint remainder norms use Sobolev regularity and whose symbol has finitely many components: the maximum of their finitely many seminorm bounds is equivalent to their sum. The known $p=2$ and compact-manifold settings are not under consideration.

# A regularizing counterexample



**Theorem 1**. *Fix $1<p_0<2$ and $p=p_0/(p_0-1)$. There is an $L^2(\mathbb R)$-self-adjoint element $K$ of Álvarez’s Euclidean remainder class for which $$\|e^{2\pi itK}\|_{\mathcal M}\ge c\bigl(e^{\eta t}-1\bigr),\qquad t\ge0,$$ with $c,\eta>0$ in the stated algebra norm controlling $L^p$. This estimate also holds for the literal printed infimum. For the natural norm it implies a lower bound of the form $c' e^{\eta t}$ for large $t$. In fact the $L^p$ operator norm grows exponentially for every fixed $p\ne2$, with an exponent that can depend on $p$.*





*Proof.* Let $A_0$ be the adjacency operator of the infinite $3$-regular tree and let $A$ be the direct sum of countably many copies of $A_0$. Enumerate all vertices by $j\geq1$. It is bounded on every $\ell^p$ by regularity and is self-adjoint on $\ell^2$. Fix a real $b\in C_c^\infty((-1/4,1/4))$ of $L^2$-norm one. Define $b_j(x)=b(x-2^j)$ and $$Jv=\sum_j v_j b_j,\qquad Bf=\bigl(\int f b_j\bigr)_j .$$ Disjoint support gives $\|J\|_{\ell^p\to L^p}=\|b\|_p$, $\|B\|_{L^p\to\ell^p}\leq\|b\|_{p'}$, and $BJ=I$. On $L^2$, $B=J^*$. Set $K=JAB$. It is self-adjoint on $L^2$. The operator $D^kKD^\ell$, initially tested on smooth functions, is bounded on every $L^p$: replace the output bump by its $k$-th derivative and the input bump by its $\ell$-th derivative, with the integration-by-parts sign. This also gives boundedness from $W^{-\ell,p}$ to $W^{k,p}$: in the usual sum-of-distributional-derivatives description of integer negative Sobolev spaces, apply the same bound to each summand. In any ambient finite dimension one can use translates of a compactly supported bump along the first coordinate and repeat the mixed derivative bounds. Thus $K$ is admissible with zero symbol. So is $e^{2\pi itK}$ with the identity symbol and remainder $J(e^{2\pi itA}-I)B$, by the exponential series and the same derivative argument.

Fix $p>2$. For $z=-i\varepsilon$ with $\varepsilon>0$ small, the distinct roots of $2r^2-zr+1=0$ have moduli less than $2^{-1/p}$: at $\varepsilon=0$ they have modulus $2^{-1/2}$. Define $h_0=1,\ h_1=z/3$, and $2h_{n+1}=zh_n-h_{n-1}$. The sequence is a linear combination of the powers of those roots. Viewed as a radial function on one tree, extended by zero to the other copies, it belongs to $\ell^p$ since the sphere of radius $n\ge1$ has size $3\cdot2^{n-1}$. The root equation and the recurrence give $Ah=zh$. Consequently $\|e^{2\pi itA}\|_{\ell^p\to\ell^p}\geq e^{2\pi\varepsilon t}$ for $t\ge0$. The $p<2$ conclusion follows by duality at the conjugate exponent, with time reversal giving the same norm by complex conjugation of this real operator. The same identity $B e^{2\pi itK}J=e^{2\pi itA}$ bounds the $L^p$ norm from below.

To bound the *infimum* norm, consider any admissible representation $S=\operatorname{Op}(\rho)+R$. The compression $BRJ$ has $\ell^p$ norm at most $\|b\|_p\|b\|_{p'}\|R\|_{p\to p}$. In the compression of the symbol part, the $(i,j)$ entry is the integral against $b_i(x)$ of the inverse Fourier integral with phase $2\pi(x-2^j)\xi$ and amplitude $\rho(x,\xi)\widehat b(\xi)$, with a consistent Fourier sign convention. Diagonal entries are bounded by $C_b\sup|\rho|$. For $i\ne j$, integration by parts once in $\xi$ gives the bound $$\frac{C_b}{|2^i-2^j|}\left(\sup|\rho|+\sup|\partial_\xi \rho|\right);$$ the bump Fourier transform and its derivative are integrable, and $x$ on the support of $b_i$ is uniformly separated from $2^j$ in proportion to $|2^i-2^j|$. For a fixed symbol, the off-diagonal part of the compressed symbol on indices $i,j\ge J_0$ tends to zero in $\ell^p$ operator norm as $J_0\to\infty$. Indeed, for $i\ge J_0$ the reciprocal distances with $J_0\le j<i$ sum to at most $(i-1)2^{1-i}$, and those with $j>i$ sum to at most $2^{1-i}$. The same estimates hold for columns, and the Schur bound applies. No uniformity over symbols is required.

For a bounded matrix $T$ on the coordinates of a single copy, put $Q(T)=T-\operatorname{diag}(T)$. Since $|T_{jj}|\le\|T\|_{\ell^p\to\ell^p}$, the diagonal deletion operator $Q$ has norm at most $2$. On each copy the compression of $B e^{2\pi itK}J$ is exactly $e^{2\pi itA_0}$. Its diagonal has norm at most $1$, by $\ell^2$ unitarity, so $$\bigl\|Q(e^{2\pi itA_0})\bigr\|_{\ell^p\to\ell^p}
 \ge e^{2\pi\varepsilon t}-1.$$ There are copies all of whose coordinate indices exceed any prescribed $J_0$, since only finitely many copies meet the first $J_0$ indices. For any one representation $e^{2\pi itK}=\operatorname{Op}(\rho)+R$, restrict to one such copy, apply $Q$, and then send $J_0\to\infty$. The off-diagonal symbol part disappears, giving $$e^{2\pi\varepsilon t}-1
   \le 2\|b\|_p\|b\|_{p'}\|R\|_{p\to p}.$$ Thus the lower bound is uniform over all representations even if the symbol seminorm contribution is discarded entirely. Taking the infimum proves the claim. ◻



# Related Work

The nonreal $\ell^p$ spectrum of homogeneous-tree adjacency is classical; see (Figà-Talamanca and Nebbia 1991, Chapter II). The exponential behavior on the homogeneous tree itself was known: [Setti (1998)](https://doi.org/10.1090/S0002-9947-98-02042-X) gives complex-time heat-operator norm estimates, including imaginary time. The proof above needs only the radial recurrence. The point here is that the Euclidean remainder class admits this behavior, and that minimizing over all decompositions cannot remove it. Álvarez treats the compact-manifold case in (Álvarez 1989), and Álvarez and Hounie give a calculus for a single operator from a genuine smooth Hörmander symbol class in (Álvarez and Hounie 1996). The latter is not the algebra permitting arbitrary operator remainders with the derivative norm bounds used here. Álvarez explicitly revisited the Euclidean $L^p$ obstruction in (Álvarez 2000, 82, 86).

# AI Usage

OpenAI Dot developed the disjoint smooth bump realization and the decomposition-independent compression bound, and wrote the proof.

# AI Reviewers

A separate OpenAI Dot research agent independently checked the original Álvarez and Derrick statements, the remainder norm conditions, the tree spectral argument, the compression bound, and related work. The independent reviewer also found the printed infimum issue and supplied the disjoint-copy strengthening. A later independent review checked the exact source scope and identified the earlier homogeneous-tree estimates.





Álvarez, Josefina. 1989. “Functional Calculi for Pseudodifferential Operators, III.” *Studia Mathematica* 95 (2): 155–73. <https://doi.org/10.4064/sm-95-2-155-173>.





———. 2000. “The Weyl Correspondence as a Functional Calculus.” In *Algebraic Analysis and Related Topics*, 53:79–88. Banach Center Publications. <https://matwbn.icm.edu.pl/ksiazki/bcp/bcp53/bcp5314.pdf>.





Álvarez, Josefina, and Jorge Hounie. 1996. “Functions of Pseudo-Differential Operators of Non-Positive Order.” *Journal of Functional Analysis* 141: 45–59. <https://doi.org/10.1006/jfan.1996.0121>.





Derrick, William R. 1993. “Open Problems in Singular Integral Theory.” *Journal of Integral Equations and Applications* 5 (1): 23–28. <https://doi.org/10.1216/jiea/1181075725>.





Figà-Talamanca, Alessandro, and Claudio Nebbia. 1991. *Harmonic Analysis and Representation Theory for Groups Acting on Homogeneous Trees*. Cambridge University Press. <https://doi.org/10.1017/CBO9780511662324>.

Setti, Alberto G. 1998. “$L^p$ and Operator Norm Estimates for the Complex Time Heat Operator on Homogeneous Trees.” *Transactions of the American Mathematical Society* 350 (2): 743–768. <https://doi.org/10.1090/S0002-9947-98-02042-X>.

# Original question

Pietsch asks:

> Does $\mathcal L_q^{\mathrm{hilb}}\subseteq\mathcal L_p^{\mathrm{app}}$ hold whenever $1/q\ge1/p+1$? *Pietsch, Question A, p. 375 (2015) (Pietsch 2015).*

For a bounded operator $S:X\to Y$ between real or complex Banach spaces, use the indexing $$a_j(S)=\inf_{\operatorname{rank}F<j}\|S-F\|,\qquad
 h_j(S)=\sup_{\|A\|,\|B\|\le1} a_j(BSA)\qquad(j\ge1),$$ where $A:\ell^2\to X$ and $B:Y\to\ell^2$. The two ideals consist of operators with $(h_j)\in\ell_q$ and $(a_j)\in\ell_p$, respectively. We prove the inclusion for every $0<p,q<\infty$ in the stated range.

# The product comparison



**Theorem 1**. *For every bounded $S$ and integer $n\ge1$, $$\prod_{j=1}^n a_j(S)\le n^n\prod_{j=1}^n h_j(S).$$ In particular, $a_n(S)\le n(\prod_{j=1}^n h_j(S))^{1/n}$.*





*Proof.* If $a_n(S)=0$, the product assertion is automatic. Otherwise fix $0<\varepsilon<1$. Start with $R_1=S$, and at step $j\le n$ choose $x_j\in B_X$, $y_j^*\in B_{Y^*}$ with $$p_j=y_j^*(R_jx_j)\ge (1-\varepsilon)\|R_j\|
       \ge (1-\varepsilon)a_j(S)>0.$$ Use an approximate norm maximizer and a norming Hahn–Banach functional; a phase can be chosen to make the value positive. The second inequality holds because $S-R_j$ has rank at most $j-1$. Define the next residual by $$R_{j+1}x=R_jx-\frac{y_j^*(R_jx)}{p_j}R_jx_j.$$ This maintains the rank assertion. For the $n\times n$ matrix $M=(y_i^*(Sx_k))_{i,k=1}^n$, at step $j$ in leading-pivot Gaussian elimination the remaining block has entries $y_i^*(R_jx_k)$ for $i,k\ge j$: the Schur-complement update is exactly the update for $R_j$. Hence $|\det M|=\prod_{j=1}^n p_j$.

On the other hand $M=BSA$ for $A:\ell_2^n\to X$, $A\xi=\sum_j\xi_jx_j$, and $B:Y\to\ell_2^n$, $By=(y_i^*(y))_i$. Both have norm at most $\sqrt n$. Finite Hilbert compressions are allowed in the definition of $h_j$ by using the corresponding coordinate projection and inclusion in $\ell^2$. Since approximation numbers of $M$ are its singular values, $$|\det M|=\prod_{j=1}^n a_j(M)
 \le n^n\prod_{j=1}^n h_j(S).$$ Send $\varepsilon$ to zero. Monotonicity of $a_j$ gives the final assertion. ◻



# The endpoint ideal inclusion

Let $q=p/(p+1)$, and let $G_n(v)=(\prod_{j=1}^n v_j)^{1/n}$ for nonnegative sequences. Write $h_j=h_j(S)$. Using $n^n/n!\le e^n$, which follows by integration of $\log x$, we have $$a_n(S)^p\le n^pG_n((h_j^p)_j)
 \le e^pG_n(((j h_j)^p)_j).$$ Carleman’s inequality $\sum_nG_n(v)\le e\sum_jv_j$ follows directly from weighted AM–GM: the weights $w_j=(j+1)^j/j^{j-1}$ satisfy $\prod_{j\le n}w_j=(n+1)^n$, so $$G_n(v)\le \frac{\sum_{j\le n}w_jv_j}{n(n+1)},\qquad
  \sum_nG_n(v)\le\sum_j\frac{w_j}{j}v_j\le e\sum_jv_j.$$ If $D=\sum_jh_j^q<\infty$, monotonicity gives $jh_j^q\le D$. Since $p-q=pq$, $$\sum_n a_n(S)^p
 \le e^{p+1}\sum_j j^p h_j^p
 = e^{p+1}\sum_j(jh_j^q)^p h_j^q
 \le e^{p+1}D^{p+1}.$$ Thus $\|(a_j)\|_{\ell_p}\le e^{1+1/p}\|(h_j)\|_{\ell_q}$. All smaller positive $q$ follow by inclusion of the sequence spaces.

# Sharp power loss

Using $h_j\le j^{-\alpha}\sup_{k\le n}k^\alpha h_k$ for $j\le n$, the theorem gives $$a_n(S)\le e^\alpha n^{1-\alpha}\sup_{k\le n}k^\alpha h_k(S).$$ This improves the power $3/2$ in Krieg–Ullrich (Krieg and Ullrich 2026, Corollary 9.15). For each $\alpha\ge1$, the power $1$ cannot be lowered. Indeed the inclusion $J:\ell^1\to\ell^\infty$ has $a_n(J)\ge1/2$: a finite-rank image of the unit ball is totally bounded, whereas distinct coordinate vectors have pairwise $\ell^\infty$ distance one. For each contraction $B:\ell^\infty\to\ell^2$, the restriction $B|_{\ell^2}$ has Hilbert–Schmidt norm at most one by averaging the squared norm of $\sum_{i\le m}\varepsilon_i B e_i$ over independent signs. Likewise $A:\ell^2\to\ell^1$, viewed as taking values in $\ell^2$, has Hilbert–Schmidt norm at most one by applying the same argument to the restriction of its adjoint $A^*:\ell^\infty\to\ell^2$. Thus every compression $BJA$ has trace norm at most one, so $h_j(J)\le1/j$. For $\alpha\ge1$, replacing the power $1$ in the displayed bound by $\beta<1$ would bound $a_n(J)$ by a constant times $n^{\beta-1}$, impossible. For $0<\alpha<1$, the trivial bound $a_n(S)\le h_1(S)$ gives the sharp loss $\alpha$ in this same form, again by $J$. We make no assertion about the stronger scale-local problem $a_{\lceil bn\rceil}(S)\le Cn h_n(S)$.

# Related Work

Ullrich’s determinant estimate compares Gelfand and Kolmogorov numbers with Hilbert numbers (Ullrich 2024, Theorem 3). Krieg and Ullrich record that comparison and the resulting $3/2$ approximation-number loss; their Section 5.3 also uses determinants for function sampling. Here the Schur pivots of raw Banach compressions are controlled by the norm of actual rank-approximation residuals. This gives the approximation-number bound directly, without the projection factor.

# AI Usage

OpenAI Dot developed the rank-one residual argument, connected its pivots to minor determinants, and derived the endpoint ideal bound and sharp power comparison. No computational proof or proof assistant was used.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the original question, the pivot proof, the endpoint summability and the distinction from scale-local bounds.





Krieg, David, and Mario Ullrich. 2026. “Approximation of Functions: Optimal Sampling and Complexity.” *Acta Numerica* 35: 273–457. <https://doi.org/10.1017/S0962492925100287>.





Pietsch, Albrecht. 2015. “Open Problems Concerning s-Numbers and Operator Ideals.” Oberwolfach Report 6/2015, p. 375, Question A. <https://doi.org/10.4171/OWR/2015/6>.





Ullrich, Mario. 2024. “Inequalities Between s-Numbers.” *Advances in Operator Theory* 9: 82. <https://doi.org/10.1007/s43036-024-00386-x>.





::: slopquestion
Does small finitely strictly singular adjustment bound the eventual dimension excess? Does growing dimension excess yield growing subspaces whose unit vectors are nearly orthogonal to the smaller subspace?
:::

# Euclidean quotients with poor lifts

Let $a_m=\int_{S^{m-1}}|u_1|\,d\sigma_m(u)$ for normalized sphere measure. Fix $\delta=1/20$. Partition $S^{m-1}$ into finitely many Borel cells of diameter at most $\delta a_m$, discard null cells, and take representatives $u_i$ with cell probabilities $w_i$. The zonotope $Z_m=\sum_iw_i[-u_i,u_i]$ has support function satisfying $$(1-\delta)a_m|v|\le h_{Z_m}(v)\le(1+\delta)a_m|v|$$ by Lipschitz continuity of $|\langle u,v\rangle|$ as a function of $u$. Consequently $Z_m$ lies between the corresponding Euclidean balls. The map $q_m:F_m=\ell_\infty^{N_m}\to\mathbb R^m$, $q_mx=\sum_iw_i u_ix_i$, is onto and maps the unit ball exactly to $Z_m$. Set $E_m=\ker q_m$; the quotient norm $\|q_mx\|_{Z_m}$ equals $\operatorname{dist}(x,E_m)$. Realize all $F_m$ as disjoint coordinate blocks of the fixed real space $c_0$; distances are unchanged and $\dim F_m-\dim E_m=m$. For a $k$-dimensional $K\subset F_m$ let $b(K)=\min_{x\in K,\|x\|_\infty=1}\operatorname{dist}(x,E_m)$. If $q_m|K$ is not injective this is zero. Otherwise write $V=q_mK$ and $L=(q_m|K)^{-1}$, whose coordinates are $(Lv)_i=\langle l_i,v\rangle$. Quotient norm comparison gives $$\max_i|l_i|\le[b(K)(1-\delta)a_m]^{-1}.$$ Taking the trace of $q_mL=\operatorname{Id}_V$ after projection onto $V$ yields $$k=\sum_iw_i\langle P_Vu_i,l_i\rangle
\le\max_i|l_i|\sum_iw_i|P_Vu_i|.$$ Averaging the support function over the unit sphere of $V$ gives $a_k\sum_iw_i|P_Vu_i|\le(1+\delta)a_m$. Hence $$b(K)\le\frac{21}{19 k a_k}.$$ This is the classical Euclidean projection-constant trace mechanism [@g60], here made explicit for finite quotient blocks. For $k=2$ the bound is $21\pi/76<0.87$. For $k\ge2$, the spherical moments $\mathbb E U_1^2=1/k$, $\mathbb E U_1^4=3/(k(k+2))$ and interpolation give $a_k\ge\sqrt{k+2}/(\sqrt3 k)$, hence $b(K)\le C/\sqrt{k}$ with $C=21\sqrt3/19$. The bound also holds trivially for $k=1$. This refutes proposed Theorem 5.2.3 in its full scope and even its suggested weakening to $1/2-\varepsilon_m$: any growing-dimensional subspace has a unit vector with distance tending to zero. The plane bound also refutes the 2021 slower-error version.

# Finitely strictly singular adjustment zero

Given any subsequence $K_m\subset F_m$ of finite dimensions $r_m\to\infty$, choose $$j=\max(1,\lfloor(\log_2r_m)/4\rfloor).$$ Recursively pick unit vectors $x_i$ in $$K_m\cap\bigcap_{h<i}\ker f_h,$$ where $f_h$ is a norm-one functional norming $x_h$. This intersection has dimension at least $r_m-i+1$, so the trace estimate permits $$\|q_mx_i\|_{Z_m}\le C/\sqrt{r_m-j+1}.$$ The functionals can be extended by Hahn--Banach. The vectors are independent by the triangular evaluations $f_h(x_i)=0$ for $i>h$ and $f_h(x_h)=1$. On $L_m=\operatorname{span}(x_1,\ldots,x_j)$, for $x=\sum c_ix_i$, recursive evaluation gives $|c_i|\le2^{i-1}\|x\|_\infty$. Thus $$\|q_mx\|_{Z_m}\le\frac{C(2^j-1)}{\sqrt{r_m-j+1}}\|x\|_\infty
=O(r_m^{-1/4})\|x\|_\infty.$$ The dimensions $j$ grow, and unit vectors in these subspaces have distances to $E_m$ uniformly tending to zero. For every unit sequence select nearest points in $E_m$, with common translation zero. This proves zero uniform adjustment on $L_m$, hence finitely strictly singular adjustment zero by the definitions in both papers [@b09; @bv21]. Yet $\dim F_m-\dim E_m=m$ grows. This disproves proposed Theorem 5.2.2 and the broader 2021 Conjecture 9.4 at adjustment zero. No claim concerns the different bounded-target-dimension lemma, which remains valid.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the explicit quotient construction, quantitative trace bound and norming-functional extraction. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked both original proposals, exact FSS quantifiers, quotient norms, trace bound and growing-subspace estimate.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].

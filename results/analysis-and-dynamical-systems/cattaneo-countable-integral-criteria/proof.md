# The questions

Cattaneo [Cattaneo, 2013, Sections 4 and 6, pp. 9 and 18 of the 2013 report](https://epub.ub.uni-muenchen.de/16283/1/report.pdf) asks for exact criteria beyond Corollaries 2 and 9. Both questions recur in the journal article [Cattaneo, 2016](https://doi.org/10.1016/j.fss.2016.02.008). Let $\Omega$ be any nonempty set. A capacity $\mu$ is a monotone function $\mathcal P(\Omega)\to[0,1]$ with $\mu(\varnothing)=0$ and $\mu(\Omega)=1$. For any nonnegative extended-real function $f$ define 

$$
C_\mu(f)=\int_0^\infty\mu(f>t)\,dt,\qquad
 S_\mu(f)=\sup_{t>0}t\mu(f>t).
$$

 A penalty $\nu$ is monotone with $\nu(\varnothing)=-\infty$ and $\nu(\Omega)=0$. For extended-real $f$ let 

$$
X_\nu(f)=\sup_{t\in\mathbb R}[t+\nu(f>t)].
$$

 Countable subadditivity means $I(\sum_n f_n)\le\sum_n I(f_n)$ on nonnegative functions. Countable convexity means $X_\nu(\sum_n\lambda_nf_n)\le\sum_n\lambda_n X_\nu(f_n)$ for positive weights summing to one whenever both sums are well-defined, as in the original problem.

**Theorem 1**. The following are exact characterizations.

1.  $C_\mu$ is countably subadditive if and only if $\mu$ is submodular and countably subadditive.

2.  $S_\mu$ is countably subadditive if and only if $\mu$ is finitely maxitive and countably subadditive.

3.  $X_\nu$ is countably convex if and only if $\nu$ is finitely maxitive and the capacity 

$$
\rho(A)=\frac1{1-\nu(A)},\qquad \rho(A)=0\quad\text{if }\nu(A)=-\infty,
$$

 is countably subadditive.

Here finite maxitivity means value on a finite union equals the maximum of the constituent values. Submodularity means $\mu(A\cup B)+\mu(A\cap B)\le\mu(A)+\mu(B)$.

# Countable subadditivity from a finite criterion

Cattaneo's Theorem 4(ii)--(iii) establishes the finite subadditivity criteria used in the first two statements (submodularity and finite maxitivity, respectively), with antecedents in [Denneberg, 1994](https://doi.org/10.1007/978-94-017-2434-0); [Shilkret, 1971](https://doi.org/10.1016/S1385-7258(71)80017-3). Necessity of countable subadditivity of $\mu$ follows by testing the integral on indicators of countably many sets: both integrals equal $\mu(A)$ on $\mathbf1_A$ and are monotone.

Conversely write $I=C_\mu$ or $S_\mu$, assume finite subadditivity and countable subadditivity of $\mu$, and let $b_n=I(f_n)$, $B=\sum_n b_n$. If $B=\infty$ the result holds automatically. Both integrals obey $\mu(g>t)\le I(g)/t$ for $t>0$, directly from their definitions. Fix $\varepsilon,\delta>0$ and choose strictly increasing $N_j$ for $j\ge0$ so that 

$$
\sum_{n>N_j} b_n\le\varepsilon\delta 2^{-2j-4}.
$$

 Write $s_{N_0}=\sum_{n\le N_0}f_n$ and $g_j=\sum_{N_{j-1}<n\le N_j}f_n$ for $j\ge1$. Finite subadditivity, the preceding level-set estimate and countable subadditivity of the capacity give 

$$
\mu(E)\le\sum_{j\ge1}\mu(g_j>\varepsilon2^{-j})
 \le\sum_{j\ge1}\delta2^{-j-2}\le\delta,
 \quad E=\bigcup_{j\ge1}\{g_j>\varepsilon2^{-j}\}.
$$

 Outside $E$, $f=\sum_nf_n\le s_{N_0}+\varepsilon$. Thus for $x>\varepsilon$, 

$$
\mu(f>x)\le\mu(s_{N_0}>x-\varepsilon)+\delta.
$$

 In the Shilkret case, for any fixed $x>0$ and small enough $\varepsilon$, 

$$
x\mu(f>x)\le\frac{xB}{x-\varepsilon}+x\delta.
$$

 Let $\varepsilon,\delta\downarrow0$, then take the supremum of $x$. In the Choquet case, for any $R>\varepsilon$, 

$$
\int_0^R\mu(f>x)dx\le\varepsilon+B+R\delta.
$$

 First let $\varepsilon,\delta\downarrow0$, then $R\uparrow\infty$. This proves both inequalities without continuity from below or countable maxitivity.

# The convex integral

The key reduction is the exact sublevel identity 

$$
X_\nu(h)\le0\quad\Longleftrightarrow\quad S_\rho((h+1)_+)\le1.
$$

 Indeed $t+\nu(h>t)\le0$ is automatic for $t\le0$, and for $t>0$ is equivalent to $(1+t)\rho(h>t)\le1$. In the Shilkret expression, levels up to one are automatic and every level $s>1$ is exactly $t=s-1$.

#### Sufficiency.

Finite maxitivity of $\nu$ is equivalent to finite maxitivity of $\rho$. By the second characterization, $S_\rho$ is countably subadditive, and it is positively homogeneous. If $a_n=X_\nu(f_n)$ are finite and $\sum_n\lambda_n|a_n|<\infty$, set $h_n=f_n-a_n$. Additive homogeneity gives $X_\nu(h_n)=0$. Then 

$$
(1+\textstyle\sum_n\lambda_n h_n)_+
 \le\sum_n\lambda_n(1+h_n)_+,
$$

 so $S_\rho((1+\sum_n\lambda_n h_n)_+)\le1$. The sublevel identity gives $X_\nu(\sum_n\lambda_n h_n)\le0$, proving the desired inequality by translation. If the right hand side is $-\infty$, there are no $a_n=+\infty$ and their weighted positive parts sum to a finite number. Use finite majorants $a_n^{(M)}=\max(a_n,-M)$, whose weighted absolute sum is finite for each $M>0$. Now $X_\nu(f_n-a_n^{(M)})\le0$ suffices for the same argument. The resulting upper bounds $\sum_n\lambda_n a_n^{(M)}$ tend to $-\infty$. If the right side is $+\infty$ there is nothing to prove. All pointwise sums used are well-defined under the original hypotheses.

#### Necessity.

Countable convexity implies finite convexity by repeating either of two functions in countably many terms. Theorem 7 of [Cattaneo, 2013](https://epub.ub.uni-muenchen.de/16283/1/report.pdf) therefore implies finite maxitivity of $\nu$. To prove countable subadditivity of $\rho$, take sets $A_n$ with $R=\sum_n\rho(A_n)<1$ (otherwise the bound is immediate). Let 

$$
q_n=\rho(A_n)+\varepsilon2^{-n},\quad
 \lambda_n=\frac{q_n}{R+\varepsilon},\quad
 h_n=q_n^{-1}\mathbf1_{A_n}-1
$$

 with $R+\varepsilon<1$ and $\varepsilon>0$. From $q_n\ge\rho(A_n)$ we have $q_n^{-1}-1\le-\nu(A_n)$, including the case $\nu(A_n)=-\infty$. Thus $X_\nu(h_n)\le0$: on $A_n$ the value plus its penalty is nonpositive, and outside it the value is $-1$. The integrals are bounded below by $-1$. The weighted sum is well-defined, bounded below by $-1$, and at least $(R+\varepsilon)^{-1}-1$ on $A=\bigcup_n A_n$. By countable convexity and monotonicity, 

$$
0\ge X_\nu(\textstyle\sum_n\lambda_n h_n)
 \ge (R+\varepsilon)^{-1}-1+\nu(A).
$$

 This gives $\rho(A)\le R+\varepsilon$. Taking $\varepsilon\downarrow0$ completes the characterization, including $R=0$.

# Related results and scope

The finite criteria and stronger sufficient conditions in Corollaries 2 and 9 are due to Cattaneo; the new step is the exact countable criterion. In particular his examples of finitely but not countably maxitive capacities and penalties are covered because the relevant capacity has value at least one half on every nonempty set. No claim is made here about the separate decomposability questions in Section 5 or about other extensions of the integrals.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the block estimate and the sublevel reduction, checked the 2013 primary source and prepared the proof.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked the two finite criteria, level-set bounds, extended-real weighted sums and necessity construction. No external or formal verification is claimed.

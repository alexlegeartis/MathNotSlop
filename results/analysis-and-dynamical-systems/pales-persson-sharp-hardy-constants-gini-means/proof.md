# The question

The Hardy constant of a mean $M$ is the least $C$ such that $$\sum_{n\ge1}M(x_1,\ldots,x_n)\le C\sum_{n\ge1}x_n                       \label{eq:hardy}$$ for every positive summable sequence. Páles and Persson (Páles and Persson 2004, Open Problem 3, p. 527) ask:

> If the Gini mean $M=\mathcal G_{p,q}$ is a Hardy mean, then determine the smallest possible value $C=c_{p,q}$ such that (5) is satisfied.

Their inequality (5) is <a href="#eq:hardy" data-reference-type="eqref" data-reference="eq:hardy">[eq:hardy]</a>. Since the Gini mean is symmetric in its parameters, write $q\le p$. The known Hardy region is exactly $q\le0$, $p<1$ (Páles and Pasteczka 2016, 2023).



**Theorem 1**. *In this entire region the Hardy constant equals $$C_{p,q}=
 \begin{cases}
 \bigl((1-q)/(1-p)\bigr)^{1/(p-q)},& q<p,\\[2pt]
 \exp(1/(1-p)),&q=p\le0.
 \end{cases}$$ In particular $C_{-1,-2}=3/2$.*



# The upper bound

It costs nothing to allow positive weights $w_i$. Set $$A_n=\sum_{i\le n}w_i x_i^p,\qquad B_n=\sum_{i\le n}w_i x_i^q,\qquad
 d=p-q>0,\qquad y_n=(A_n/B_n)^{1/d}.$$ Thus $y_n$ is the weighted Gini mean of the first $n$ entries. Define $$m=\frac{1-q}{d}>1,\qquad V(A,B)=A^m B^{1-m},\qquad V_n=V(A_n,B_n).$$ The function $V$ is convex: it is the perspective $B(A/B)^m$ of the convex function $z^m$ on $\mathbb R_+$. At the *right* endpoint $(A_n,B_n)$ its supporting plane gives $$V_n-V_{n-1}\le \nabla V(A_n,B_n)\cdot(w_nx_n^p,w_nx_n^q)
   =w_n y_n\, g(x_n/y_n),                                                \tag{1}$$ where $g(u)=m u^p+(1-m)u^q$. Indeed $d(m-1)=1-p$ and $dm=1-q$. For $n=1$ take $V_0=0$; (1) is equality by positive homogeneity along the first ray, not an assertion of continuity along every path to the origin.

Put $C=C_{p,q}$, $u_0=1/C$ and $\lambda=((1-q)u_0^p)^{-1}$. Since $(1-q)u_0^p=(1-p)u_0^q$, we have $$\lambda g(u_0s)=\frac{s^p-s^q}{p-q}
      =\int_0^1 s^{(1-t)q+tp}\log s\,dt
      \le \int_0^1 s^t\log s\,dt=s-1,\qquad s>0.                       \tag{2}$$ The inequality follows because $(1-t)q+tp\le t$ and $r\mapsto s^r\log s$ is increasing, even for $s<1$. Substituting $s=Cx_n/y_n$ into (1)–(2) and summing yields the finite bound with a remainder: $$\sum_{n=1}^N w_n y_n + \lambda V_N
          \le C\sum_{n=1}^N w_n x_n.                                    \tag{3}$$ The remainder is nonnegative. Taking unit weights and then $N\to\infty$ proves the desired upper bound. The weighted estimate holds for arbitrary positive weights; optimality is asserted for unit weights (hence uniformly over all choices), not for each weight sequence separately.

For fixed finite data the limit as $q\uparrow p\le0$ is $$y_{n,p,p}=\exp\!\left(\frac{\sum_{i\le n}w_i x_i^p\log x_i}
                                {\sum_{i\le n}w_i x_i^p}\right),$$ by differentiation of the log power sum. The constants converge to $\exp(1/(1-p))$. Taking this limit in (3) after dropping the remainder proves the diagonal upper bound without interchanging an infinite sum and a parameter limit.

# Why the constant is sharp

Take $x_i=1/i$ for $1\le i\le N$ with unit weights. For $p<1$, $\sum_{i\le n}i^{-p}\sim n^{1-p}/(1-p)$, so $n y_n\to C_{p,q}$ off the diagonal. On the diagonal $p\le0$, $$\log(n y_{n,p,p})=
 \frac{\sum_{i\le n}(i/n)^{-p}\log(n/i)}
      {\sum_{i\le n}(i/n)^{-p}}
 \longrightarrow
 \frac{\int_0^1t^{-p}\log(1/t)\,dt}{\int_0^1t^{-p}\,dt}
 =\frac{1}{1-p}.$$ For $p<0$ the two integrands extend continuously to zero; for $p=0$ the logarithm has convergent improper right Riemann sums by the integral comparison. It follows that $\sum_{n\le N}y_n/\sum_{i\le N}1/i\to C_{p,q}$. Any inequality for positive summable sequences bounds each finite-prefix ratio: extend the prefix by a positive summable tail of arbitrarily small total and discard the nonnegative tail on the left. This proves sharpness.

# Related work and scope

Páles and Persson (Páles and Persson 2004) distinguished the Hardy-property question (Open Problem 2) from the sharp-constant question (Open Problem 3). The parameter region was settled earlier, and Páles and Pasteczka (Páles and Pasteczka 2016) obtained the sharp constant when $q\le0\le p<1$. Harmonic prefixes and the resulting lower bound were already known. The remaining case was $p,q<0$: in (Páles and Pasteczka 2023), the authors bounded the nonconcave means by concave majorants and, for example, obtained approximately $1.552$ as an upper bound when $(p,q)=(-1,-2)$. Inequality (3) gives the matching upper bound throughout the remaining region without assuming the mean is either concave or coordinatewise monotone.

The Left to Solve catalogue entry `arxiv-2112.01976` marks a formal statement about the already proved Lemma 3.1 of (Páles and Pasteczka 2023); that statement concerns the Gini generator, not the sharp Hardy constant. This does not establish a prior solution to Problem 3.

# AI Usage

OpenAI Dot derived the convex running-moment potential and the scalar inequality, checked the diagonal and weighted statements, and compared the result with the 2004 question and the previously known parts of the Hardy region.

# AI Reviewers

An independent OpenAI Dot review verified the derivative of the convex perspective, the first homogeneous increment, the scalar integral bound, the finite diagonal limit, and sharpness from harmonic prefixes. The reviewer also checked the original problem and the previously unresolved parameter range. No human review or proof-assistant verification is claimed.





Páles, Zsolt, and Paweł Pasteczka. 2016. “Characterization of the Hardy Property of Means and the Best Hardy Constants.” *Mathematical Inequalities & Applications* 19: 1141–58. <https://doi.org/10.7153/mia-19-84>.





———. 2023. “Estimating the Hardy Constant of Nonconcave Gini Means.” *Mathematical Inequalities & Applications* 26: 195–203. <https://doi.org/10.7153/mia-2023-26-15>.





Páles, Zsolt, and Lars-Erik Persson. 2004. “Hardy-Type Inequalities for Means.” *Bulletin of the Australian Mathematical Society* 70: 521–28. <https://doi.org/10.1017/S0004972700034778>.





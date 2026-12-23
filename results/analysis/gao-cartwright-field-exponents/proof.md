# The question

Let $X$ take finitely many strictly positive values with positive probability, put $m=\min X$, $M=\max X$, and write $V=\operatorname{Var}(X)$. Define $M_p=(\mathbb EX^p)^{1/p}$ for $p\ne0$ and $M_0=\exp(\mathbb E\log X)$. Gao (Gao 2003b, 1) denotes by $I_{r,s,n}$ the assertion $$\label{sandwich}
 \frac{(r-s)V}{2M}\le M_r-M_s\le\frac{(r-s)V}{2m}$$ for weighted samples of size $n$. He writes:

> *It is an open problem to determine all the pairs $(r,s)$ so that $I_{r,s,n}$ is valid for all $n$.*



**Theorem 1**. *For real $r>s$, <a href="#sandwich" data-reference-type="eqref" data-reference="sandwich">[sandwich]</a> holds for every $n$ and every such $X$ if and only if $$1\le r\le2,\qquad s\ge-1,\qquad rs\le2 .$$ When $r>s>1$, even the lower inequality alone holds for every $X$ if and only if $rs\le2$.*



# Related Work

Cartwright and Field (Cartwright and Field 1978) proved <a href="#sandwich" data-reference-type="eqref" data-reference="sandwich">[sandwich]</a> for $(r,s)=(1,0)$. Gao (Gao 2003a, 2003b) obtained necessary conditions, the cases with an exponent equal to one, and reductions in sample size. His later Theorem 1.1 and Lemmas 2.1 and 2.3 (Gao 2018) characterize the upper bound completely, establish both bounds for $1\le r\le2$, $-1\le s\le1$, and give necessary conditions for the lower bound. In particular, the upper bound holds exactly when $0\le r+s\le3$, $r\le2$, $s\ge-1$. The numerical coefficient $(r-s)/2$ is already known to be sharp. We need only the lower bound in the remaining region $r>s>1$; the argument below does not classify separate lower bounds for arbitrary negative $s$.

# A scalar support at the power mean



**Lemma 1**. *Suppose $1<s<r$ and $rs\le2$. Then for all $t\ge0$, $$Q(t):=\frac{s t^r-r t^s+r-s}{rs(r-s)}
 \ \ge\ \frac{(t-1)^2}{2\max(1,t)} .$$*





*Proof.* We have $1<s<r<2$ and $r+s\le r+2/r<3$. At $t=1$ the two sides vanish with first derivative zero. For $t\ge1$, $$t^3 Q''(t)=\frac{(r-1)t^{r+1}-(s-1)t^{s+1}}{r-s}$$ increases from one, because $(r^2-1)t^r>(s^2-1)t^s$. The second derivative of $(t-1)^2/(2t)$ is $t^{-3}$, proving this half.

For $0\le t\le1$ let $H(t)=Q(t)-(t-1)^2/2$. Then $$H(0)=\frac1{rs}-\frac12\ge0,\qquad H(1)=H'(1)=H''(1)=0 .$$ On $(0,1)$ the sign of $H'''(t)$ is the sign of $$(s-1)(2-s)-(r-1)(2-r)t^{r-s}.$$ This decreases strictly from a positive value to $(r-s)(r+s-3)<0$. Hence $H''$ first increases and then decreases; since $H''(0+)=-\infty$ and $H''(1)=0$, it crosses zero exactly once inside $(0,1)$. On the terminal convex interval $H$ lies above its zero tangent at one. On the initial concave interval both endpoint values are nonnegative. ◻





*Proof of Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.* Gao’s necessary conditions (Gao 2003b, Lemma 2.1), (Gao 2018, Theorem 1.1) give $r\ge1$, $rs\le2$, $r\le2$ and $s\ge-1$. In particular, for $r>s>1$, the necessity of $rs\le2$ already follows from the *lower* inequality: take $X=1$ with probability $q$ and $X=\varepsilon$ otherwise, then let $\varepsilon\downarrow0$. This gives $$q^{1/r}-q^{1/s}\ge (r-s)q(1-q)/2 .$$ Divide by $1-q$ and send $q\uparrow1$ to get $(r-s)/(rs)\ge (r-s)/2$.

For sufficiency, the rectangle with $s\le1$ is covered by (Gao 2018, Lemma 2.1). For $s>1$, we have $0<r+s<3$ and the quoted upper bound applies. Set $b=M_r$ and $T=X/b$. Then $\mathbb ET^r=1$ and concavity of $u^{1/s}$ at one gives $$1-(\mathbb ET^s)^{1/s}\ge \frac{1-\mathbb ET^s}{s}=(r-s)\mathbb EQ(T).$$ Our scalar bound and $b\le M$ now yield $$\frac{M_r-M_s}{r-s}\ge b\,\mathbb EQ(X/b)
 \ge \mathbb E\frac{(X-b)^2}{2\max(X,b)}
 \ge \frac{\mathbb E(X-b)^2}{2M}
 \ge \frac{V}{2M}.$$ The final inequality is strict for nonconstant $X$ in this region because $b=M_r>\mathbb EX$. ◻



# AI Usage

OpenAI Dot located Gao’s formulation and the earlier parameter results, derived the normalized scalar estimate, and prepared the proof and exposition.

# AI Reviewers

A separate OpenAI Dot review checked the two curvature comparisons, the normalization at $M_r$, the two-point necessity argument, and that the conclusion matches the original simultaneous inequality.





Cartwright, D. I., and M. J. Field. 1978. “A Refinement of the Arithmetic Mean-Geometric Mean Inequality.” *Proceedings of the American Mathematical Society* 71: 36–38.





Gao, Peng. 2003a. “Ky Fan Inequality and Bounds for Differences of Means.” *International Journal of Mathematics and Mathematical Sciences* 2003: 995–1002. <https://doi.org/10.1155/S0161171203207171>.





———. 2003b. “Ky Fan Inequality and Bounds for Differences of Means II.” <https://rgmia.org/papers/v5n4/KFinequalityII.pdf>.





———. 2018. “On a Result of Cartwright and Field.” *Journal of Inequalities and Applications* 2018: 349. <https://doi.org/10.1186/s13660-018-1948-8>.





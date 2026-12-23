# The equality question

For a full-dimensional log-concave density $f$, the information content is $I=-\log f(X)$, $X\sim f$, and the varentropy is $V=\mathop{\mathrm{Var}}(I)$. The sharp bound is $V\le n$ (Fradelizi, Madiman, and Wang 2016, Theorem 2.3). Li (Li 2023, 55) wrote of this bound:

> It is an open problem to characterize the equality case for inequality (3.4).

For a compact convex body $K$ containing $0$, write $p_K(x)=\inf\{t>0:x\in tK\}$, allowing $+\infty$ when $0$ lies on the boundary of $K$. Write $\bar Y=Y-\mathbb EY$ and $W_2$ for the quadratic Wasserstein distance between laws.



**Theorem 1**. *Put $U(x)=\log(\|f\|_\infty/f(x))$ and $S=U(X)+E$, where $E$ is an independent rate-one exponential. For $G\sim\mathrm{Gamma}(n+1,1)$, there is a nondecreasing $1$-Lipschitz map taking $G$ to the law of $S$. In particular, $$W_2^2(\bar S,\bar G)\le n-V .$$ Equality $V=n$ holds if and only if $f(x)=c\exp(-p_K(x-x_0))$ almost everywhere for some $x_0,K$. In this case $U(X)\sim\mathrm{Gamma}(n,1)$. For any sequence of such log-concave densities with $V_n/n\to1$, $\bar I_n/\sqrt{V_n}$ converges to the standard normal law.*



# The contraction

Use the lower semicontinuous convex representative of $U$. An integrable full-dimensional log-concave density is bounded and attains its maximum in the upper semicontinuous representative. Each level body $K_s=\{U\le s\}$, $s>0$, has finite volume by integrability and positive volume by convexity about a minimizer. It is compact, since a closed unbounded convex set with interior has infinite volume. By Brunn–Minkowski, $r(s)=|K_s|^{1/n}$ is concave, positive and nondecreasing on $(0,\infty)$. Convolution with the independent exponential and Fubini give the density $$f_S(s)=\|f\|_\infty e^{-s} r(s)^n,\qquad s>0.$$ The lower endpoint of $S$ is therefore zero.

Compare $S$ to $G+c$, for an arbitrary real shift $c$. On the common interior of the supports, the sign of the density difference is the sign of $r(s)-k_c(s-c)$ for some $k_c>0$. By concavity its positive set is an interval. If $c<0$ the difference is negative on $(c,0)$ and has sign pattern $-,+,-$ overall, allowing absent signs and intervals of zeros. The difference $D_c=F_S-F_{G+c}$ therefore cannot take a positive value followed by a negative one: it first decreases from zero, then increases, then decreases towards zero. If $c>0$, the density difference is positive on $(0,c)$ and remains positive just to the right of $c$ as $r(c)>0$, so its pattern is $+,-$ and $D_c\ge0$. If $c=0$, $r(s)/s$ is nonincreasing by concavity and $r(0+)\ge0$; again $D_c\ge0$.

Let $Q_S,Q_G$ be the quantile functions. If $Q_S(u)-Q_G(u)<Q_S(v)-Q_G(v)$ for $0<u<v<1$, choose $c$ between the two differences. Then $D_c$ is positive at $Q_G(u)+c$ and negative at $Q_G(v)+c$, a contradiction. Hence $T=Q_S\circ F_G$ on $(0,\infty)$ is increasing with increments at most those of the identity. Set $S^*=T(G)$ and $\Delta=G-S^*$. Both are nondecreasing functions of $G$, so $\operatorname{Cov}(S^*,\Delta)\ge0$ by the independent-copy covariance identity. It follows that $$W_2^2(\bar S,\bar G)\le\mathop{\mathrm{Var}}(\Delta)
 \le\mathop{\mathrm{Var}}(G)-\mathop{\mathrm{Var}}(S)=n-V .$$ The contraction is for $U(X)+E$, not necessarily for $U(X)$.

# Extremizers and the high-dimensional endpoint

If $V=n$ then $\Delta$ is constant. Since $S,G$ both have lower endpoint zero, $S$ and $G$ have the same law. Equality of their continuous densities gives $|K_s|=\kappa s^n$ for every $s>0$. Take a minimizer $x_0$ of $U$. For $0<s<t$, convexity gives $x_0+(s/t)(K_t-x_0)\subseteq K_s$. The two convex bodies have the same volume and thus are identical. Therefore $K_s=x_0+s(K_1-x_0)$ and $U=p_{K_1-x_0}(\,\cdot-x_0)$. Conversely, those dilated sublevels directly give $S\sim\mathrm{Gamma}(n+1,1)$. Dividing its Laplace transform by that of $E$ gives $U(X)\sim\mathrm{Gamma}(n,1)$ and $V=n$.

Finally if $V_n/n\to1$, the centered laws of $S$ and $G$ scaled by $\sqrt n$ have $W_2$ distance $o(1)$. Moreover $\bar S=\bar I+E-1$, so returning from $\bar S$ to $\bar I$ costs at most $1/\sqrt n$ on the same scale. The standard central limit theorem applies to $G$, a sum of $n+1$ exponentials, and $\sqrt{V_n/n}\to1$. Below this endpoint there is no such universal statement; see the [companion note on Li’s Conjectures 8–9](https://mathnotslop.github.io/notes/li-logconcave-information-content-central-limit/). At exact equality, the gamma law gives the usual $O(n^{-1/2})$ Berry–Esseen bound.

# Related Work

Fradelizi, Madiman and Wang (Fradelizi, Madiman, and Wang 2016) credit the sharp variance bound to Nguyen and Wang. Their Remark 2.5, due to Saroglou, already gives the sufficiency of positive homogeneity and the gamma law in that class. Li (Li 2023, Theorem 3.2.2) characterizes equality in the different bound $\mathbb EU(X)\le n$. Here the converse for varentropy and the endpoint stability follow from comparing the shifted gamma densities. The stability bound concerns laws of scalar random variables; it does not assert proximity of $f$ to a gauge density in space.

# AI Usage

OpenAI Dot developed the exponential smoothing and the shifted-density argument and deduced the equality classification and endpoint stability.

# AI Reviewers

A second OpenAI Dot agent checked the original equality question, the shifted distribution-function crossings, the quantile contraction, the covariance estimate and the equal-volume argument for the level bodies. No human or proof-assistant verification is claimed.





Fradelizi, Matthieu, Mokshay Madiman, and Liyao Wang. 2016. “Optimal Concentration of Information Content for Log-Concave Densities.” In *High Dimensional Probability VII*. Springer. <https://doi.org/10.1007/978-3-319-40519-3_3>.





Li, Dongbin. 2023. “A Study of Information Content in Linear and Metric Spaces.” PhD thesis, University of Delaware. <https://udspace.udel.edu/handle/19716/32747>.





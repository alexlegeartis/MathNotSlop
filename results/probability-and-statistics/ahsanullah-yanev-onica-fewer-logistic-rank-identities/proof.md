# Question and related work

Ahsanullah, Yanev and Onica (Ahsanullah, Yanev, and Onica 2012, 95) ask:

> *One open question is if the number of characterizing equalities in the non-adjacent cases of Theorem 1 can be reduced.*

Their Theorem 1 treats precisely the gaps $r=1,2,3$ and uses $r$ distinct starting ranks for gap $r$. Their Lemma 1 proves the identities for the logistic law, and their equations (32)–(36) provide the differential relation used below. We address both non-adjacent cases; no assertion about larger gaps or optimality of the gap-three count is needed.

# The reductions

Let $X_{j:n}$ denote the $j$th order statistic of $n$ iid observations with absolutely continuous distribution function $F$ and $F(0)=1/2$. For $1\le k\le n-r$ write $$A_k=\sum_{j=k}^{k+r-1} E'_j/j,\qquad
 B_k=\sum_{j=k}^{k+r-1} E''_j/(n-j),$$ where the $E$’s are independent standard exponentials independent of the observations. The rank identity at $(k,r)$ is $$\label{eq:id}
 X_{k+r:n}-A_k\ \stackrel{\mathrm{d}}{=}\ X_{k:n}+B_k.$$ Retain the original Fourier integrability hypothesis $\int_{\mathbb R}|t|^r|\phi_j(t)|\,dt<\infty$ for the endpoint ranks $j$ used, with $\phi_j$ the characteristic function of $X_{j:n}$.



**Theorem 1**. *If $r=2$, any one identity <a href="#eq:id" data-reference-type="eqref" data-reference="eq:id">[eq:id]</a> implies that $F(x)=(1+e^{-x})^{-1}$. If $r=3$, any two identities with distinct $k$ imply the same conclusion. Conversely the standard logistic law satisfies all these identities.*





*Proof.* Write $I=\{0<F<1\}$, $w=F'/[F(1-F)]$ on $I$, and $H_j=\Pr(X_{j:n}\le x)$, $b_j={n\choose j}F^j(1-F)^{n-j}$. Fourier inversion gives the required ordinary derivatives of the endpoint distribution functions; $H_k$ is a smooth binomial tail in $F$ with positive derivative on $(0,1)$, so $F$ is smooth to the required order on $I$. Let $D=d/dx$, $L_j=1-D/j$, $R_j=1+D/(n-j)$. Undoing the exponential convolutions in <a href="#eq:id" data-reference-type="eqref" data-reference="eq:id">[eq:id]</a> gives $$\prod_{j=k}^{k+r-1}L_jH_k=\prod_{j=k}^{k+r-1}R_jH_{k+r}.$$ Indeed the cdf of $X-E/j$ solves $L_j H=H_X$, and that of $X+E/(n-j)$ solves $R_j H=H_X$. Independently of <a href="#eq:id" data-reference-type="eqref" data-reference="eq:id">[eq:id]</a>, the binomial tail formula gives $L_jH_j-R_jH_{j+1}=b_j(1-w)$: use $H_j-H_{j+1}=b_j$ and $H'_j/j+H'_{j+1}/(n-j)=b_j w$.

*Gap two.* Put $e=1-w$. Telescoping the product difference through $H_{k+1}$ gives $$0=L_{k+1}(b_ke)+R_k(b_{k+1}e)
   =(b_k+b_{k+1})e+(Se)',\qquad
 S=\frac{b_k}{k+1}\left(\frac{F}{1-F}-1\right).$$ Thus $U=Se$ vanishes whenever $F=1/2$. Where $S\ne0$ we have $(U^2)'=-2(b_k+b_{k+1})U^2/S$. The square is nondecreasing left of the median set and nonincreasing to its right. Continuity and its zero on the median set force it to vanish on $I$. The differential identity now implies $e=0$ on $I$, including any median plateau. Therefore $(\log(F/(1-F)))'=1$ on $I$; since $F(0)=1/2$, the logit equals $x$. Neither endpoint of $I$ can be finite.

*Gap three.* For two distinct indices $k_1,k_2$, subtract the two differential identities (32) of (Ahsanullah, Yanev, and Onica 2012). Their equation (36), with $J(z)=3z^2-3z+1\ge1/4$, is $$3J(F)w'(w-1)+P(n,F,w)(w-1)^2+(k_1+k_2)J(F)(w-1)^3=0,$$ where $P(n,z,w)=3(n-2)z^2-(n-8)z-3
 -2z[3nz^2-3(n+1)z+n+1]w$. Wherever $w\ne1$, the equation says $(w-1)'=a(x)(w-1)$ with $a=-P(n,F,w)/(3J(F))-(k_1+k_2)(w-1)/3$ continuous on all of $I$. A nonzero solution cannot tend to zero at an interior endpoint of such a component, by the integrating factor. Thus on $I$ either $w=1$ everywhere, $w>1$ everywhere, or $w<1$ everywhere.

To rule out the last two alternatives take any one of the rank identities. Let $Q$ be the generalized quantile and $U<V$ the coupled uniform order statistics at ranks $k,k+r$. Then $$\mathbb E[Q(V)-Q(U)]=\mathbb E A_k+\mathbb E B_k.$$ There is no subtraction of possibly infinite expectations: for the common shifted cdf $H_*$, split $H_k-H_{k+r}=(H_k-H_*)+(H_*-H_{k+r})$. Both differences are nonnegative; integrating them by Tonelli gives $\mathbb E B_k$ and $\mathbb E A_k$. The logistic quantile $\ell(u)=\log(u/(1-u))$ has the same expected spacing by (Ahsanullah, Yanev, and Onica 2012, Lemma 1). If $w>1$ throughout $I$, integrating $(\ell\circ F)'=w$ from $Q(u)$ to $Q(v)$ gives $Q(v)-Q(u)<\ell(v)-\ell(u)$ for every $0<u<v<1$. If $w<1$ throughout, the strict inequality is reversed. Here $F(Q(u))=u$ by continuity, without a strict-increase assumption. Either ordering contradicts the equal finite expectations. Hence $w=1$, and the conclusion follows as in the gap-two case. The converse is precisely the logistic identity already cited. ◻



# AI Usage

OpenAI Dot developed the median-flux and expected-spacing reductions and prepared this note.

# AI Reviewers

A separate OpenAI Dot review checked the exact original theorem and concluding question, the two-rank subtraction, the signs of the median flux, and the spacing argument without finite individual means. No human or proof-assistant verification is claimed.





Ahsanullah, M., G. P. Yanev, and C. Onica. 2012. “Characterizations of Logistic Distribution Through Order Statistics with Independent Exponential Shifts.” *Economic Quality Control* 27: 85–96. <https://doi.org/10.1515/eqc-2012-0004>.





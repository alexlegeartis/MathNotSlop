# The original questions

In Section 24 of (Steinerberger 2026), last updated 31 March 2026, let $X,Y$ be independent with the same density on $[0,\infty)$ and unbounded support. Write $m$ for a median, $\mu=\mathbb E X$ when finite, and $$R(z)=\frac{\mathbb P(X+Y\ge 2z,\min(X,Y)\le z)}
 {\mathbb P(X+Y\ge2z,\min(X,Y)\ge z)}.$$ Question 1 asks whether $R(z)\ge 2(\log2)z/m$ for some $z>0$, and Question 2 asks the same with right side $2z/\mu$. The list also asks whether the right-hand-side growth can be linear. We distinguish the existence of a universal linear comparison at some threshold from asymptotic growth as the threshold tends to infinity.



**Theorem 1**. *The two proposed constants are false. For the density with survival function $S(z)=e^{-z-az^2}$ and $a=1/1000$, both inequalities fail for every $z>0$.*





*Proof.* The denominator is $S(z)^2$. Independence and symmetry express the numerator as $2\int_0^z (-S'(x))S(2z-x)\,dx$. With $s=z-x$ this gives $$\frac{R(z)}{2z}=\frac1z\int_0^z (1+2a(z-s))e^{-2as^2}\,ds.$$ We prove this is strictly less than $1+a/2$ uniformly. For $z\le3$, use $e^{-u}\le1-u+u^2/2$ on the first term and $e^{-u}\le1$ on the second. The average is at most $$1+a(z-2z^2/3)+(2/5)a^2z^4
 \le1+3a/8+(162/5)a^2<1+a/2.$$ For $z\ge3$ with $az^2\le1/4$, use $1-e^{-2as^2}\ge as^2$ and the same bound on the second term; the average is at most $1+az-az^2/3\le1$. Finally for $az^2>1/4$, the first average is at most $\int_0^1e^{-u^2/2}\,du\le1-1/12$ (using $1-e^{-u^2/2}\ge u^2/4$). The second is at most $2a\int_0^\infty e^{-2as^2}\,ds=\sqrt{\pi a/2}<1/12$.

The median satisfies $m+am^2=\log2$ and $m>1/2$. Hence $\log2/m=1+am>1+a/2$. The mean satisfies $$\mu=\int_0^\infty e^{-z-az^2}\,dz
 \le1-2a+12a^2<1/(1+a/2)$$ using the same quadratic exponential upper bound. The claimed strict failures follow. This survival has a positive smooth density and all moments finite. ◻





**Theorem 2**. *For every law in the original class, there is $0<z\le2m$ such that $$R(z)\ge(\sqrt2-1)\frac{z}{2m}.$$ If the mean is finite, the same $z$ satisfies $R(z)\ge(\sqrt2-1)z/(4\mu)$.*





*Proof.* Write $F=-\log S$, $c=(\log2)/2$, and $t_j=\inf\{z:F(z)\ge jc\}$, with $t_0=0$. Continuity, unbounded support and $S(z)\to0$ imply finite $t_j$, $F(t_j)=jc$, $t_j\to\infty$, and $t_2\le m$. Put $\Delta_j=t_j-t_{j-1}$.

Suppose $R(z)<\sqrt2-1$ on $0<z\le2m$. At $z=t_j\le2m$, set $h=t_{j+2}-t_j$. Restrict the integral for the numerator to $x\in[\max(0,z-h),z]$. Since $S(z+h)=S(z)/2$, $$R(z)\ge
 2[S(\max(0,z-h))-S(z)]S(z+h)/S(z)^2
 =\exp(jc-F(\max(0,z-h)))-1 .$$ Thus $F(\max(0,z-h))>(j-1)c$, so $z-h>t_{j-1}$ and $\Delta_{j+1}+\Delta_{j+2}<\Delta_j$. This uses the first threshold even if the survival is constant over some intervals. Summing for $j=1,\ldots,N$ shows $\sum_{k=3}^{N+2}\Delta_k\le\Delta_1-\Delta_{N+1}$, hence $t_{N+2}\le t_2+\Delta_1\le2m$. Starting with $t_1,t_2\le m$, induction contradicts $t_j\to\infty$. Some $z\le2m$ therefore has $R(z)\ge\sqrt2-1$. Markov’s inequality gives $m\le2\mu$ when $\mu$ is finite. ◻



# Scope

In contrast, asymptotic linear growth need not hold. For $S(z)=e^{-z^p}$, $1<p<2$, the symmetric second difference of $x^p$ about $z$ is at least $p(p-1)z^{p-2}(z-x)^2$ for $0\le x\le z$, by convexity of its second derivative. Hence $$R(z)\le 2p z^{p-1}\int_0^z e^{-p(p-1)z^{p-2}(z-x)^2}\,dx
 =O(z^{p/2})=o(z).$$ We do not determine the exact best universal constants in the weaker comparison. The list cites prior results on unboundedness of the tail ratio; those are not asserted to be new. Targeted literature, the exact list and Left to Solve were checked; no exact answer to the two constants was found, but priority is not absolute.

# AI Usage

An OpenAI research agent located the exact questions, constructed the smooth survival witness, and derived the quantile recurrence and sublinear-growth example. OpenAI Dot prepared the note.

# AI Reviewers

A separate coordinating OpenAI Dot pass checked the tail integral, uniform bounds, median and mean estimates, recurrence, and scope of the original unbounded-support density condition. Mathematical pass. No human or Lean verification claimed.





Steinerberger, Stefan. 2026. “Some Open Problems.” <https://faculty.washington.edu/steinerb/openproblems.pdf>.





# The two sharp digamma thresholds in Matejíčka’s problem (2018)

Alexey Kravatskiy

Research led by OpenAI Dot.

## The question

Write $\psi=(\log\Gamma)'$, $L=(b-a)/(\log b-\log a)$, and $$D(a,b)=(b-L)\psi(b)+(L-a)\psi(a)-(b-a)\psi(\sqrt{ab}).$$ In Open Problem 2, Matejíčka (Matejíčka 2018, sec. 3.5) asks:

> *Find the best possible real positive constants $b_0$, $b_1$* for the implications $$0<a<b\le b_0\ \Longrightarrow\ D(a,b)<0,\qquad
> b_1\le a<b\ \Longrightarrow\ D(a,b)>0 .$$



**Theorem 1**. *The largest $b_0$ and smallest $b_1$ equal the unique $x_*>0$ with $$-x_*\frac{\psi''(x_*)}{\psi'(x_*)}=\frac53.$$ At every fixed $b/a>1$ there is exactly one change of sign under simultaneous dilation.*



# Two convexities and a logarithmic slope

Put $G(y)=\psi'(1/y)/y$. Substitution in the classical trigamma integral gives $$G(y)=\int_0^\infty e^{-t}k(ty)\,dt,\qquad k(z)=\frac{z}{1-e^{-z}} .$$ For $z>0$ the sign of $k''(z)$ equals that of $(z-2)e^z+z+2$; this last function and its derivative vanish at zero, and its second derivative is $ze^z>0$. Thus $G$ is strictly convex. Also $\log k(e^s)$ is strictly convex: its derivative is $1-z/(e^z-1)$, strictly increasing in $z=e^s$. Applying this strict convexity under the integral and then Hölder’s inequality shows that $\log G(e^s)$ is strictly convex. Its derivative $$E(y)=\frac{yG'(y)}{G(y)},\quad y=e^s,
 \qquad E(1/x)=-1-x\frac{\psi''(x)}{\psi'(x)}$$ therefore strictly increases with $y$. For $z>0$, $1\le k(z)\le 1+z$. Dominated convergence gives $G(y)\to1$ as $y\downarrow0$ and $G(y)/y\to1$ as $y\to\infty$. The asymptotic slopes of the differentiable convex function $\log G(e^s)$ are consequently zero and one. In particular $E(1/x_*)=2/3$ defines a unique $x_*$.

# Two bounds depending only on the ratio

Set $h=\tfrac12\log(b/a)>0$, $r=e^h$ and $$T=\frac{L-a}{b-L}=\frac{r^2-1-2h}{2hr^2-r^2+1}.$$ We claim that $$\label{sandwich}
 r^{-2/3}<T<\frac{1+2/r}{3}.$$ For the lower bound write $T=(1-d)/(1+d)$, where $d=\coth h-1/h$. The bound is equivalent to $d<\tanh(h/3)$ and, after clearing denominators and setting $z=2h/3$, to $\sinh(2z)+\sinh z>3z\cosh z$. The coefficient of $z^{2n+1}$ in the difference, multiplied by $(2n+1)!$, is $2^{2n+1}+1-3(2n+1)$; it vanishes for $n=0,1$ and is positive thereafter. For the upper bound one needs $$\log r>\frac{(r^2-1)(2r+1)}{B},\qquad B=r(r^2+2r+3).$$ The difference vanishes at $1$ and has derivative $(r-1)^3(r+1)(r+3)/B^2>0$. This proves <a href="#sandwich" data-reference-type="eqref" data-reference="sandwich">[sandwich]</a>.

# Universal sign and optimality

Let $\alpha=\log a$ and $H(s)=e^s\psi'(e^s)=G(e^{-s})$. Since $\psi$ increases, $D(a,b)$ has the sign of $R-T$, where $$R=\frac{\psi(b)-\psi(\sqrt{ab})}{\psi(\sqrt{ab})-\psi(a)}
 =\frac{\int_0^h H(\alpha+t+h)\,dt}{\int_0^h H(\alpha+t)\,dt}.$$ If $b\le x_*$, the logarithmic derivative of $H$ is $-E(e^{-s})\le-2/3$ throughout $[\log a,\log b]$. Thus $H(s+h)/H(s)\le r^{-2/3}$ on the first half, and integration gives $R\le r^{-2/3}<T$. If $a\ge x_*$, use instead the tangent inequality for ordinary convexity of $G$. For $y=e^{-s}$ on the first half we obtain $$\frac{H(s+h)}{H(s)}=\frac{G(y/r)}{G(y)}
 \ge 1-E(y)(1-1/r)\ge(1+2/r)/3 .$$ Hence $R>T$ on this side, including the endpoint $a=x_*$.

To show sharpness, fix $\alpha$ and let $h\downarrow0$. Taylor expansion in the integral gives $R=1+hH'(\alpha)/H(\alpha)+O(h^2)$, whereas <a href="#sandwich" data-reference-type="eqref" data-reference="sandwich">[sandwich]</a> gives $T=1-2h/3+O(h^2)$. Their difference has strictly positive linear coefficient for $a>x_*$ and strictly negative coefficient for $a<x_*$. Any attempted $b_0>x_*$ fails on short intervals inside $(x_*,b_0)$; any $b_1<x_*$ fails inside $(b_1,x_*)$.

Finally fix $h>0$. For $k>0$, strict log-convexity of $H$ gives strict increase of $H(s+k)/H(s)$ in $s$. Its $H$-weighted average on $[\alpha+h,\alpha+2h]$ exceeds that on $[\alpha,\alpha+h]$; dividing the two averages gives $R(\alpha+k)/R(\alpha)>1$. As $T$ depends only on $h$, the sign changes exactly once by continuity and the signs at small and large scales.

# Related Work

Chu, Zhang and Tang (Chu, Zhang, and Tang 2008) conjectured the positive sign without a lower cutoff. Matejíčka (Matejíčka 2018) had already disproved this and recorded $b_0\ge0.4$, $b_1\le2$. [Alzer and Kwong (2023)](https://doi.org/10.1007/s10476-023-0206-6) determined the exact cutoff $b_1=x_*$ for the positive sign. The present convexity argument gives a different proof of that known cutoff, as well as a proof of the remaining cutoff $b_0=x_*$ and the fixed-shape sign transition. Integral representations and convexity properties of polygamma functions are classical; for recent generalizations see (Zubil and Nantomah 2025). Neither trigamma convexity alone nor the earlier refutation is claimed here.

# AI Usage

OpenAI Dot developed the midpoint expansion, the two comparison inequalities, and the proof that the local transition controls every interval. It drafted this note and checked the statement against the original paper.

# AI Reviewers

A separate OpenAI Dot agent checked the integral convexities, limiting slopes, elementary ratio bounds, strict endpoint signs, sharpness, and fixed-shape monotonicity.





Alzer, H., and M. K. Kwong. 2023. “Mean Value Inequalities for the Digamma Function.” *Analysis Mathematica* 49: 1–17. <https://doi.org/10.1007/s10476-023-0206-6>.

Chu, Y., X. Zhang, and X. Tang. 2008. “An Elementary Inequality for Psi Function.” *Bulletin of the Institute of Mathematics, Academia Sinica (New Series)* 3: 373–80.





Matejíčka, Ladislav. 2018. “Notes on Three Conjectures Involving the Digamma and Generalized Digamma Functions.” *Journal of Inequalities and Applications* 2018: 342. <https://doi.org/10.1186/s13660-018-1936-z>.





Zubil, Morgan Yindobil, and Kwara Nantomah. 2025. “Limit Properties and Inequalities Involving $k$-Polygamma Functions.” *Turkish Journal of Inequalities* 9 (1): 37–48.





# The three errors

Let $S(x)=\log\Gamma(x+1)-(x+1/2)\log x+x-\frac12\log(2\pi)$. Mortici, Dumitrescu and Hu (Mortici, Dumitrescu, and Hu 2016, 196, 201–2) consider $$\begin{aligned}
 F(x)&=S(x)-\tfrac54x\log(1+1/(15x^2)),\\
 G(x)&=S(x)-x\log(1+1/(12x^2-1/10)),\\
 H(x)&=S(x)-\tfrac54x\log(1+1/(15x^2-38/(315x^2))).
\end{aligned}$$ They ask whether $F,G$ are completely monotone, and then write of their corrected approximation:

> However, the rigorous proof of the complete monotonicity of $-H$ we leave as an open problem. (Mortici, Dumitrescu, and Hu 2016, 202)



**Theorem 1**. *Neither $F$ nor $G$ is completely monotone on any tail. But for every integer $m\ge0$ and $x>A$, where $A=(38/4725)^{1/4}$, we have $(-1)^m(-H)^{(m)}(x)>0$.*



# Reading the signs from Laplace densities

Write $P(t)=\frac{t}{2}\coth(t/2)-1$ and $\mathcal DV=tV'-V$. Binet’s integral (National Institute of Standards and Technology, n.d., sec. 5.9) gives $S(x)=\int_0^\infty e^{-xt}P(t)t^{-2}\,dt$. For $x>a\ge0$, $$\begin{aligned}
 \log(1-a^2/x^2)&=2\int_0^\infty e^{-xt}(1-\cosh(at))\,dt/t,\\
 \log(1+a^2/x^2)&=2\int_0^\infty e^{-xt}(1-\cos(at))\,dt/t.
\end{aligned}$$ Differentiate in $a$ and use the value at zero. If a log factor has numerator $V(t)$ in this representation, multiplication by $x$ and integration by parts replace $V(t)/t$ by $\mathcal DV(t)/t^2$. All our $V$ vanish to second order at zero. By Bernstein’s theorem and uniqueness of Laplace transforms (Widder 1941, Ch. IV), a continuous density negative somewhere precludes complete monotonicity on *every* tail: translating beyond its exponential type simply multiplies the density by a positive exponential.

For $F$, the density multiplied by $t^2$ is $P-\frac52\mathcal D(1-\cos(at))$, $a=1/\sqrt{15}$. Along $t=(2\pi n+\pi/2)/a$, division by $t$ gives the negative limit $1/2-5/(2\sqrt{15})$. For $G$, put $u=\sqrt{3/40}$ and $v=1/\sqrt{120}$. Its logarithm has argument $(x^2+u^2)/(x^2-v^2)$, so the scaled density is $P-2\mathcal D(\cosh(vt)-\cos(ut))$. The hyperbolic term eventually dominates both $P=O(t)$ and the circular term $O(t)$, with negative sign.

# Positivity for the corrected error

Let $s=\sqrt{38/4725}$, $bc=s^2$, $c-b=1/15$, $b,c>0$. Put $B=\sqrt b$, $C=\sqrt c$, so $A=\sqrt s$. The last logarithm has argument $$\frac{(x^2-b)(x^2+c)}{(x^2-s)(x^2+s)}.$$ Thus $-H$ has density $K(t)/t^2$ for $x>A$, where $$K=\tfrac52\mathcal DU-P,\qquad
 U(t)=\cosh(At)+\cos(At)-\cosh(Bt)-\cos(Ct).$$ We use the rational estimates $0.0896<s<0.0897$, $0.0623<b<0.0624$, $0.1289<c<0.1291$, obtained by squaring in the definitions.

#### For $0<t\le12$.

The coefficient of $t^{2k}$ in $\tfrac52\mathcal DU$ is $$a_k=\frac{5(2k-1)}{2(2k)!}\big[(1+(-1)^k)s^k-b^k-(-c)^k\big].$$ The first three terms sum to $Q(t)=t^2/12-t^4/720+t^6/30240$. The signs alternate, starting positive: for even $k$, use $s^k=(b^kc^k)^{1/2}$. Also $|a_4|=\frac{35(c-b)^2(c+b)^2}{2\cdot8!}<1/12000000$. For even $k\ge6$, $$\frac{|a_k|}{a_{k-1}}\le
 \frac{c^k+b^k}{(c^{k-1}-b^{k-1})(2k)(2k-3)}
 \le\frac{2c}{(2k)(2k-3)}$$ since $b/c<1/2$. Multiplication by $t^2$ leaves this ratio below $144(0.26)/(12\cdot9)<1$. Pairing terms after $k=4$ shows $\tfrac52\mathcal DU\ge Q-t^8/12000000$.

For $d_j=4\pi^2j^2$, the classical partial fractions of $\coth$ give $P(t)=2\sum_{j\ge1}t^2/(d_j+t^2)$ (National Institute of Standards and Technology, n.d., sec. 4.36). Finite geometric division gives $$P(t)=Q(t)-2t^8\sum_{j\ge1}\frac{d_j^{-4}}{1+t^2/d_j}
 \le Q(t)-\frac{t^8}{1209600(1+t^2/(4\pi^2))}.$$ The coefficient $2\sum d_j^{-4}=1/1209600$ is also the absolute fourth even Taylor coefficient of $P$. Since $1+t^2/(4\pi^2)<5$, this proves $K(t)>0$.

#### For $t\ge12$.

With $L(w)=w\sinh(w)-\cosh(w)$, the hyperbolic portion of $\mathcal DU$ equals $$L(At)-L(Bt)=\int_{Bt}^{At}u\cosh(u)\,du
 \ge \tfrac12(s-b)t^2\cosh(Bt)>0.104t^2 .$$ Indeed $s-b>0.026$, $B>0.24$ and $\cosh(12\cdot0.24)>8$ by the first four terms of its series. The circular portion is at least $-(A+C)t-2>-0.67t-2$. Therefore $\tfrac52\mathcal DU>\frac52(0.104t^2-0.67t-2)>t/2$, whereas $P(t)=t/2-1+t/(e^t-1)<t/2$. We have shown $K>0$ on both ranges. Differentiating the Laplace integral for $x>A$ proves all asserted strict signs.

# Related work and scope

The source proves monotonicity and convexity on $[2,\infty)$ for the first two approximations and monotonicity and concavity there for $H$ (Mortici, Dumitrescu, and Hu 2016). The failures above concern the higher derivative signs and do not contradict those first estimates. We use classical transform formulas; the new comparison is for these three specified errors and makes no assertion about disconnected real branches near zero.

# AI Usage

OpenAI Dot computed the signed Laplace densities, found the two sign obstructions and supplied the positive-kernel bounds for the corrected approximation.

# AI Reviewers

A separate OpenAI Dot review checked the source normalizations, Laplace identities, coefficient pairing, partial-fraction bound and large-argument estimate. No human or formal verification is claimed.





Mortici, Cristinel, Sorinel Dumitrescu, and Yue Hu. 2016. “Monotonicity Properties Related to Some Gamma Function Estimates.” *U.P.B. Scientific Bulletin, Series A* 78 (1): 195–203.





National Institute of Standards and Technology. n.d. “NIST Digital Library of Mathematical Functions.”





Widder, David V. 1941. *The Laplace Transform*. Princeton University Press.





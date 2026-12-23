Let $I$ be an interval, let $\lambda:I^2\to(0,1)$, and set $M(x,y)=\lambda(x,y)x+(1-\lambda(x,y))y$. Call $f:I\to\mathbb R$ *$\lambda$-convex* if $$\label{eq:chord}
f(M(x,y))\le\lambda(x,y)f(x)+(1-\lambda(x,y))f(y)
\qquad (x,y\in I).$$ In Problem 9 at Będlewo in 2005, Nikodem asked (Nikodem 2006, 160): “Does there exist non-constant $\lambda$ for which $\lambda$-convexity imply Jensen convexity?” and “Does $\lambda$-convexity imply Jensen convexity for arbitrary continuous $\lambda$?” Here Jensen convexity means midpoint convexity. No measurability or boundedness hypothesis is made on $f$. This matters: regularity theorems for variable-weight convexity require additional hypotheses (Adamek 2004). At the same meeting Adamek described a weight for which equality in every tested chord forces ordinary affinity (Nikodem 2006, 130); this concerns the equality case, not all functions satisfying the inequality.



**Theorem 1**. *If $\lambda(x,y)=t(|x-y|)$ for a map $t:[0,\infty)\to(0,1)$, every $\lambda$-convex $f$ is midpoint convex. Continuity of $t$ is unnecessary.*





*Proof.* Fix $x<y$ and write $c=(x+y)/2$, $d=(y-x)/2$, $r=t(d)$. Let $$u=M(x,c)=c-rd,\qquad v=M(c,y)=c+(1-r)d .$$ The three pairs $(x,c)$, $(c,y)$ and $(v,u)$ have the same distance $d$, so all use the same weight $r$; in particular $M(v,u)=c$. Three applications of <a href="#eq:chord" data-reference-type="eqref" data-reference="eq:chord">[eq:chord]</a> give $$\begin{aligned}
 f(c)&\le r f(v)+(1-r)f(u)\\
 &\le [r^2+(1-r)^2] f(c)+r(1-r)[f(x)+f(y)].
\end{aligned}$$ Since $r(1-r)>0$, cancellation gives $2f(c)\le f(x)+f(y)$. ◻



This is the constant-weight midpoint argument of Daróczy and Páles in its three-chord form (Kiss and Páles 2016, Introduction); the new observation needed here is that all three chord lengths coincide. For example $t(d)=\tfrac12+d^2/(4(1+d^2))$ gives a nonconstant real-analytic weight.



**Theorem 2**. *On $(0,\infty)$ the real-analytic weight $\lambda(x,y)=y/(x+y)$ admits a $\lambda$-convex function that is not midpoint convex. In fact equality holds throughout <a href="#eq:chord" data-reference-type="eqref" data-reference="eq:chord">[eq:chord]</a>.*





*Proof.* Here $M(x,y)=H=2xy/(x+y)$ and $1/H=(1/x+1/y)/2$. For any $\mathbb Q$-linear function $A:\mathbb R\to\mathbb R$, put $f(x)=xA(1/x)$. Then $$f(H)=\frac{H}{2}\bigl[A(1/x)+A(1/y)\bigr]
     =\frac{y}{x+y}f(x)+\frac{x}{x+y}f(y).$$ Choose $\theta=2^{-1/3}\in(0,1)$. The numbers $1,(1-\theta)^{-1},(1+\theta)^{-1}$ are linearly independent over $\mathbb Q$. Indeed, a rational relation gives, after multiplication by $1-\theta^2$, the polynomial $$a(1-\theta^2)+b(1+\theta)+c(1-\theta)=0;$$ its coefficients vanish since $\theta$ has degree three, whence $a=b=c=0$. Extend these three numbers to a Hamel basis and prescribe $A$ to take values $1,0,0$ on them and zero on the remaining basis vectors. Now $f(1)=1$ whereas $f(1-\theta)=f(1+\theta)=0$. ◻



The obstruction persists for weights arbitrarily close to $1/2$. For rational $0<\delta<1/2$, the affine substitution $x\mapsto 1+\delta x$ gives $$\lambda_\delta(x,y)=\frac{1+\delta y}{2+\delta(x+y)}
 \qquad (-1<x,y<1).$$ Use the preceding construction with $\delta\theta$ in place of $\theta$, which still has degree three, and pull $f$ back along the same substitution. The midpoint violation is now at $-\theta,0,\theta$, while $|\lambda_\delta(x,y)-1/2|\le\delta/[2(1-\delta)]$ throughout the square. Small uniform variation in the weight does not suffice.

#### AI Usage.

OpenAI Dot developed the equal-gap proof, derived the reciprocal transformation, and checked the rational-linear construction against the original question and the literature on mean convexity.

#### AI Reviewers.

A second OpenAI Dot agent independently checked the equal-gap proof, the independence of the three reciprocals, and the affine rescaling of the weight. No human or proof-assistant verification is claimed.





Adamek, Mirosław. 2004. “A Characterization of $\lambda$-Convex Functions.” *Journal of Inequalities in Pure and Applied Mathematics* 5 (3): Article 71. <https://www.emis.de/journals/JIPAM/images/060_04_JIPAM/060_04.pdf>.





Kiss, Tibor, and Zsolt Páles. 2016. “Implications Between Generalized Convexity Properties of Real Functions.” *Journal of Mathematical Analysis and Applications* 434: 1852–74. <https://doi.org/10.1016/j.jmaa.2015.10.009>.





Nikodem, Kazimierz. 2006. “Problem 9, in Report of Meeting, 10th International Conference on Functional Equations and Inequalities.” *Annales Academiae Paedagogicae Cracoviensis, Studia Mathematica* 5: 160. <https://rep.up.krakow.pl/xmlui/handle/11716/6649>.





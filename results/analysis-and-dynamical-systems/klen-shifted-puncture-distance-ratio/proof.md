# The original question

On $G=\mathbb R^n\setminus\{z\}$, $n\ge2$, put $$q(x,y)=\frac{|x-y|}{\sqrt{(1+|x|^2)(1+|y|^2)}},
 \qquad j_G(x,y)=\log\left(1+\frac{|x-y|}{\min\{|x-z|,|y-z|\}}\right).$$ The best constant in $q\le c_{G,j}j_G$ is $c_{G,j}=\sup_{x,y\in G,\ x\ne y}q(x,y)/j_G(x,y)$. Klén (Klén 2009, Open Problem 3.19, p. 17) asks:

> “What is the exact value of $c_{G,j}$ for the domain $G=\mathbb R^n\setminus\{z\}$, $z\in\mathbb R^n\setminus\{0\}$?”

Write $t=|z|$, $s=(1+t^2)^{-1/2}$, $c=ts$, and $a=\sqrt{1+t^2}-t=s/(1+c)$.



**Theorem 1**. *For $0<r\le1$ and $t\ge0$, the minimum of $j_G(x,y)$ over all pairs with $q(x,y)=r$ is $$J_t(r)=\log\left(1+\frac{2sr}{1+c\sqrt{1-r^2}}\right).$$*





*Proof.* Under inverse stereographic projection write $X,Y,Z\in S^n$ for $x,y,z$, and $N$ for the omitted north pole. Then $|X-Y|=2q(x,y)$, $|Z-N|=2s$, $|Z+N|=2c$, and $$e^{j_G(x,y)}-1
 =\frac{|X-Y||Z-N|}{\min\{|X-Z||Y-N|,\ |Y-Z||X-N|\}} .$$ To minimize this expression, maximize the smaller crossed product in the denominator. Set $u=(X+Y)/2$, $v=(X-Y)/2$. Then $u\perp v$, $|v|=r$, and $|u|=h:=\sqrt{1-r^2}$. For $P\in\{Z,N\}$, $$|X-P||Y-P|=2\sqrt{(1-u\cdot P)^2-(v\cdot P)^2}\le2(1-u\cdot P).$$ The smaller crossed product is at most their geometric mean. By the last inequality, arithmetic–geometric mean, and Cauchy–Schwarz, it is therefore at most $$2\sqrt{(1-u\cdot Z)(1-u\cdot N)}
 \le2\left(1-u\cdot\frac{Z+N}{2}\right)\le 2(1+hc).$$ For $t>0$, take $u=-h(Z+N)/|Z+N|$ and take $v$ of length $r$ perpendicular to both $Z$ and $N$; the perpendicular space has positive dimension since $n\ge2$. Then $X=u+v$ and $Y=u-v$ are on the sphere and neither is $N$ or $Z$. Both crossed products equal $2(1+hc)$. For $t=0$ we have $Z=-N$; choose $u$ and $v$ orthogonal to each other in $N^\perp$ with the same prescribed lengths. Equality follows in this case as well. ◻





**Theorem 2**. *For $t>0$ the exact constant is $$c_{G,j}=\frac{2aw_*}{(a^2+w_*^2)\log(1+4w_*/(1+w_*^2))},$$ where $w_*$ is the unique root in $(0,a)$ of $$\frac{2w(1-a^2)}{a^2-w^2}
 =\frac{(1+4b)\log(1+4b)-4b}{4b^2},
 \qquad b=\frac{w}{1+w^2}.$$ It is attained. For $t=0$, $c_{G,j}=1/\log3$.*





*Proof.* Write $r=\sin\theta$ with $0<\theta\le\pi/2$, and $w=a\tan(\theta/2)$. Then $0<w\le a$, $r=2aw/(a^2+w^2)$ and $J_t(r)=\log(1+4w/(1+w^2))$. Consequently $$\frac{J_t(r)}r=\frac{a^2+w^2}{2a}\int_0^4\frac{dk}{1+kw+w^2}.$$ Differentiating in $w$, the sign of the derivative is the sign of $$\int_0^4 \frac{k(w^2-a^2)+2w(1-a^2)}{(1+kw+w^2)^2}\,dk.$$ Let $M(b)$ denote the mean of $k$ under the density on $[0,4]$ proportional to $(1+bk)^{-2}$. For $0<w<a$ the sign just found is that of $2w(1-a^2)/(a^2-w^2)-M(b)$. Direct integration gives the right-hand side of the stated equation as $M(b)$. For $b_2>b_1\ge0$, the density ratio is a positive constant times $[(1+b_1 k)/(1+b_2 k)]^2$, strictly decreasing in $k$. Hence $M(b_2)<M(b_1)$ (equivalently, $M'(b)=-2\operatorname{Cov}_b(k,k/(1+bk))<0$). As $w$ increases from zero to $a<1$, $b$ increases, while $2w(1-a^2)/(a^2-w^2)$ strictly increases from zero to infinity. Thus the unique root gives the global minimum of $J_t(r)/r$ and Theorem <a href="#profile" data-reference-type="ref" data-reference="profile">1</a> proves attainment of its reciprocal. At $t=0$, $a=1$ and the derivative integrand is strictly negative for $0<w<1$ and $k>0$; evaluate at $w=1$. ◻



# Related Work

Klén proved the centered case in Theorem 3.9 of (Klén 2009) and bounded the general punctured-space constant in Lemmas 3.12–3.13. Klén and Vuorinen (Klén and Vuorinen 2012) studied inclusions between metric balls, in particular on $\mathbb R^n\setminus\{0\}$. The neighboring Problem 3.18 replaces $j_G$ by the quasihyperbolic length metric; its answer appears in (Klén, Vuorinen, and Zhang 2014, Theorem 3.4). That is a different problem.

# AI Usage

OpenAI Dot developed the spherical extremal argument and the one-variable optimization.

# AI Reviewers

A separate OpenAI Dot agent checked the original question, the equalities in the spherical proof, the scalar monotonicity argument and both endpoint cases. No human or proof-assistant verification is claimed.





Klén, Riku. 2009. *On Hyperbolic Type Metrics*. Annales Academiæ Scientiarum Fennicæ Mathematica Dissertationes 152. Suomalainen Tiedeakatemia. <https://www.acadsci.fi/mathematica/e-theses/klen.pdf>.





Klén, Riku, and Matti Vuorinen. 2012. “Inclusion Relations of Hyperbolic Type Metric Balls.” *Publicationes Mathematicae Debrecen*. <https://doi.org/10.5486/PMD.2012.5129>.





Klén, Riku, Matti Vuorinen, and Xiaohui Zhang. 2014. “Quasihyperbolic Metric and Möbius Transformations.” *Proceedings of the American Mathematical Society* 142: 311–22. <https://arxiv.org/abs/1108.2967>.





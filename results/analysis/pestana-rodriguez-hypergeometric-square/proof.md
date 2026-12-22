# The question

Write $F(a,b;c;z)={}_2F_1(a,b;c;z)$. Pestana and Rodríguez (Pestana and Rodríguez 1996, 97, Section 5) ask whether $$F(p,q;p+q+n;z)^2\asymp F(2p,2q;2p+2q+2n-\tfrac12;z)$$ for positive integers $p,q,n$ and $0\le z\le1$. Their notation asks for both uniform bounds. We prove that, for all real $a,b>0$, $n\ge1$ and $0\le z\le1$, with $c=a+b+n$, $$e^{-2}F(2a,2b;2c-\tfrac12;z)
 \ \le\ F(a,b;c;z)^2\ \le\ F(2a,2b;2c-\tfrac12;z).$$ The right inequality is strict for $z>0$; equality at zero proves sharpness. We do not claim optimality of the lower factor.

# Proof

Put $y=F(a,b;c;z)$, $Z=F(2a,2b;2c-\tfrac12;z)$, and $z=\sin^2(\theta/2)$. Both functions are positive by their power series. Dots denote derivatives in $\theta$. Set $$v=\frac{d}{d\theta}\log y,\qquad
 w=\frac12\frac{d}{d\theta}\log Z,\qquad
 A=\frac{c-\frac12-(a+b)z}{\sqrt{z(1-z)}}.$$ The Gauss differential equation and $dz/d\theta=\sqrt{z(1-z)}$ give $$\dot v=ab-v^2-Av,\qquad \dot w=2(ab-w^2-Aw).$$ For $t=\tan(\theta/2)$, $A=A_0/t+Bt$ with $A_0=c-\tfrac12$ and $B=n-\tfrac12$, so $A$ decreases and then increases. In $$\ddot v+(2v+A)\dot v=-\dot A v$$ the right-hand side is positive before the minimum of $A$ and negative after it. Also $v=ab\,\theta/(2c)+O(\theta^3)>0$ near zero and $v>0$ throughout by the positive series. Thus an integrating factor shows that $\dot v$ starts positive and can change sign at most once, from positive to negative.

Write $d=w-v$, so $$\dot d+2(A+v+w)d=\dot v.$$ Near zero $w=ab\,\theta/(2c-\tfrac12)+O(\theta^3)$, so $d>0$ there. The same integrating-factor argument shows $d$ can change sign at most once, from positive to negative. Hence $\log(Z/y^2)$, with angular derivative $2d$, has its minimum at an endpoint. Its value at $z=0$ is zero. At $z=1$, Gauss summation gives $$\frac{y(1)^2}{Z(1)}=\frac{T(c)T(n)}{T(a+n)T(b+n)},
 \qquad T(s)=\frac{\Gamma(s)^2}{\Gamma(2s-\frac12)}.$$ By gamma duplication, $$(\log T)''(s)=2\psi'(s)-\psi'(s-\tfrac14)-\psi'(s+\tfrac14)<0$$ for $s>1/4$, since trigamma is strictly convex by its reciprocal-square series. The pair $c,n$ is more spread out than the strictly interior pair $a+n,b+n$ of the same sum, so this ratio is less than one. The initial strict increase of $\log(Z/y^2)$ and its positive value at $z=1$ give the strict upper comparison away from zero.

For the other direction, define $\lambda>0$ by $\lambda^2+A\lambda=ab$. Where $A$ decreases, put $s=Bt^2/A_0\in[0,1]$. Then $$-\frac{\dot A}{A^2}
 =\frac{(1/A_0+s/B)(1-s)}{2(1+s)^2}
 \le \frac1{2B}\le1.$$ It follows from $\dot\lambda=-\dot A\lambda/(A+2\lambda)$ that $\dot\lambda\le A\lambda$, also where $A$ increases. Thus $\lambda/2$ is a subsolution of the equation for $v$, since $$ab-(\lambda/2)^2-A\lambda/2
 =\tfrac12 A\lambda+\tfrac34\lambda^2\ge\tfrac12\dot\lambda .$$ As $\theta\downarrow0$, $v/\lambda\to A_0/c>1/2$; comparison starting at small positive $\theta$ yields $v\ge\lambda/2$. The constant $\sqrt{ab}$ is a supersolution, hence $v\le\sqrt{ab}$. Since $w>0$, the damping coefficient in the equation for $d$ satisfies $2(A+v+w)\ge A+\lambda\ge\sqrt{ab}$, the last inequality following from $ab=\lambda(A+\lambda)$.

Variation of constants from $\epsilon>0$, followed by $\epsilon\downarrow0$ using $d(\epsilon)\to0$, gives $$d_+(\theta)\le\int_0^\theta e^{-\sqrt{ab}(\theta-s)}(\dot v(s))_+\,ds.$$ The preceding sign result and bound on $v$ give $\int_0^\pi(\dot v)_+\le\sqrt{ab}$. Integrating the display yields $\int_0^\pi d_+\le1$, so $\log(Z/y^2)\le2$. Convergence of both Gauss sums extends the bound to $z=1$.

# Related Work

Pestana and Rodríguez identify endpoint and zero-parameter cases and the classical Clausen formula at $n=1/2$, for which see also (NIST Digital Library of Mathematical Functions, n.d., sec. 16.12). The two-sided estimate here holds on the full integer-parameter domain of their question.

# AI Usage

OpenAI Dot developed the angular differential comparison, the one-switch argument and uniform lower bound, checked the original two-sided notation, and drafted the note.

# AI Reviewers

A separate OpenAI Dot reviewer checked both Riccati equations, the sign and gamma arguments, and the subsolution and positive-variation estimate, and independently identified the sharper damping bound used here.





NIST Digital Library of Mathematical Functions. n.d. “Chapter 16, Section 16.12: Products.” <https://dlmf.nist.gov/16.12>.





Pestana, Domingo, and José M. Rodríguez. 1996. “Uniform Asymptotic Estimates of Hypergeometric Functions Appearing in Potential Theory.” *Methods and Applications of Analysis* 3 (1): 80–97. <https://doi.org/10.4310/MAA.1996.V3.N1.A5>.





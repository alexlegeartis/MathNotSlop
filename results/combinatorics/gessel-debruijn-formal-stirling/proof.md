Let $g(u)=u-\log(1+u)$ and let $V$ be the compositional inverse of $U(u)=\sqrt{2g(u)}$, with $U(u)=u+O(u^2)$. Write $V(u)=\sum_{n\ge1}v_nu^n/n!$ and $B(x)=\sum_{k\ge2}B_kx^{k-1}/[k(k-1)]$, with Bernoulli convention $B_1=-1/2$. De Bruijn obtained $$\sum_{k\ge0}\frac{v_{2k+1}}{2^k k!}x^k=\exp B(x)
 \tag{1}$$ by comparing two asymptotic expansions of the gamma function (Bruijn 1981, 70). Gessel asked in his manuscript of June 2, 1999:

> “It would be interesting to find a formal power series proof of (12), but (as de Bruijn observed) this seems to be difficult.” *Gessel, p. 6, Eq. (12) (1999 manuscript) (Gessel 2005)*

He repeated the question in a later interview (Mansour 2022, item (1), p. 3). The identity itself is not new.

#### Formal substitution.

Define a rational linear functional $M$ by $M(y^{2k})=(2k-1)!!$, including $M(1)=1$, and $M(y^{2k+1})=0$. Extend it coefficientwise to $\mathbb Q[y][[h]]$. The identity $M((\partial_y-y)H)=0$ holds by checking monomials. If $F(y)=y+O(h)$ in this ring, put $F_s=y+s(F-y)$ and $E_s=\exp((y^2-F_s^2)/2)$. The product rule gives, coefficientwise, $$\partial_s[F_s' E_s H(F_s)]=(\partial_y-y)[(\partial_s F_s)E_sH(F_s)].$$ After applying $M$, each coefficient is a polynomial in $s$ with derivative zero. Evaluating at $s=0,1$ yields $$M(H(y))=M\!\left(F'\exp((y^2-F^2)/2)H(F)\right).
 \tag{2}$$ All exponents in (2) vanish modulo $h$, so no convergence is needed.

#### The shift equation.

Put $x=h^2$ and set $$S_x(f)=M\!\left(f(hy)\exp\!\big(y^2/2-g(hy)/h^2\big)\right),\qquad S(x)=S_x(1).$$ The exponent vanishes modulo $h$ and the result is even in $h$, by the parity of $M$. Applying (2) with $F(y)=V(hy)/h$ shows that $S(x)=M(V'(hy))$, the left side of (1). The monomial rule $M((\partial_y-y)H)=0$ applied to the weighted integrand gives $xS_x(f')=S_x(g'f)$. For $f=(1+u)e^{-u}=e^{-g(u)}$, the two functions $f'$ and $g'f$ are $-ue^{-u}$ and $ue^{-u}$. Since $1+x$ is a unit, $S_x(ue^{-u})=0$, so $S_x(e^{-g})=S_x(e^{-u})$.

On the first side substitute $F=y/\sqrt{1+x}$ in (2), obtaining $(1+x)^{-1/2}S(x/(1+x))$. On the second side substitute $F=(y-h)/(1+x)$. With $w=hy$ and $u=hF$, we have $g(u)+xu=g(w)+\log(1+x)-x$, so that side equals $(1+x)^{-1}\exp(1-\log(1+x)/x)S(x)$. Both substitutions satisfy $F\equiv y\pmod h$. Thus $$\log S(x/(1+x))-\log S(x)=1-(x^{-1}+1/2)\log(1+x).
 \tag{3}$$

#### Bernoulli solution and uniqueness.

Set $z=1/x$, $D=d/dz$, and $b(t)=t/(e^t-1)$. Treat $\log z$ as a formal symbol with derivative $1/z$. The vanishing of the odd $B_k$ for $k>1$ and the explicit derivatives of $\log z$ give $$B(1/z)=\left(\frac{b(D)-1+D/2}{D}\right)\log z.$$ The quotient is an ordinary formal series evaluated at $D$, not an inverse differentiation. Applying $e^D-1$ gives $[1-(e^D-1)/D+(e^D-1)/2]\log z$. Here $e^D$ shifts $z$ to $z+1$, and $((e^D-1)/D)\log z=(z+1)\log(z+1)-z\log z-1$, by applying the shift difference to the formal primitive $z\log z-z$. This gives exactly the right side of (3). Finally the shift difference on $x\mathbb Q[[x]]$ is injective: a leading term $ax^k$ contributes $-ka x^{k+1}$ to the difference. Since $S(0)=1$, (3) implies $\log S=B$, proving (1).

# Related Work

De Bruijn’s derivation compares analytic asymptotic expansions, as reported by Gessel. Here the Gaussian moment functional and its change of variables operate entirely on formal rational power series; no asymptotic expansion is invoked. Targeted searches through 2026 did not locate the same formal proof.

# AI Usage

OpenAI developed the coefficientwise substitution and integration-by-parts argument, derived the exact Stirling shift, and checked the Bernoulli solution and uniqueness.

# AI Reviewers

An independent OpenAI reviewer checked the formal substitution, the two rescalings, the Bernoulli shift and the original question’s scope.





Bruijn, N. G. de. 1981. *Asymptotic Methods in Analysis*. Dover.





Gessel, Ira M. 2005. “On Miki’s Identity for Bernoulli Numbers.” *Journal of Number Theory* 110 (1): 75–82. <https://doi.org/10.1016/j.jnt.2003.08.010>.





Mansour, Toufik. 2022. “Interview with Ira Gessel.” *Enumerative Combinatorics and Applications* 2 (2): S3I8. <https://doi.org/10.54550/ECA2022V2S2I8>.





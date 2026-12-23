# Original question

On $x^2/a+y^2/b+z^2/c=1$ with $a,b,c>0$, use the ambient metric $dx^2+dy^2-dz^2$. The open equatorial belt is Lorentzian; its two boundary curves are the *tropics*. The problem concerns chains formed by alternating the two null geodesic families between the tropics. Tabachnikov asked the following at ICERM in 2012, and again in Section 7 of his problem list (Tabachnikov 2012, 2015).

> Find conditions on the numbers $a,b,c$ ensuring the existence of $(n,r)$-chains. *[Summer@ICERM problem list (2012), §3.1, p. 10](https://icerm.brown.edu/summerug/2012/problem_list_2012.pdf#page=10)*

Here $n$ counts segments and $r$ counts turns around the equator. We orient the chain so that $r>0$.



**Theorem 1**. *Let $\omega(\theta)=a\sin^2\theta+b\cos^2\theta$ and $$I(a,b,c)=2\int_0^{\pi/2}
 \sqrt{\frac{\omega(\theta)}{c+\omega(\theta)}}\,d\theta .$$ For positive integers $n,r$, an $n$-segment chain closes with $r$ turns if and only if $n$ is even and $$I(a,b,c)=\frac{\pi n}{n+2r}.$$ For fixed $a,b>0$ and admissible $n,r$, this determines exactly one $c>0$. If $r/n=p/q$ in lowest terms, the first return is at $\operatorname{lcm}(2,q)$ segments.*



# Null propagation on the belt

Put $s\in[-\sqrt c,\sqrt c]$, $v=c-s^2$, and $D(\theta)=\cos^2\theta/(a+c)+\sin^2\theta/(b+c)$. The closed belt has the parametrization $$x=\sqrt{\frac{a(a+v)}{a+c}}\cos\theta,\quad
 y=\sqrt{\frac{b(b+v)}{b+c}}\sin\theta,\quad
 z=s\sqrt{cD(\theta)} .$$ These points satisfy the ellipsoid equation. For a point of the closed belt the Lorentz normal has squared length $x^2/a^2+y^2/b^2-z^2/c^2\ge0$. The function $$G(v)=\frac{(a+c)x^2}{a(a+v)}+
       \frac{(b+c)y^2}{b(b+v)}$$ therefore has $G(0)\ge1$ and $G(c)\le1$. It is strictly decreasing because $(x,y)\ne(0,0)$ there. Its unique value $G(v)=1$ determines the displayed sine and cosine, and the ellipsoid equation gives $z^2=c(c-v)D(\theta)$. This proves that the parametrization covers the belt uniquely (modulo $2\pi$ in $\theta$). Its inverse is smooth, by $G'<0$ and $s=z/\sqrt{cD}$. The tropics have $v=0$.

Direct differentiation gives the metric $$(v+\omega)\left[
 \frac{\omega}{c+\omega}\,d\theta^2
 -\frac{v}{(a+v)(b+v)}\,ds^2\right].$$ For clarity, the cross term cancels from $a/(a+c)-b/(b+c)=c[1/(b+c)-1/(a+c)]$. The $ds^2$ term is $-v[\cos^2\theta/(a+v)+\sin^2\theta/(b+v)]$. The $d\theta^2$ term is $$\frac{a(a+v)\sin^2\theta}{a+c}+
 \frac{b(b+v)\cos^2\theta}{b+c}
 -\frac{c(c-v)(D')^2}{4D}.$$ Here $D=(c+\omega)/((a+c)(b+c))$, and $a\sin^2\theta/(a+c)+b\cos^2\theta/(b+c)-\omega/(c+\omega)
=-c(D')^2/(4D)$ by a common denominator. This gives the stated coefficient.

Set $$\Theta=\int_0^\theta\sqrt{\frac{\omega(t)}{c+\omega(t)}}\,dt,\qquad
 S=\int_0^s\sqrt{\frac{c-u^2}{(a+c-u^2)(b+c-u^2)}}\,du.$$ The metric is conformal to $d\Theta^2-dS^2$ in the open belt. The null paths are straight lines of slopes $\pm1$ in these coordinates. They are geodesics up to reparametrization: for a regular null curve on a Lorentz surface, its acceleration is perpendicular to its null tangent, hence parallel to that tangent. The $S$ coordinate extends as a strictly increasing homeomorphism of the closed interval. The tropics differ by $$J=\int_0^c\sqrt{\frac{v}{(v+a)(v+b)(c-v)}}\,dv,$$ by changing variables on both half intervals. The horizontal circumference is $2I$. When one switches null family at a tropic, the sign of the $S$-motion reverses and that of the $\Theta$-motion does not. Thus every positively oriented segment advances $\Theta$ by $J$. A horizontal circuit is one turn around the equator since $\theta$ is the angular coordinate up to a positive separate scaling of $x$ and $y$. Closure with $r$ turns is exactly $n$ even and $nJ=2rI$.

# Complementary integrals

Assume first $a>b$ and write $d\mu(\lambda)=d\lambda/\sqrt{(a-\lambda)(\lambda-b)}$ on $(b,a)$. Changing variables $\lambda=\omega(\theta)$ gives $I=\int_b^a\sqrt{\lambda/(c+\lambda)}\,d\mu(\lambda)$. The elementary integral identities are $$\begin{split}
 \frac1{\sqrt{(v+a)(v+b)}}&=
  \frac1\pi\int_b^a\frac{d\mu(\lambda)}{v+\lambda},\\
 \int_0^c\frac{\sqrt{v/(c-v)}}{v+\lambda}\,dv
  &=\pi\left(1-\sqrt{\frac{\lambda}{c+\lambda}}\right).
 \end{split}$$ For the first, set $\lambda=(a+b)/2+(a-b)\cos t/2$ and use the tangent half-angle substitution. In the second, set $v=c\sin^2t$, then use $\int_0^{\pi/2}(\lambda+c\sin^2t)^{-1}dt=\pi/(2\sqrt{\lambda(\lambda+c)})$, obtained by $u=\tan t$. Tonelli’s theorem and $\mu((b,a))=\pi$ now give $J=\pi-I$. Symmetry handles $b>a$, and continuity gives $a=b$. Consequently $nJ=2rI$ is the stated equality. The integral $I$ strictly decreases continuously from $\pi$ to $0$ as $c$ increases from zero to infinity. In the rotational case $a=b$ one obtains $c/a=(1+2r/n)^2-1$ directly.

The first return needs both an even number of segments and an integer winding; each segment advances by the fraction $J/(2I)=r/n$ of one circuit. Hence the least return length is $\operatorname{lcm}(2,q)$ as claimed.

# Related work and scope

Genin, Khesin and Tabachnikov proved the porism and computed the invariant equatorial density (Genin, Khesin, and Tabachnikov 2007, secs. 4–5); in our coordinates that density is proportional to $d\Theta$. The computation here gives its exact step translation and winding. Wüstholz stated a criterion in period-subspace notation for axes defined over a number field (Wüstholz 2017, 81). The criterion above is a scalar integral equality for arbitrary positive real parameters, not an algebraic Cayley determinant. No firstness claim is made.

# AI Usage

OpenAI Dot recovered the primary problem, derived the global belt coordinates and the complementary integral identity, and assembled the exact closure and first-return test. The proof does not rely on numerical computation.

# AI Reviewers

An independent OpenAI reviewer checked the 2012 source and its scope, the coordinate inversion and metric coefficients, the tropic continuation, the integral identity, the parity and winding, and the distinctions from the 2007 and 2017 sources.





Genin, Daniel, Boris Khesin, and Serge Tabachnikov. 2007. “Geodesics on an Ellipsoid in Minkowski Space.” *L’Enseignement Mathématique* 53 (3–4): 307–31. <https://doi.org/10.5169/seals-109549>.





Tabachnikov, Serge. 2012. “Cayley Theorem for Null Geodesics on an Ellipsoid in Minkowski Space.” Summer@ICERM problem list, Section 3.1, p. 10. <https://icerm.brown.edu/summerug/2012/problem_list_2012.pdf#page=10>.





———. 2015. “A Baker’s Dozen of Problems.” *Arnold Mathematical Journal* 1: 59–67. <https://doi.org/10.1007/s40598-014-0001-3>.





Wüstholz, Gisbert. 2017. “Periods and Billiards on the Triaxial Ellipsoid.” Ha Long lecture slides, pp. 78–81. <https://viasm.edu.vn/Cms_Data/Contents/viasm/Media/file/billards_halong2017.pdf#page=81>.





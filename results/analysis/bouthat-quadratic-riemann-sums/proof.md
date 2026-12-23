# Question and related work

Let $L_n f=n^{-1}\sum_{j=0}^{n-1}f(j/n)$ and $R_nf=n^{-1}\sum_{j=1}^nf(j/n)$. Bouthat (Bouthat 2024, Conjecture 3.2 and final question (3)) asks:

> *Can we prove or disprove Conjecture 3.2?*

The conjecture concerns just the family $f_b$ in the abstract. Following work of Borwein, Borwein and Sims and of Bouthat, Mashreghi and Morneau-Guérin (reviewed in (Bouthat 2024)), Bouthat’s Theorem 3.1 gives the stated monotonicities through $\beta=(3+\sqrt{13})/4$, except for the two proposed nonmonotonicity intervals. The endpoint $L_n f_2=n\sum_{j=1}^n j^{-2}$ is known and immediate; $R_nf_2$ is undefined. We do not characterize monotonicity for arbitrary integrands.



**Theorem 1**. *For $\beta<b<2$, $L_n f_b$ strictly increases and $R_n f_b$ strictly decreases. For $1/2<b<1$ the left sums are nonmonotone, and for $1<b<3/2$ the right sums are nonmonotone.*



Write $f=f_b$, $c=2-b$ and $D=f(1)-f(0)=1/c-1$. The first left increment is $(f(1/2)-1)/2>0$ if $b>1/2$; the first right increment is $(f(1/2)-f(1))/2>0$ if $b<3/2$. By Euler–Maclaurin, $$L_nf=\int_0^1f-\frac{D}{2n}
       +\frac{f'(1)-f'(0)}{12n^2}+O(n^{-4}),\qquad R_nf=L_nf+D/n.$$ Thus the eventual increments have signs $D$ and $-D$ when $D\ne0$, proving the nonmonotonicity assertions. It remains to treat $0<c\le c_*=(5-\sqrt{13})/4$.

# Two consecutive quadrature grids

Write $T_n=(L_n+R_n)/2$ and $h_u(x)=(x-u)_+$. The function $K_n(u)=2n(n+1)(T_n-T_{n+1})h_u$ is piecewise linear on the union of the two grids. Since $(T_n-\int_0^1)h_u=\{nu\}(1-\{nu\})/(2n^2)$, its values at the interior nodes are $$-\frac{n}{n+1}u(1-u)\quad(n\text{-grid}),\qquad
 \frac{n+1}{n}u(1-u)\quad((n+1)\text{-grid}).$$ Its endpoint values vanish. At every node its absolute value is at most $\min(u,1-u)$, hence the same is true everywhere by concavity of that bound. The quadrature difference annihilates affine functions. Integrating the hinges against $f''$ therefore shows that $$\label{tent}
 \int_0^1\min(x,1-x)|f''(x)|\,dx<D$$ suffices for $L_{n+1}f>L_nf$ and $R_{n+1}f<R_nf$ simultaneously.

For $1/7\le c\le c_*$, the unique interior inflection point is $z=1-c/2-h$ with $h=\sqrt{c(4-c)/12}$ and $z\ge1/2$. The second derivative is positive before $z$ and negative after it. Integrating <a href="#tent" data-reference-type="eqref" data-reference="tent">[tent]</a> by parts on the three subintervals gives the equivalent test $$f(z)+(1-z)f'(z)<f(1)+f(1/2)-f(0).$$ Set $v=c/(2h)=\sqrt{3c/(4-c)}$. Then $1/3\le v\le11/20$ (use $c_*<7/20$), $c=4v^2/(3+v^2)$, and $h=2v/(3+v^2)$. The inequality is $$\frac{(3+v)(3+v^2)^2}{32v^2}<
 \frac{3+v^2}{4v^2}+\frac{4(3+v^2)}{3+9v^2}-1 .$$ Multiply the right minus the left by $96v^2(1+3v^2)$ and call the polynomial $P(v)$. The function $$P(v)/v^2=231-9v^{-2}-27v^{-1}-99v-259v^2-57v^3-27v^4-9v^5$$ is concave for $v>0$. At the endpoints, $$P(1/3)=128/243,\qquad P(11/20)=2692017721/1280000000.$$ Both are positive. This proves <a href="#tent" data-reference-type="eqref" data-reference="tent">[tent]</a>.

# A half-lattice near the pole

Suppose $0<c\le1/7$ and put $e=\sqrt c$. Interpolate $L_nf$ to real $t>0$ by $$F(t)=\sum_{j\ge1}\frac{t}{j^2-ctj+ct^2}
       -\sum_{j\ge1}\frac{t}{j^2+(2-c)tj+t^2}.$$ At $t=n$ the second sum cancels the tail past $n$ in the first. The remainders and their derivatives converge locally uniformly by comparison with $\sum j^{-2}$. With $$k_a(y)=\left(\frac{y}{1-ay+y^2}\right)'=\frac{1-y^2}{(1-ay+y^2)^2},\qquad s=te,$$ differentiation gives $$ct^2 F'(t)=-\sum_{j\ge1} k_e(j/s)+c\sum_{j\ge1} k_{c-2}(j/t).$$ The partial-fraction expansion of $\coth$ (National Institute of Standards and Technology, n.d., sec. 4.36) and differentiation give $$-\sum_{j\ge1} k_0(j/s)= A(s):=\frac12\left[1-\left(\frac{\pi s}{\sinh(\pi s)}\right)^2\right].$$ For every function used below the integral of $k_a$ vanishes. The trapezoid estimate on each cell gives $$\left|\sum_{j\ge1}g(j/d)+g(0)/2-d\int_0^\infty g\right|\le \operatorname{Var}(g)/2$$ for the decaying integrable functions $g$ of bounded variation considered here. Indeed the cell error is at most half the variation on that cell, by the Stieltjes integration-by-parts formula. For $a=c-2$, $k_a$ starts at $1$, has one minimum and tends to zero: its derivative has the sign of $y^3-3y+a$. Its minimum is at least $-1/8$ since $(y^2-1)/(1+y^2)^2\le1/8$ and $a<0$. Consequently the tail sum lies in $[-9/8,1/8]$.

We bound the other perturbation by $\operatorname{Var}(k_e-k_0)/2<27/100$. Set $x=y/(1+y^2)$, $w=|1-y^2|/(1+y^2)$, so $x=\sqrt{1-w^2}/2$. Multiply the expansion $(1-ex)^{-2}-1=\sum_{m\ge1}(m+1)e^m x^m$ by $k_0(y)$. On either side of $y=1$ the absolute value of the $m$th profile, before its scalar coefficient, is $$g_m^\pm(w)=x^m w(1\pm w)/2,\qquad 0\le w\le1.$$ Each profile vanishes at both ends and has a unique maximum: its log derivative has the sign of $1\pm w-(m+2)w^2$. At $m=1$ the respective maxima are less than $218/1000,56/1000$; at $m=2$ they are less than $78/1000,26/1000$, by substituting $w=(\pm1+\sqrt{4m+9})/(2m+4)$. For $m\ge2$ use $g_m^\pm\le 2^{2-m}g_2^\pm$. Summing the variations and writing $E=19/50>e$ yields $$\tfrac12\operatorname{Var}(k_e-k_0)\le
 2E\,\tfrac{274}{1000}
 +4\,\tfrac{104}{1000}\big[(1-E/2)^{-2}-1-E\big]<\tfrac{27}{100}.$$ Since $k_e(0)=k_0(0)$, we have proved $$A(s)-\tfrac{27}{100}-\tfrac{9c}{8}<ct^2F'(t)
 < A(s)+\tfrac{27}{100}+\tfrac c8 <1-c .$$ The last bound uses $A(s)<1/2$ and $c\le1/7$. Thus $F(t)+D/t$ decreases, as do the right sums.

If $cn(n+1)\le1$, each term $t/(j^2-ctj+ct^2)$ for $j\le n$ is no smaller at $n+1$ than at $n$: the numerator of the difference is $j^2-cn(n+1)\ge0$. The additional $(n+1)$st term is positive. If instead $cn(n+1)>1$, then $n\ge3$ and every $t\in[n,n+1]$ satisfies $te>\sqrt{n/(n+1)}\ge\sqrt3/2$. Consequently $\pi s>2.7$ and $\sinh(\pi s)/(\pi s)>2.7$ by its first four positive terms. In particular $$A(s)>\tfrac12(1-(10/27)^2)>\tfrac{27}{100}+\tfrac9{56}.$$ Now $F'(t)>0$ on this interval. Both cases give strict increase of the left sums.

# AI Usage

OpenAI Dot developed the two-grid kernel test, the interpolation by two half-lattice sums, and the explicit variation and polynomial estimates, and drafted the note.

# AI Reviewers

A separate OpenAI Dot reasoning pass checked the exact conjecture, the signed tent integral, the differentiated Cauchy sum, the variation bounds and the split into grid regimes. No human or proof-assistant verification is asserted.





Bouthat, Ludovick. 2024. “On the Monotonicity of Left and Right Riemann Sums.” *Sampling Theory, Signal Processing, and Data Analysis* 22. <https://doi.org/10.1007/s43670-024-00088-8>.





National Institute of Standards and Technology. n.d. “NIST Digital Library of Mathematical Functions, Section 4.36: Infinite Products and Partial Fractions.” <https://dlmf.nist.gov/4.36>.





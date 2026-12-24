# The questions

Bennett’s factorization theory (Bennett 1996) proves qualitative equivalence of the two sums. Leindler (Leindler 1997, 336–37) asks for direct proofs of the reverse inequalities (1.3) and (1.4) without assumptions on the monotonicity or smoothness of the sequence. We retain the full weighted setting. Put $1/s=1/p+1/q$, $r=p/s>1$, $a=r-1$, $y_n=|x_n|^s$, $A_n=\sum_{j\le n}w_j>0$, with $w_j\ge0$, and $$S_n=\sum_{j\le n}y_j,\qquad t_n=\sum_{j\ge n}y_j/A_j,\qquad u_n=S_n/A_n .$$ The two sums are $$\sigma_1=\sum_n w_nt_n^{1+a},\qquad \sigma_2=\sum_n y_nu_n^a .$$ The original normalization $w_1>1$ is immaterial, because scaling all weights scales both sums by the same factor.

**Theorem 1**. *For $a\ge1$ the sharp reverse bound is $$\sigma_1\le (1+a)a^a\sigma_2 .$$ For $0<a<1$, set $$b(z)=\frac{1-z^a}{1-z},\quad c(z)=1+zb(z),\quad
 K(a)=\max_{0\le z\le1}\frac{b(z)^{-a}}{c(z)} ,$$ with continuous endpoint values. Then $\sigma_2\le K(a)\sigma_1$, with sharp constant $K(a)>1$. Its unique maximizer is interior.*

# Reduction by summation by parts

First take finite-support $y$ and discard zero terms. By summation by parts, with $B=\sum_n y_nt_n^a$, $$B=\sum_n S_n(t_n^a-t_{n+1}^a),\qquad
 \sigma_1=\sum_n A_n(t_n^{1+a}-t_{n+1}^{1+a}).$$ The second identity gives $B\le\sigma_1\le(1+a)B$ using $A_n(t_n-t_{n+1})=y_n$. For $a\ge1$ convexity and Hölder give $$B\le a\sum_n y_nu_nt_n^{a-1}
 \le a\sigma_2^{1/a}B^{(a-1)/a}.$$ Rearrangement proves the first bound (including $a=1$). For $0<a<1$, set $z_n=t_{n+1}/t_n$, $W_n=y_nt_n^a$ and $v_n=u_n/t_n$ where $W_n>0$. The same identities yield $$B=\sum_n W_n=\sum_n W_nv_nb(z_n),\quad
 \sigma_1=\sum_n W_nc(z_n),\quad \sigma_2=\sum_n W_nv_n^a.$$ Writing $\mathbb E_W$ for the probability weights $W_n/B$, Hölder implies $$\frac{\sigma_2}{B}\le\left(\mathbb E_W b(z)^{-a/(1-a)}\right)^{1-a}.$$ It remains to prove concavity of $d(z)=b(z)^{-a/(1-a)}$ as a function of the strictly increasing scalar $c(z)$.

# A moment inequality and concavity

Let $k=a/(1-a)$ and $v=-b'/b$. Using $$b(z)=a\int_0^1 (z+(1-z)t)^{a-1}\,dt$$ as a normalization, use the probability density proportional to $(z+(1-z)t)^{a-1}$ and set $R=(1-t)/(z+(1-z)t)$. Differentiation under the integral gives $$v=(1-a)\mathbb ER,\qquad
 -v'=(1-a)(\mathbb ER^2+(1-a)\operatorname{Var}R).$$ Since $d'=kv d$ and $c'=b(1-zv)>0$, differentiating $\log(d'/c')$ shows that strict concavity follows from $$\frac{\operatorname{Var}R}{(\mathbb ER)^2}>
 \frac{1-a}{2-a}(1-z\mathbb ER).$$ For $0<z<1$, the variable $Y=zR$ has density proportional to $[z+(1-z)Y]^{-1-a}$ on $[0,1]$. This density is convex and decreasing. Any smooth convex decreasing probability density on $[0,1]$ is a mixture of the uniform density and triangular densities $2(t-y)_+/t^2$, $0<t\le1$: integrate its second derivative, using its value and derivative at 1, to obtain nonnegative weights. The triangular component has mean $t/3$ and second moment $t^2/6$. The uniform component has mean $1/2$ and second moment $1/3$. Consequently, for mean $m\le1/2$ the second moment is at least the convex function $$L(m)=\begin{cases}
 \frac32m^2,&0\le m\le1/3,\\
 m-1/6,&1/3\le m\le1/2 .
 \end{cases}$$ Moreover $L(m)\ge(3m^2-m^3)/2$: on the second interval the difference is concave and positive at its endpoints. Hence $\operatorname{Var}Y/m^2\ge (1-m)/2>(1-a)(1-m)/(2-a)$, proving strict concavity for $z\in(0,1)$, which extends by continuity to the endpoints.

Jensen’s inequality now gives $\mathbb E_W d(z)\le d(z_*)$ with $c(z_*)=\mathbb E_W c(z)=\sigma_1/B$. Thus $\sigma_2/\sigma_1\le b(z_*)^{-a}/c(z_*)\le K(a)$.

For the optimizer, near zero the ratio is $1+az^a+o(z^a)>1$. Its derivative with respect to $c$ has the sign of $H=(1-a)c d_c'-d$. We have $H'=(1-a)c d_c''-a d_c'<0$, and $H\to+\infty$ as $z\downarrow0$. At $z=1$, $b=a$, $v=(1-a)/2$, $c'=a(1+a)/2$, hence $d_c'/d=1/(1+a)$ and $H/d=-a<0$. This proves uniqueness.

# Sharpness

For any $z\in(0,1)$ take $A_n=z^{-(1+a)n}$, $t_n=z^n$ for $1\le n\le N$, $t_{N+1}=0$ and $y_n=A_n(t_n-t_{n+1})$. Extend the weights and set $y_n=0$ for $n>N$. Then $W_n=1-z$ except at the last index, where $W_N=1$. For all nonterminal indices $v_n\to(1-z)/(1-z^a)=1/b(z)$ by the finite geometric sum. Thus as $N\to\infty$, $\sigma_1/\sigma_2\to c(z)b(z)^a$. Taking $z\uparrow1$ proves sharpness for $a\ge1$; taking the maximizing $z$ proves the other bound. Rescale the weights if necessary. Passing from finite to infinite sums by monotone truncation proves the claims for arbitrary sequences.

# Scope and prior work

Bennett’s qualitative equivalence and known forward directions are prior. Leindler’s 1997 theorem adds restrictions to the reverses. His 1998 and 1999 factorization papers treat other families of sums; no exact later sharp-constant formula was located in the accessible literature. Some later sources were unavailable. The result is a direct sharp-constant proof of the two unrestricted reverse bounds, not a new assertion of the prior qualitative equivalence.

# AI Usage

OpenAI Dot derived the Abel–Hölder proof, the density-mixture concavity and sharp geometric examples, and checked the primary problem and related literature.

# AI Reviewers

An independent OpenAI reviewer verified the original formulas, concavity computation, strict endpoint derivatives and sharpness construction. No formal verification is claimed.

## References

Bennett, Grahame. 1996. *Factorizing the Classical Inequalities*. Vol. 120. Memoirs of the American Mathematical Society 576. American Mathematical Society.

Leindler, L. 1997. “Notes to g. Bennett’s Problems.” *Journal of Inequalities and Applications* 1: 335–43. <https://doi.org/10.1155/S1025583497000234>.


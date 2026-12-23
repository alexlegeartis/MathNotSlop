# Question and answer

Let $0<a<b$, let $x_i\in[a,b]$, and let $p_i>0$ with $\sum_i p_i=1$. Write $$G=\prod_i x_i^{p_i},\qquad H=\left(\sum_i p_i/x_i\right)^{-1}.$$ Simić and Bin-Mohsin (Simić and Bin-Mohsin 2021, sec. 3, after Remark 1) ask:

> *Find the exact upper global bound for $\mathcal G(\mathbf p,x)-\mathcal H(\mathbf p,x)$.*

The bound must hold independently of the weights and data, fixing only $a,b$.



**Theorem 1**. *Set $R=b/a$, $C=(R-1)/\log R$ and $$u=-2C W_0\left(-\frac{e^{-1/(2C)}}{2\sqrt C}\right),$$ where $W_0$ is the principal real Lambert function. Then $1<u<C$, and the exact bound is $$\boxed{0\le G-H\le b\frac{C-u}{u^2}.}$$ Equality at the upper bound holds precisely for data supported on $\{a,b\}$, with total weight $(u-1)/(R-1)$ at $a$. Equality at zero holds precisely for constant data.*



#### Proof.

Regard the weighted data as a random variable $X$. Fix the mean of $Y=\log X$, write $p=(\log b-\mathbb EY)/\log(b/a)$, and apply the chord bound for the strictly convex function $e^{-y}$ on $[\log a,\log b]$. Then $$G=b e^{-p\log R},\qquad H\ge\frac{b}{1+p(R-1)},$$ with equality in the latter only for the endpoint law. Every $p\in[0,1]$ is achievable. It remains to maximize the difference of these two functions of $p$.

Put $d=R-1,\ L=\log R,\ z=1+dp$, so $C=d/L>1$. The derivative of the difference divided by $b$ is $d/z^2-Le^{-pL}$, whose sign is positive precisely when $$Q(z)=z^2 e^{-(z-1)/C}<C.$$ The function $Q$ increases strictly up to $2C$, then decreases strictly. We have $Q(1)=1<C$, $Q(C)>C$ since $\log C-1+1/C>0$, and $Q(R)=R>C$ since $\log R>1-1/R$ gives $C<R$. Therefore there is exactly one crossing of $C$ in $[1,R]$, at $u\in(1,C)$, and the derivative changes from positive to negative there. The equation $Q(u)=C$ gives the displayed $W_0$ expression because $u/(2C)<1/2$, and also $e^{-pL}=C/u^2$. The maximal difference is consequently $b(C-u)/u^2$. Strictness of the chord bound and of the scalar maximum gives the asserted equality conditions. The lower bound and equality are the usual geometric–harmonic inequality. $\square$

# All finite-order power means

For $t\in\mathbb R$, write $M_t=(\mathbb EX^t)^{1/t}$ when $t\ne0$, and $M_0=e^{\mathbb E\log X}$. Define the endpoint means $$B_t(p)=(pa^t+(1-p)b^t)^{1/t},\quad
 B_0(p)=a^p b^{1-p}.$$



**Theorem 2**. *For every pair of finite real orders $r>s$, the sharp upper bound of $M_r-M_s$ is $B_r(p_*)-B_s(p_*)$, where $p_*\in(0,1)$ is the unique solution of $D_r(p_*)=D_s(p_*)$ and $$D_t(p)=\begin{cases}
 \dfrac{b^t-a^t}{t}\,(pa^t+(1-p)b^t)^{1/t-1},&t\ne0,\\[4pt]
 \log(b/a)B_0(p),&t=0.
 \end{cases}$$ The extremizers again consist precisely of the endpoint laws with weight $p_*$ at $a$.*



#### Proof.

Hold $M_s$ fixed. When $s\ne0$, apply the chord bound to $Y=X^s$. If $r>0$, $y^{r/s}$ is strictly convex, and its expectation is maximized at the endpoints. If $s<r<0$, the function is strictly concave, its expectation is minimized at the endpoints, and raising to $1/r<0$ maximizes $M_r$. When $r=0>s$, use the strictly convex function $(\log y)/s$; when $s=0<r$, use $Y=\log X$ and $e^{ry}$. In every case the maximum is attained only by endpoint distributions, and such a distribution preserves $M_s$.

For endpoint means $B_t'=-D_t$. Directly, $$D_t(0)=b\int_{a/b}^1 z^{t-1}\,dz,\qquad
 D_t(1)=a\int_1^{b/a} z^{t-1}\,dz.$$ The first decreases strictly with $t$, and the second increases strictly. Hence $F(p)=\log(D_r(p)/D_s(p))$ has opposite strict signs at 0 and 1. For $t\ne0$, $$(\log D_t)'=\frac{(t-1)(b^t-a^t)/t}{pa^t+(1-p)b^t},$$ and the derivative for $t=0$ is the constant $-\log(b/a)$. Thus $F'$ has a positive denominator and affine numerator, and can change sign at most once. It is not identically zero by the endpoint signs. Consequently $F$ has exactly one zero in $(0,1)$, crossing from negative to positive, and $B_r-B_s$ has its unique maximum there. $\square$

# Related Work

The endpoint reduction is the classical chord argument used in (Simić and Bin-Mohsin 2021, Theorem 1); that paper gives exact arithmetic–power differences and general power-mean ratios, while explicitly leaving the geometric–harmonic difference open. The related work of Simić and Todorčević (Simić and Todorčević 2021) studies differences of quasi-arithmetic means from the arithmetic mean. A conference version also poses the geometric–harmonic gap question (Simić 2021). This note determines the missing difference by an exact scalar optimization, and establishes uniqueness for all finite power-mean pairs. No absolute novelty claim is made beyond the checked literature and public problem collections.

# AI Usage

OpenAI Dot’s independent mathematics research agent developed the scalar optimization, Lambert $W$ evaluation, general power-mean extension and source checks.

# AI Reviewers

A separate OpenAI Dot agent reviewed the endpoint reduction, uniqueness and equality arguments, branch selection for the Lambert function and exact original question. No formal verification is claimed.





Simić, Slavko. 2021. “Global Bounds for the Generalized Jensen Functional with Applications (Joint Work with Vesna Todorčević).” 19th International Conference on Functional Equations and Inequalities, Book of Abstracts, p. 50. <https://icfei.uken.krakow.pl/19ICFEI/files/book19.pdf#page=50>.





Simić, Slavko, and Bandar Bin-Mohsin. 2021. “Global Bounds for the Generalized Jensen Functional with Applications.” *Symmetry* 13 (11): 2105. <https://doi.org/10.3390/sym13112105>.





Simić, Slavko, and Vesna Todorčević. 2021. “Jensen Functional, Quasi-Arithmetic Mean and Sharp Converses of hölder’s Inequalities.” *Mathematics* 9: 3104. <https://doi.org/10.3390/math9233104>.





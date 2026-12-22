# A Wilf equivalence for triples of inversion-sequence patterns (2023)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

An inversion sequence of length $n$ is a word $e_1\cdots e_n$ with $0\le e_i<i$. It avoids a pattern when no subsequence is order-isomorphic to that pattern, with strict inequalities and equalities both preserved. Two sets of patterns are $\mathbf I$-Wilf-equivalent if their avoiding sequences have the same count in every length. Callan, Jelı́nek and Mansour (Callan, Jelínek, and Mansour 2023, Conjecture 1.2(1)) ask for

> $$\{101,102,110\}\stackrel{\mathbf I}{\sim}\{021,100,101\}.$$ *[Callan, Jelı́nek and Mansour, Conjecture 1.2(1) (2023)](https://doi.org/10.37236/11603).*

## Related Work

The right-hand class was already enumerated by Callan and Mansour (Callan and Mansour 2023). We include a short derivation for comparison. The separately numbered Conjecture 1.2(2) is not addressed here.



**Theorem 1**. *Each side of Conjecture 1.2(1) has ordinary generating function $1+z/\sqrt{1-4z}$.*



## The allowable interval

Consider $\mathbf I(101,102,110)$. A value appended to a valid prefix cannot be below its largest repeated value ($110$), and must be strictly below its least descent top ($101$ and $102$). These conditions, together with the inversion bound, are sufficient, because a new forbidden pattern must end at the appended entry. Use $0$ as the default lower bound. If a descent has occurred, its upper cap already lies below all future position bounds. Otherwise the upper endpoint grows by one after each append that creates no descent.

Mark every value in the allowable interval that has previously occurred. The lower endpoint is marked after the initial zero and each change of lower bound. Encode the interval by the lengths of its zero runs after successive markers, allowing empty runs. On choosing a value $x$, the least occupied value greater than $x$, if any, becomes the strict upper cap. Reusing an occupied $x$ additionally makes $x$ the lower bound. Previously used values outside the old allowable interval cannot strengthen either of these updates. This gives the following recurrences.

## A fixed upper cap

Let $F(P,r)$ be the completion series when the zero-run list consists of a prefix $P$ and a final run of length $r$, and the upper cap is fixed. Put $F(\varnothing)=1$ and let $F(r)$ denote the singleton-run series. Choices from the runs in $P$ contribute $F(P)-1$: each such choice caps the interval before the next marker, regardless of the final run. The marker of the final run leaves the singleton run $r$, while its $j$th zero replaces it with runs $j-1,r-j$. Thus $$F(P,r)=F(P)+zF(r)+z\sum_{j=1}^r F(P,j-1,r-j).$$ The affine form $F(P,r)=f_rF(P)+g_r$ satisfies this relation when $$\begin{aligned}
 f_r&=1+z\sum_{j=1}^r f_{r-j}f_{j-1},\\
 g_r&=z(f_r+g_r)+z\sum_{j=1}^r(f_{r-j}g_{j-1}+g_{r-j}).
\end{aligned}$$ These recurrences uniquely determine the coefficients by induction in $z$. Iterating the proposed affine form from $F(\varnothing)=1$ gives the unique solution to the original recurrence, again by induction in $z$. Writing $f(y)=\sum_{r\ge0}f_ry^r$ and $g(y)=\sum_{r\ge0}g_ry^r$ gives $$f(y)=\frac{1}{1-y}+zyf(y)^2,\qquad
 g(y)=\frac{z f(y)}{1-z/(1-y)-zy f(y)}.$$

## A growing upper endpoint

Let $U(P,r)$ be the analogous series when no descent has occurred. Choices in $P$ still contribute $F(P)-1$, since they introduce a cap. The final marker or any zero in its run creates no cap, so the endpoint grows by one: $$U(P,r)=F(P)+zU(\varnothing,r+1)+z\sum_{j=1}^rU(P,j-1,r-j+1).$$ Apply the same coefficientwise uniqueness argument to $U(P,r)=u_rF(P)+v_r$. Substitution gives $$\begin{aligned}
 u_r &= 1+z\sum_{j=1}^r u_{r-j+1}f_{j-1},\\
 v_r &= z(u_{r+1}+v_{r+1})
       +z\sum_{j=1}^r(u_{r-j+1}g_{j-1}+v_{r-j+1}).
\end{aligned}$$ With $u(y)$ and $v(y)$ the corresponding series in $y$, this is $$\begin{aligned}
 u(y)&=\frac{1/(1-y)-z f(y)}{1-z f(y)},\\
 \left(y-z-\frac{zy}{1-y}\right)v(y)
     &=z(u(y)-1-v_0)+zy(u(y)-1)g(y)-\frac{zyv_0}{1-y}.
\end{aligned}$$ After the first zero the next interval is $[0,1]$, with only $0$ marked. Hence the required series is $1+zU(\varnothing,1)=1+v_0$.

## The kernel substitution

Set $z=Y(1-Y)$ with $Y=z+O(z^2)$, so the coefficient of $v(y)$ vanishes at $y=Y$. All the substitutions are valid formally since $Y$ has zero constant term. Set $T=(1-Y)f(Y)$ and $W=YT$; then $T=1+Y^2T^2$ and $W=Y(1+W^2)$. The preceding equations give $$u(Y)-1=\frac{Y}{(1-Y)(1-W)},\qquad
 g(Y)=\frac{YT^2}{1-W}.$$ Consequently, $$v_0=(1-Y)(u(Y)-1)(1+Yg(Y))
     =\frac{(1-Y)W}{(1-W)^2}
     =\frac{Y(1-Y)}{1-2Y}
     =\frac{z}{\sqrt{1-4z}}.$$ The third equality uses $Y=W/(1+W^2)$.

## The other class

For $\mathbf I(021,100,101)$ the positive entries must weakly increase ($021$), there can be at most one zero after a positive entry ($100$), and the positive entries before and after that late zero must have strictly separated ranges ($101$). These conditions are also sufficient. Write $C=(1-Y)^{-1}$ for the Catalan series, counting the words with no late zero. In a nonempty weakly increasing prefix of length $j$ with maximum $M$, mark the gap $r=j-M$ by $y$. Its possible child gaps are $1,\ldots,r+1$. The prefix series $P(z,y)$ thus satisfies $$(1-y+zy^2)P(z,y)=zy(1-y+P(z,1)),
 \qquad
 P(z,y)=\frac{Yy}{1-Yy},$$ using $P(z,1)=C-1$. Given a prefix with a positive entry, append the late zero and continue weakly increasingly with entries above $M$. After subtracting $M+1$, the first entry can range from $0$ to $r$, and each position’s upper bound increases by one. Its continuation series is $C^{r+1}$, as is verified in the recurrence $D_r=1+z\sum_{s=1}^{r+1}D_s$ using $C=1+zC^2$. The all-zero prefixes contribute $Y/(1-Y)$ at $y=C$, and must be excluded. It follows that the series of the second class is $$C+zC\left(P(z,C)-\frac{Y}{1-Y}\right)
   = C+\frac{Y^3}{(1-2Y)(1-Y)}
   = 1+\frac{z}{1-2Y}.$$ This is the same series as for the first class.

## AI Usage

An OpenAI research agent derived the interval-marker recurrence, its affine reduction, and the formal kernel evaluation, and checked both classes by exact enumeration through length nine. The proof does not depend on the finite check.

## AI Reviewers

A separate OpenAI research agent independently checked the state recurrences, formal generating functions, and exact scope of the conjecture.

## References




Callan, David, Vít Jelínek, and Toufik Mansour. 2023. “Inversion Sequences Avoiding a Triple of Patterns of 3 Letters.” *The Electronic Journal of Combinatorics* 30 (3): P3.19. <https://doi.org/10.37236/11603>.





Callan, David, and Toufik Mansour. 2023. “Restricted Inversion Sequences and Schröder Paths.” *Quaestiones Mathematicae* 46 (11). <https://doi.org/10.2989/16073606.2022.2152399>.

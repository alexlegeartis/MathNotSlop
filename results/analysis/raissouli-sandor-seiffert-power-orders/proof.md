# Question and answer

Set $t=|x-y|/(x+y)\in(0,1)$ for unequal positive arguments, and write $A=(x+y)/2$. The normalized means are $$P/A=t/\arcsin t,\quad T/A=t/\arctan t,\quad NS/A=t/\operatorname{arsinh}t,$$ $$M_r(t)=A_r/A=\left(\frac{(1+t)^r+(1-t)^r}{2}\right)^{1/r},$$ with $M_0=\sqrt{1-t^2}$. Problem 3 of Raïssouli and Sándor (Raïssouli and Sándor 2016) proposes sharp orders for

> $\displaystyle T<(A+A_r)/2,\quad NS<(A+A_r)/2,\quad (A+A_r)/2<P.$

Their suggested orders are respectively approximately $2.695325$, $1.524164$ and $0.348218$.



**Theorem 1**. *The first proposed order is correct: $$r_T=\frac{\log 2}{\log(2\pi/(8-\pi))}.$$ The sharp order for the Neuman–Sándor comparison is instead $5/3$. Both inequalities are strict at these sharp orders. The proposed first Seiffert order is false: the actual upper threshold is strictly below $1/3$, and is attained as the smallest order among finitely many stationary solutions specified in Section 4. The strict comparison fails at this last threshold by an interior contact.*



# Second Seiffert mean

Put $y=t^2$ and $h(y)=\arctan\sqrt y/\sqrt y=\int_0^1(1+ys^2)^{-1}\,ds$, with continuous value one at zero. Write $g(y)=2/h(y)-1$. We show $g^2$ strictly convex in $y\in[0,1]$.

Under the probability density proportional to $(1+ys^2)^{-1}$ on $0<s<1$, let $X=s^2/(1+ys^2)$. Differentiating the integral gives $$\frac{hh''}{(h')^2}=2\frac{\mathbb EX^2}{(\mathbb EX)^2}.$$ The variable $Z=(1+y)X$ has density proportional to $z^{-1/2}(1-kz)^{-1/2}$ on $(0,1)$, with $k=y/(1+y)$, by substitution. This is an increasing tilt of the probability density proportional to $z^{-1/2}$. Consequently $m=\mathbb EZ\ge1/3$. Also $$\mathbb E[Z^2-6Z/5+1/5]\le0.$$ Indeed, under the untilted density the expectation is zero, and the polynomial is nonnegative below $1/5$ and nonpositive above it; compare the increasing tilt to its value at $1/5$. Thus $\mathbb EZ^2/m^2\le(6m-1)/(5m^2)\le9/5$, since the last function decreases for $m\ge1/3$. It follows that $$(g^2)''=\frac4{h^4}\bigl[(6-2h)(h')^2-(2-h)hh''\bigr]>0,$$ because $hh''/(h')^2\le18/5$ and $h\ge\pi/4>3/4$.

For $2<r<3$ the function $$F_r(y)=\bigl((1+\sqrt y)^r+(1-\sqrt y)^r\bigr)/2$$ is concave in $y$: all its binomial coefficients of powers $y^j$, $j\ge2$, are negative. The function $g(y)^r$ is strictly convex, by the preceding result. The proposed $r=r_T$ lies between two and three and is chosen precisely so that $F_r$ and $g^r$ agree at $y=0,1$. Comparing both functions to their common chord yields $F_r(y)>g(y)^r$ in the interior, which is $M_r(t)>2t/\arctan t-1$. Any smaller $r$ fails at the limit $t\uparrow1$. $\square$

# Neuman–Sándor mean

Since $NS/A=1+t^2/6+O(t^4)$ and $(1+M_r)/2=1+(r-1)t^2/4+O(t^4)$, necessity is $r\ge5/3$, as also follows from the original discussion before Question 3. This already rules out the suggested value.

For sufficiency let $y=t^2$. All even binomial coefficients beyond the constant for exponent $5/3$ are positive. Taylor’s inequality for the power $3/5$ then yields $$M_{5/3}(t)\ge(1+5y/9)^{3/5}\ge1+y/3-y^2/27.$$ Set $D(y)=1+y/6-y^2/54$. We show $t/\operatorname{arsinh}t<D(y)$ by comparing the derivatives of $t/D(t^2)$ and $\operatorname{arsinh}t$. Put $N=D-2yD'=1-y/6+y^2/18>0$. The required derivative inequality $N/D^2<1/\sqrt{1+y}$ follows since $$\begin{split}
 54^4[D^4-(1+y)N^2]
 =y^2(&2440692-1180980y+102789y^2\\
 &-23328y^3+270y^4-36y^5+y^6)>0
 \end{split}$$ on $0<y\le1$; bound each negative term below by its value at one and discard the other positive terms. Both antiderivatives vanish at zero. Hence $$NS/A < D(y)\le (1+M_{5/3}(t))/2.$$ This completes the proof at the necessary sharp order. $\square$

# First Seiffert mean

The expansion $P/A=1-t^2/6-17t^4/360+O(t^6)$ forces $r\le1/3$ for the desired lower comparison. Thus the proposed value $$r_P=\log2/\log(2\pi/(4-\pi))\approx0.348218$$ is false. In fact $M_{1/3}(t)=1-t^2/3-7t^4/81+O(t^6)$, so the coefficient of $t^4$ in $(1+M_{1/3}(t))/2-P/A$ is $13/3240>0$. Therefore even the order $1/3$ is too large.

We give an exact finite-equation specification of the true threshold. For $0<t<1$, let $s(t)\in(0,1)$ be the unique order with $$M_{s(t)}(t)=g_P(t),\qquad g_P(t)=2t/\arcsin t-1.$$ Existence follows from $(A+G)/2<P<A$; the first inequality reduces to $u<2\tan(u/2)$ for $u=\arcsin t$. Strict positivity of the order derivative of a power mean of unequal positive numbers gives analyticity of $s(t)$. Local expansion shows $s(0+)=1/3$; the endpoint power means give $s(1-)=r_P>1/3$.

For a concrete interior anchor, $s(1/2)<1/3$: indeed $g_P(1/2)=6/\pi-1<0.91022$, using $\pi>3.141$, whereas $$M_{1/3}(1/2)>(19384/20000)^3>0.9103$$ by cubing the rational lower bounds $11447/10000$ and $7937/10000$ for $(3/2)^{1/3}$ and $(1/2)^{1/3}$. Set $c=(s(1/2)+1/3)/2$. Then the exact upper threshold is the smallest $s$ among solutions of $$\boxed{
 \begin{gathered}
  0<s\le c,\quad 0<t<1,\\
  M_s(t)=g_P(t),\qquad \partial_t M_s(t)=g_P'(t).
 \end{gathered}}$$ The solution set is nonempty because $s(t)$ has an interior global minimum below $c$; it is finite because the endpoint gaps keep all such $t$ in a compact interior subinterval and the zeros of $s'(t)$ are isolated (the analytic $s(t)$ has distinct endpoint limits). At the minimum there is equality for that interior $t$. Every smaller order gives the strict comparison, and no larger order does. This specifies the threshold exactly by a finite stationary system without asserting a closed-form expression or a certified decimal approximation.

# Related Work

The original paper supplies sufficient nonsharp orders for the three means and already observes the necessary lower bound $5/3$ in the Neuman–Sándor case from the known direct power-mean bound. The present arguments establish the two sharp upper comparisons and refute the proposed first Seiffert exponent, with a precise characterization of its actual threshold. We do not claim new direct power-mean bounds, which are a distinct well-studied problem, or absolute priority beyond the literature and public problem collections checked.

# AI Usage

OpenAI Dot’s independent mathematics research agent developed the tilted-beta moment inequality and chord proof, polynomial derivative inequality for Neuman–Sándor, and analytic stationary characterization for the first Seiffert mean.

# AI Reviewers

A separate OpenAI Dot agent independently reviewed all three original conjectures, the moment comparison, polynomial coefficients, expansions and finite-root characterization. No formal verification is claimed.





Raïssouli, Mustapha, and József Sándor. 2016. “Sub-Super-Stabilizability of Certain Bivariate Means via Mean-Convexity.” *Journal of Inequalities and Applications* 2016: 273. <https://doi.org/10.1186/s13660-016-1212-z>.





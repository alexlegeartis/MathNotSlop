# The question

In (Simić 2008), Section 3, p. 85, and again in (Simić 2009), Simić asks about a parameter interval on which the shifted means $E^*_{r,s}(x,y)$ are logarithmically convex or concave for all $x,y>0$. We use the continuous extension to coinciding or zero parameters. Put $$\delta=\log(x/y),\qquad
 h(u)=\log\frac{e^u-1-u}{u^2}.$$ The quotient at zero is $1/2$. Direct substitution in the definition of the means gives $$\log E^*_{r,s}(x,y)=\log y+
 \delta\int_0^1 h'(\delta((1-t)r+ts))\,dt .$$ This follows also by writing the logarithm of the divided difference of the shift factor as $(h(\delta r)-h(\delta s))/(r-s)$.



**Theorem 1**. *There exists a unique $u_*>0$ such that $h'''(u)>0$ for $u<u_*$ and $h'''(u)<0$ for $u>u_*$. For fixed $x>y$, the shifted mean is jointly log-convex on $I^2$ exactly when $\delta I\subseteq(-\infty,u_*]$, and log-concave exactly when $\delta I\subseteq[u_*,\infty)$. For $x<y$ the two conditions are interchanged. Here $I$ is any nondegenerate interval. Consequently no nondegenerate interval works for every ordered pair $x,y>0$.*



# A single sign change

The identity $(e^u-1-u)/u^2=\int_0^1(1-t)e^{ut}dt$ shows that $h'''$ is the third centered moment of the corresponding exponentially tilted distribution. For $u\le0$ its density decreases on $[0,1]$. A decreasing density is a mixture of uniform distributions on intervals $[0,Z]$ (integrate its decreasing derivative, allowing a boundary atom). If $U$ is independent and uniform on $[0,1]$, the third centered moment of $UZ$ is $$\frac14\,\mathbb E[Z(Z-\mathbb EZ)^2]>0.$$ Strictness follows from the strictly decreasing density and the nonconstant positive mixing endpoint.

For $u>0$, put $A=e^u-1-u$. Differentiation gives $h'''(u)=N(u)/(u^3 A^3)$, where $$\begin{split}
N(u)={}&-4e^{3u}+(u^4-2u^3+12u+12)e^{2u}\\
 &+(u^5-u^4+4u^3-12u^2-24u-12)e^u\\
 &+2u^3+12u^2+12u+4 .
\end{split}$$ Write $N(u)=\sum_n b_n u^n/n!$. Direct expansion gives zero coefficients through degree eight and $b_9=336$, $b_{10}=2520$, $b_{11}=7920$, $b_{12}=-5544$. For $n\ge13$, $$\begin{split}
b_n/3^n={}&-4+(2/3)^n\big[(n)_3(n-7)/16+6n+12\big]\\
&+3^{-n}\big[(n)_5-(n)_4+4(n)_3-12(n^2+n+1)\big].
\end{split}$$ Here $(n)_k$ is the falling factorial. After dropping the negative terms in the last bracket, each positive term is decreasing in $n\ge13$: for the fourth-degree term the ratio test is equivalent to $n^2-17n+54\ge0$, and the other three inequalities follow immediately by consecutive ratios. At $n=13$ the positive upper bound is $98722176/(16\cdot3^{13})<4$. Thus all $b_n$ for $n\ge12$ are negative. Consequently $N(u)/u^{11}$ is strictly decreasing from $+\infty$ to $-\infty$ on the positive axis (differentiate the absolutely convergent power series on compact subintervals). This proves the unique zero and signs.

# Joint parameter curvature

The Hessian of the logarithm is $$\delta^3\int_0^1 h'''(\delta((1-t)r+ts))
 \begin{pmatrix}(1-t)^2&(1-t)t\\(1-t)t&t^2\end{pmatrix}dt.$$ The stated interval conditions are sufficient by this formula and necessary by the Hessian on the diagonal $r=s$ and continuity. The parameter dependence is strictly convex or concave in the corresponding open regimes. In particular $h'''(0)=1/135>0$; for small positive or negative $\delta$, the Hessian on any fixed diagonal parameter has opposite signs. This rules out either universal curvature assertion for all ordered positive arguments. When $x=y$ the mean is constant and both properties hold.

# Related work

Simić already gives a negative answer for intervals containing zero in Proposition 8 of (Simić 2008); see also (Simić 2009). The extension to all nondegenerate intervals and the exact fixed-argument threshold are the new conclusions here. Our threshold concerns fixed ordered data and the shifted, not ordinary, Stolarsky means.

# AI Usage

OpenAI Dot located the question, derived the one-zero curvature criterion and checked the coefficient sign argument.

# AI Reviewers

Independent OpenAI Dot mathematical review checked the Hessian, mixture identity and coefficient comparison. No formal proof assistant was used.





Simić, Slavko. 2008. “An Extension of Stolarsky Means.” *Novi Sad Journal of Mathematics* 38 (3): 81–89. <https://sites.dmi.uns.ac.rs/nsjom/Papers/38_3/NSJOM_38_3_081_089.pdf>.





———. 2009. “An Extension of Stolarsky Means to the Multivariable Case.” *International Journal of Mathematics and Mathematical Sciences*, 432857. <https://doi.org/10.1155/2009/432857>.





# A nonconcave generator for the reverse generalized Minkowski inequality (2026)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Paraphrase of [Matkowski (2026), Conjecture 3.4, p. 301](https://journalofconvexanalysis.com/articles/jca33018/jca33018.pdf#page=9): Does the reverse generalized Minkowski inequality on a nontrivial measure space force the increasing generator to be concave? The original definition of a nontrivial measure space permits two disjoint sets of arbitrary positive finite mass.

For a two-point measure space with atom masses $w>0$, identify each nonnegative function with a vector $x=(x_1,x_2)\in[0,\infty)^2$. Given a continuous strictly increasing bijection $g:[0,\infty)\to[0,\infty)$, define

$$
P_g(x)=g^{-1}\bigl(wg(x_1)+wg(x_2)\bigr).
$$

Since $g(0)=0$, this is exactly the source functional, including vectors with zero coordinates. Every such vector is a nonnegative integrable simple function on this space.

## Theorem

Take $w=2$ and let

$$
F(t)=1+t+\eta(t-1)_+,\qquad
 g(t)=\log F(t),\qquad \eta=\tfrac1{10},
 \qquad t\ge0,
$$

where $u_+=\max(u,0)$. Then $g$ is a continuous strictly increasing bijection with $g(0)=0$, and $g$ is not concave. Nevertheless

$$
P_g(x+y)\ge P_g(x)+P_g(y)
 \qquad(x,y\in[0,\infty)^2).
$$

The inequality is strict if both vectors are nonzero.

## Proof

The continuity, strict increase and unboundedness of $g$ prove bijectivity. The one-sided derivatives of $g$ at $1$ are $1/2$ and $(1+\eta)/2$, respectively; the upward jump proves nonconcavity.

The key is that raising a product to the power two creates a positive cross term. This term compensates for the possible violation of concavity introduced by the small perturbation of $F$.

Let $R(t)=(t-1)_+$. The function $R$ is convex, nonnegative, nondecreasing, $1$-Lipschitz and vanishes on $[0,1]$. Consequently for $p,q\ge0$,

$$
0\le R(p+q)-R(p)-R(q)\le\min(p,q).
 \qquad (1)
$$

For the lower bound apply convexity to $p$ and $q$ as fractions of $p+q$ and use $R(0)=0$. For the upper bound, $R(p+q)-R(p)\le q$ and $R(q)\ge0$; exchange $p$ and $q$ for the other bound. The difference in (1) is zero if $p+q\le1$. In terms of $F$, this gives

$$
F(p)+F(q)-1\le F(p+q)\le
 F(p)+F(q)-1+\eta\min(p,q),
 \qquad (2)
$$

where the upper bound needs no additional term when $p+q\le1$.

For arbitrary nonnegative vectors $x,y$ define

$$
A_i=F(x_i)-1,\quad B_i=F(y_i)-1\quad(i=1,2),
$$

$$
a=(1+A_1)(1+A_2),\quad b=(1+B_1)(1+B_2),
 \qquad U=a^2,\quad V=b^2.
$$

Let $r=P_g(x)$ and $s=P_g(y)$. By $g=\log F$ and $w=2$, $F(r)=U$ and $F(s)=V$. The lower bound in (2) and nonnegativity of the $A_i,B_i$ imply

$$
\begin{aligned}
 F(P_g(x+y))
 &=F(x_1+y_1)^2 F(x_2+y_2)^2\\
 &\ge\bigl[(1+A_1+B_1)(1+A_2+B_2)\bigr]^2\\
 &=\bigl[a+b-1+A_1B_2+A_2B_1\bigr]^2\\
 &\ge (a+b-1)^2\\
 &=U+V-1+2(a-1)(b-1).
 \end{aligned}
$$

On the other hand, the upper bound in (2) gives

$$
F(r+s)\le U+V-1+\eta\min(r,s).
$$

If one vector is zero the desired inequality is equality. Hence suppose both vectors are nonzero, so $a,b>1$ and $r,s>0$. If $r+s\le1$, the additional term in the upper bound is zero, whereas $2(a-1)(b-1)>0$ proves the strict inequality.

If $r+s>1$, then $\max(r,s)>1/2$. As $F(t)\ge1+t$, we have $\max(a,b)>\sqrt{3/2}>6/5$. By symmetry suppose $a\ge b$. Then

$$
\begin{aligned}
 2(a-1)(b-1)
 &=\frac{2(a-1)}{b+1}(V-1)\\
 &\ge\frac{2(a-1)}{a+1}(V-1)
 >\frac2{11}\min(U-1,V-1)\\
 &\ge\frac2{11}\min(r,s).
 \end{aligned}
$$

Since $2/11>\eta$, this gives $F(P_g(x+y))>F(r+s)$ in the remaining case. Strict increase of $F$ proves the result. $\square$

## A smooth counterexample {#a-smooth-counterexample .unnumbered}

The derivative jump is not essential. Choose $\delta=1/100$ and a smooth nonincreasing function $p:[0,\infty)\to[0,1]$ which equals one on $[0,1]$ and zero on $[1+\delta,\infty)$. Put

$$
H(t)=\int_0^t p(v)\,dv,\qquad R_\delta(t)=t-H(t).
$$

Here $R_\delta$ is convex, nondecreasing, $1$-Lipschitz and vanishes on $[0,1]$, so it satisfies (1). Define $F_\delta(t)=1+t+\eta R_\delta(t)$ and $g_\delta=\log F_\delta$. The preceding proof applies verbatim because its only use of $R$ was (1) and the vanishing for $p+q\le1$ of that addition difference. The generator is smooth and increasing, but it is not concave: $g_\delta'(1)=1/2$, while $R_\delta(1+\delta)\le\delta$ gives

$$
g_\delta'(1+\delta)\ge
 \frac{1+\eta}{2+(1+\eta)\delta}>\frac12.
$$

The same strictly superadditive functional property therefore holds for this smooth nonconcave generator.

## Related Work

Generalized Minkowski inequalities and their converses have a long history, including Matkowski ([Matkowski (1990)](https://doi.org/10.1090/S0002-9939-1990-1009994-0); [Matkowski (2014)](https://doi.org/10.7494/OpMath.2014.34.3.523)). In particular the normalized-measure cases in ([Matkowski (1990)](https://doi.org/10.1090/S0002-9939-1990-1009994-0)) and ([Matkowski (2014)](https://doi.org/10.7494/OpMath.2014.34.3.523)) involve additional structural hypotheses. Matkowski ([Matkowski (2004)](https://doi.org/10.1016/S0019-3577(04)90006-7); [Matkowski (2008)](https://doi.org/10.1016/j.jmaa.2008.07.044)) also studies the reversed inequality and obtains characterizations under measure-space conditions involving masses less than and greater than one. Nonpower examples outside these mixed-measure conditions were already noted, e.g. in ([Matkowski (2008)](https://doi.org/10.1016/j.jmaa.2008.07.044)). Those results do not assert that a nonconcave generator satisfies the reverse inequality. The source itself observes generator monotonicity in Remark 3.1 and imposes a condition on two disjoint masses in Theorem 3.3; our example does not satisfy that latter hypothesis, as every positive measurable mass is at least two. The counterexample answers the unrestricted Conjecture 3.4 and does not contradict the restricted Theorem 3.3.

## AI Usage

OpenAI Dot constructed the perturbed logarithmic generator and proved the reverse triangle inequality by bounding its addition difference with the cross term of a squared product.

## AI Reviewers

An independent OpenAI Dot mathematical research agent checked the complete proof, the precise source conjecture and measure-space assumptions, the prior generalized Minkowski results, and scoped priority. The final revised proof received a second version-specific check after archive-access recovery; no human or formal verification is claimed.

# Original question

A hard-core process on $\mathbb Z$ marks vertices $0$ or $1$, with no adjacent $1$’s. A process is $k$-dependent if the restrictions to any two sets at distance greater than $k$ are independent. In Open Problems (iii), Holroyd and Liggett ask for the largest possible one-site marginal of a stationary $k$-dependent hard-core process. They ask in particular:

> Is it $1/3$ when $k=2$? *Holroyd and Liggett, [May 2014 preprint](https://arxiv.org/pdf/1403.2448v3#page=38) and [2016 journal formulation](https://arxiv.org/pdf/1403.2448#page=39), Open Problems (iii) (Holroyd and Liggett 2016).*



**Theorem 1**. *There is a stationary two-dependent hard-core process on $\mathbb Z$ whose one-site marginal is $7/20$.*



# A renewal process

Prescribe renewal masses $u_0=1,\ u_1=0,\ u_2=9/20$, and $u_j=7/20$ for $j\ge3$. The renewal identity gives the proposed gap generating function $$F(z)=1-\frac{1}{1+(9/20)z^2+(7/20)z^3/(1-z)}
     =\frac{z^2(9-2z)}{20-20z+9z^2-2z^3}.$$ It remains to show that this really is a probability generating function. Write $t=z/2$ and decompose: $$F(2t)=t^2\left(\frac{5}{4(1-t)}
          +\frac{11/20+t}{1-t+(4/5)t^2}\right).$$ Let $a_m=[t^m](1-t+(4/5)t^2)^{-1}$, with $a_{-1}=0$. The bracket coefficient is $5/4+(11/20)a_m+a_{m-1}$. The recurrence gives $a_0=1,\ a_1=1,\ a_2=1/5,\ a_3=-3/5,\ a_4=-19/25$; the first five bracket coefficients are positive. For the rest, the recurrence roots have modulus $\rho=2/\sqrt5$ and argument $\theta$ with $\sin\theta=\sqrt{11}/4$. Thus $a_m=\rho^m\sin((m+1)\theta)/\sin\theta$. For $m\ge5$, $$\left|(11/20)a_m+a_{m-1}\right|
 \le \frac4{\sqrt{11}}\rho^{m-1}(1+11\rho/20)
 < \frac{299}{250}<\frac54.$$ Here we used $4/\sqrt{11}<5/4$, $\rho<9/10$, and $\rho^4=16/25$. All gap coefficients on $2,3,\ldots$ are therefore positive. The radius of convergence exceeds one, $F(1)=1$ and $F'(1)=20/7$, so the gap law has mean $20/7$.

Use its equilibrium renewal process on $\mathbb Z$: choose the gap about the origin from the size-biased gap law, put the origin uniformly at one of its positions from its left endpoint up to but not including its right endpoint, and continue with independent ordinary gaps in each direction. The joint probability of gap length $g$ and any particular position inside it is $\mathbb P(G=g)/\mathbb E G$. Shifting the origin one step preserves these probabilities: an interior position simply advances; at a crossing the old gap becomes an ordinary gap and an independent ordinary gap becomes the new gap at offset zero. Thus the process is stationary. Conditional on an occupied origin, the gaps are ordinary, and the density is $1/\mathbb E G=7/20$. Since gaps are at least two, the process is hard-core.

For any ordered sites $x_1<\cdots<x_s$, the probability that all are occupied is $$\frac7{20}\prod_{j=2}^s u_{x_j-x_{j-1}} .$$ This follows by regeneration at the specified occupied sites. The expression factors over maximal clusters separated by gaps larger than two, since $u_j=7/20$ whenever $j\ge3$. If two finite index sets are at distance greater than two, each such cluster in their union belongs to one set, even if the sets interlace. Hence all-occupied probabilities factor for every pair of subsets of the two sets. Inclusion–exclusion yields independence of the full restrictions, and finite cylinders extend it to infinite sets. This proves two-dependence.

# Related work and scope

Local minima of i.i.d. continuous marks give the familiar two-dependent density $1/3$. In fact no hard-core three-block factor of i.i.d. marks has greater density. If $f(a,b,c)$ is its indicator, hard-core implies that, for almost every overlap $(b,c)$, one of the expectations of $f(a,b,c)$ over $a$ and $f(b,c,d)$ over $d$ is zero. Consequently $f(a,b,c)$ and $f(b,c,a)$ cannot both be one, even with $a$ reused. For three i.i.d. marks the three cyclic triples therefore give at most one occupied site. The renewal example escapes this local restriction. It refutes the proposed value but does not determine the maximum or the critical law.

# AI Usage

OpenAI Dot found the prescribed renewal masses, inverted their generating function, and proved coefficient positivity and setwise two-dependence. No formal proof checker was used.

# AI Reviewers

An independent OpenAI review checked the exact original wording, coefficient bounds, stationary renewal construction, independence for interlaced sets, and the three-block-factor comparison.





Holroyd, Alexander E., and Thomas M. Liggett. 2016. “Finitely Dependent Coloring.” *Forum of Mathematics, Pi* 4: e9. <https://doi.org/10.1017/fmp.2016.7>.





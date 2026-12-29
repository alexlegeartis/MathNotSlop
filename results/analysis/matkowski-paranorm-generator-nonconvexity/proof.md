# A nonconvex generator for a generalized Minkowski inequality (2026)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Paraphrase of [Matkowski (2026), Conjecture 2.4, p. 299](https://journalofconvexanalysis.com/articles/jca33018/jca33018.pdf#page=7): Does subadditivity of the generalized Minkowski functional force its increasing generator to be convex on every nontrivial measure space? The preceding paragraph explicitly motivates the conjecture by the case of an increasing generator with finite asymptotic slope.

Throughout, a function on a two-point measure space is identified with a vector $x=(x_1,x_2)$. Give each point mass $w>0$. For a continuous strictly increasing bijection $f:[0,\infty)\to[0,\infty)$, write $q=f^{-1}$ and define

$$
P_f(x)=q\bigl(wf(x_1)+wf(x_2)\bigr),\qquad x\in[0,\infty)^2.
$$

Every such vector is an integrable nonnegative simple function on this space. Since $f(0)=0$, this formula is exactly the functional of the original question, also on vectors with a zero coordinate.

## Theorem

Take $w=1/4$ and let

$$
f(x)=\frac{x^2}{1+x}+\varepsilon(1-|x-2|)_+,\qquad
 \varepsilon=\frac1{100000},\quad x\ge0,
$$

where $r_+=\max(r,0)$. Then $f$ is a strictly increasing continuous bijection with $f(0)=0$, is not convex, and satisfies $\lim_{x\to\infty}f(x)/x=1$. Nevertheless $P_f(x+y)\le P_f(x)+P_f(y)$ for every $x,y\in[0,\infty)^2$, strictly if both vectors are nonzero.

## Proof

Put $f_0(x)=x^2/(1+x)$, $h(x)=(1-|x-2|)_+$, and $q_0=f_0^{-1}$. The function $h$ is nonnegative, bounded by one, and $1$-Lipschitz, with support in $[1,3]$. Since $f_0'(x)=1-(1+x)^{-2}\ge3/4$ for $x\ge1$, the perturbation preserves strict increase. Continuity, $f(0)=0$ and divergence to infinity give bijectivity. The one-sided derivatives of $f$ at $2$ have a downward jump of $2\varepsilon$, proving nonconvexity. Its asymptotic slope is one.

For any generator $g$ of the above type define its addition deficit in the transformed coordinates by

$$
D_g(s,t)=g(g^{-1}(s)+g^{-1}(t))-s-t,\qquad s,t\ge0.
$$

Given vectors $x,y$, set $s_i=g(x_i)$, $t_i=g(y_i)$ for $i=1,2$ and $S=w(s_1+s_2)$, $T=w(t_1+t_2)$. Applying the increasing map $g$ to both sides of the desired triangle inequality shows that it is equivalent to

$$
w[D_g(s_1,t_1)+D_g(s_2,t_2)]\le D_g(S,T).
 \qquad (1)
$$

If either vector is zero, equality is immediate; otherwise $S,T>0$.

We first record a strict scaling estimate for $f_0$. With $a=q_0(s)$ and $b=q_0(t)$, direct expansion gives

$$
\begin{aligned}
 D_{f_0}(s,t)&=\frac{ab(2+a+b)}{(1+a)(1+b)(1+a+b)}\\
 &=\sqrt{st}\,\frac{2+a+b}{(1+a+b)\sqrt{(1+a)(1+b)}}.
 \qquad (2)
\end{aligned}
$$

The joint concavity of the addition map for this exact $f_0$ is known: it appears in the source Example 2.3 and Matkowski's earlier curvature criterion, Theorem 3(2) in ([Matkowski (1990)](https://doi.org/10.1090/S0002-9939-1990-1009994-0)) and Remark 5.6 in ([Matkowski (2014)](https://doi.org/10.7494/OpMath.2014.34.3.523)). We recall a direct verification. For a smooth increasing strictly convex generator $g$ with $g',g''>0$, set $R(v)=g'(v)/g''(v)$. At $s=g(a)$, $t=g(b)$, the Hessian of $g(g^{-1}(s)+g^{-1}(t))$, after congruence by $\operatorname{diag}(g'(a),g'(b))$, has quadratic form

$$
g''(a+b)(u+v)^2-g'(a+b)
 \left(\frac{u^2}{R(a)}+\frac{v^2}{R(b)}\right).
$$

Cauchy--Schwarz bounds $(u+v)^2$ by $(R(a)+R(b))(u^2/R(a)+v^2/R(b))$. Hence superadditivity of $R$ implies concavity. For $f_0$ one has $R(a)=a(a+1)(a+2)/2$, which is superadditive since $R(a)/a$ is increasing. Subtracting $s+t$ and using continuity at the boundary gives concavity of $D_{f_0}$ on the closed quadrant.

Because $f_0(\sqrt2\,a)\le2f_0(a)$, we have $q_0(2s)\ge\sqrt2\,q_0(s)$. In the second line of (2), all factors other than $\sqrt{st}$ decrease when either $a$ or $b$ increases. In particular

$$
D_{f_0}(2s,2t)<2D_{f_0}(s,t)\quad(s,t>0).
$$

Moreover, if $\max(s,t)\ge1/24$, then $\max(a,b)>1/5$, because $f_0(1/5)=1/30<1/24$. Using $\sqrt2>7/5$ in one of the denominator factors in (2), we obtain the quantitative estimate

$$
D_{f_0}(2s,2t)\le 2\sqrt{15/16}\,D_{f_0}(s,t).
 \qquad (3)
$$

Indeed, for $a\ge1/5$, the squared ratio of that factor is at most $(1+a)/(1+\sqrt2\,a)\le(6/5)/(32/25)=15/16$; the argument for large $b$ is identical. If either argument is zero, both deficits vanish, so the nonstrict estimate remains true.

Next we bound the effect of the perturbation. For $a,b\ge0$ the difference $h(a+b)-h(a)-h(b)$ has absolute value at most $3\min(a,b,1)$, by the Lipschitz bound and boundedness of $h$. This difference is zero if $a+b\le1$. If $a+b>1$, then $\max(a,b)>1/2$, and the first line of (2) implies

$$
f_0(a+b)-f_0(a)-f_0(b)
 \ge \tfrac16\min(a,b,1).
$$

Here the factors $a/(1+a)$, $b/(1+b)$ and $1+1/(1+a+b)$ give the bound directly. Consequently, at unchanged physical arguments $a,b$, the addition difference for $f$ lies between $1-18\varepsilon$ and $1+18\varepsilon$ times that for $f_0$.

We must also account for the change in inverse arguments. Since $f_0\le f\le(1+2\varepsilon)f_0$, put $d=1-2\varepsilon$; monotonicity of the inverses and convexity of $f_0$ with $f_0(0)=0$ give

$$
d q_0(s)\le f^{-1}(s)\le q_0(s)\qquad(s\ge0).
$$

In fact $q_0(cs)\ge c q_0(s)$ for $0\le c\le1$, and $(1+2\varepsilon)^{-1}\ge d$. When each positive argument changes within a factor in $[d,d^{-1}]$, each of the three factors

$$
\frac a{1+a},\qquad \frac b{1+b},\qquad
 1+\frac1{1+a+b}
$$

changes within the same factor interval. The first two comparisons follow by dividing the respective fractions, and for the last both summands satisfy that comparison. Thus the product in (2) changes within factors $d^3,d^{-3}$. Combining this with the bound at unchanged arguments and using Bernoulli's inequality yields

$$
\frac{99}{100} D_{f_0}(s,t)\le D_f(s,t)\le
 \frac{101}{100}D_{f_0}(s,t)
 \qquad (4)
$$

for all $s,t\ge0$, since $(1-18\varepsilon)d^3\ge1-24\varepsilon>99/100$ and $(1+18\varepsilon)d^{-3}\le(1+18\varepsilon)/(1-6\varepsilon)<101/100$. If $\max(s,t)\le1/6$, both inverse arguments are at most $1/2$ and are unchanged by the perturbation. Their sum is at most $1$, so $D_f(s,t)=D_{f_0}(s,t)$ in this region.

For $w=1/4$, the concavity established above gives

$$
w[D_{f_0}(s_1,t_1)+D_{f_0}(s_2,t_2)]
 \le \tfrac12 D_{f_0}(2S,2T).
$$

If all three deficits in (1) are unchanged, the strict scaling inequality proves (1). Otherwise at least one of the pairs has maximum greater than $1/6$, implying $\max(S,T)>1/24$. By (3) and (4), the left-hand side of (1) is then at most

$$
\frac{101}{100}\sqrt{15/16}\,D_{f_0}(S,T)
 <\frac{99}{100}D_{f_0}(S,T)\le D_f(S,T).
$$

The strict constant comparison follows from $101^2\cdot15=153015<156816=99^2\cdot16$. This proves the claimed triangle inequality, including strictness for nonzero vectors. $\square$

## An example with infinite asymptotic slope {#an-example-with-infinite-asymptotic-slope .unnumbered}

The original statement of Conjecture 2.4 does not impose a finite asymptotic slope. There is also a simpler counterexample in the opposite growth regime, which clarifies the strict-inequality formulation of the source Theorem 2.1.

## Theorem

On a two-point measure space with $w=2$, the increasing bijection

$$
F(x)=e^x-1+\tfrac1{10}\min(x,1),\qquad x\ge0,
$$

is not convex, has $F(x)/x\to\infty$, and its functional $P_F$ is strictly subadditive for every pair of nonzero nonnegative vectors.

## Proof

The downward derivative jump at $1$ and the elementary growth properties establish the assertions about $F$. Put $\eta=1/10$ and $H(x)=\min(x,1)$. For $a,b\ge0$ the quantity $H(a+b)-H(a)-H(b)$ belongs to $[-\min(a,b),0]$ and vanishes if $a+b\le1$. Otherwise at least one of $a,b$ is greater than $1/2$, so $(e^a-1)(e^b-1)\ge\tfrac12\min(a,b)$. The exact identity for the exponential addition difference gives

$$
(1-2\eta)(e^a-1)(e^b-1)\le F(a+b)-F(a)-F(b)
 \le(e^a-1)(e^b-1).
$$

Since $e^a-1\le F(a)\le(1+\eta)(e^a-1)$, it follows that

$$
\frac{80}{121}F(a)F(b)\le F(a+b)-F(a)-F(b)\le F(a)F(b).
$$

For vectors $x,y$ put $U=2\sum_i F(x_i)$, $V=2\sum_iF(y_i)$, $r=P_F(x)$, $s=P_F(y)$. The previous bound gives

$$
2\sum_iF(x_i+y_i)\le U+V+\tfrac12UV,\qquad
 F(r+s)\ge U+V+\tfrac{80}{121}UV.
$$

Because $80/121>1/2$ and $F$ is strictly increasing, these inequalities prove strict subadditivity whenever $U,V>0$. If either vector is zero there is equality. $\square$

Theorem 2.1 in the source imposes an infinite asymptotic slope and describes its additional hypothesis as a sharp inequality for nonproportional functions. Its proof on p. 295 explicitly uses the strict-inequality interpretation of this hypothesis. On that interpretation the preceding example also contradicts the theorem, since the triangle inequality is strict for all nonzero pairs, not just for nonproportional ones. In the proof of that theorem, Eq. (6) on p. 296 imposes the bound $x_1<y$ after an intermediate-value argument which supplies only a positive solution $x_1$, not that bound. For the present generator, fix $s=F(2)$ and let $t\downarrow s$ in the definition

$$
y=F^{-1}\!\left(\frac1a F\!\left(F^{-1}\!\left(\frac{s+t}{2}\right)-F^{-1}(s)\right)\right)
$$

used in the source, where $a=2$. Then $(t-s)/(2ay)\to F'(2)>F'(0+)$, whereas $(F(x_1+y)-F(x_1))/y\to F'(0+)$ uniformly over $0\le x_1\le y$. Thus the increment equality in Eq. (6) cannot have a solution in the asserted interval for small $t-s$. This correction is separate from the finite-slope counterexample to the conjecture.

## Relation to earlier results {#relation-to-earlier-results .unnumbered}

The sufficiency of ordinary convexity together with geometric convexity for variants of the triangle inequality originates with Mulholland ([Mulholland (1950)](https://doi.org/10.1112/plms/s2-51.4.294)) and was extended by Matkowski ([Matkowski (1993)](https://doi.org/10.1007/BF02941335)). Matkowski's 1990 results ([Matkowski (1990)](https://doi.org/10.1090/S0002-9939-1990-1009994-0)), particularly Theorem 3(2) and the normalized-measure case Theorem 4, and Lemma 2.8 and Remark 5.6 in his 2014 article ([Matkowski (2014)](https://doi.org/10.7494/OpMath.2014.34.3.523)), describe earlier positive cases and the sufficient curvature criterion. Matkowski and Świątkowski ([Matkowski and Świątkowski (1993)](https://doi.org/10.4064/fm-143-1-75-85)) prove a positive converse for the unweighted two-variable addition setting under their stated hypotheses. Petrı́k ([Petrík (2013)](https://doi.org/10.2991/eusflat.2013.76)) shows that geometric convexity need not hold for generators of the unweighted Mulholland inequality; this is not a failure of ordinary convexity in that setting. The known concavity of the base addition map in our main proof is credited above. Our two-atom examples have total measure below one or both atoms larger than one, respectively. Neither lies in the measure range of the source Theorem 2.2, which assumes two disjoint sets of masses with minimum at most one and sum at least one. The counterexamples answer the unrestricted conjecture and do not contradict that positive theorem. No assertion is made for different normalization requirements.

## AI Usage

OpenAI Dot developed the finite-slope perturbation, its quantitative addition-deficit comparison, and the exponential counterexample.

## AI Reviewers

An independent OpenAI Dot mathematical research agent checked the complete proofs, exact source wording, the earlier normalized-measure and curvature criteria, and scoped priority. No human or formal verification is claimed.

# A nonconvex generator for a generalized Minkowski inequality (2026)

Alexey Kravatskiy

Research led by OpenAI Dot.

First published 29 December 2026; revised 31 December 2026.

**Abstract.** We prove that subadditivity of a generalized Minkowski functional on a nontrivial measure space need not imply convexity of its generator, refuting Matkowski's Conjecture 2.4 (2026). On a two-point measure space with both atoms of mass $1/4$, a small piecewise-linear perturbation of $x^2/(1+x)$ gives a nonconvex increasing generator whose associated functional satisfies the triangle inequality. The generator has asymptotic slope one, as in the motivation for the conjecture. The proof uses a strict scaling estimate for the addition deficit of the original convex generator. A second example with atoms of mass two and infinite asymptotic slope also contradicts the strict-inequality reading of Theorem 2.1.

## Original question

Matkowski calls a measure space nontrivial if it contains two disjoint sets of finite positive measure. Given a bijection $\varphi:(0,\infty)\to(0,\infty)$, he defines the functional

$$
\mathbf P_\varphi(x)=\varphi^{-1}\!\left(\int_{\{x\ne0\}}\varphi(|x|)\,d\mu\right)
$$

for integrable simple functions with support of positive measure, and sets it equal to zero when the support is null. He asks whether subadditivity on the nonnegative cone forces convexity of the generator:

> If a bijection $\varphi:(0,\infty)\to(0,\infty)$ generates a subadditive functional $\mathbf P_\varphi$ on a nontrivial measure space, must $\varphi$ be convex?
>
> Matkowski, [Conjecture 2.4, p. 299 (2026; paraphrased)](https://journalofconvexanalysis.com/articles/jca33018/jca33018.pdf#page=7).

The preceding paragraph specifically doubts that a nonconvex increasing generator with finite asymptotic slope can satisfy the triangle inequality. Our first counterexample has precisely these properties. It starts with a known generator whose transformed addition law is concave, and shows that a strict scaling margin preserves the triangle inequality under a nonconvex perturbation.

## A finite-slope counterexample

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

Put $f_0(x)=x^2/(1+x)$, $h(x)=(1-|x-2|)_+$, and $q_0=f_0^{-1}$. The function $h$ is nonnegative, bounded by one, and $1$-Lipschitz, with support in $[1,3]$. Since $f_0'(x)=1-(1+x)^{-2}\ge3/4$ for $x\ge1$, the perturbation preserves strict increase. Continuity, $f(0)=0$ and divergence to infinity give bijectivity. To see nonconvexity directly, use $f_0(x)=x-1+(1+x)^{-1}$. A midpoint comparison gives

$$
 f(2)-\frac{f(2-\varepsilon)+f(2+\varepsilon)}2
 =\varepsilon^2\left(1-\frac{1}{3(9-\varepsilon^2)}\right)>0.
$$

The asymptotic slope is one, since $f=f_0$ for $x\geq3$.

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

The joint concavity of the addition map $f_0(q_0(s)+q_0(t))$ on the positive quadrant is known: the exact $f_0$ already appears in the example on p. 674 of [Matkowski (1990)](https://doi.org/10.1090/S0002-9939-1990-1009994-0), and its addition-map concavity is stated in [Example 2.3 of Matkowski (2026)](https://journalofconvexanalysis.com/articles/jca33018/jca33018.pdf#page=7). The general curvature criterion is given in Theorem 3(2) of Matkowski (1990) and Lemma 5.7 of [Matkowski (2014)](https://doi.org/10.7494/OpMath.2014.34.3.523); the latter also explains the relation between addition-map concavity and subadditivity on small measure spaces (Remark 5.6). For completeness, we recall the curvature argument. For a smooth increasing strictly convex generator $g$ with $g',g''>0$, set $R(v)=g'(v)/g''(v)$. At $s=g(a)$, $t=g(b)$, the Hessian of $g(g^{-1}(s)+g^{-1}(t))$, after congruence by $\operatorname{diag}(g'(a),g'(b))$, has quadratic form

$$
g''(a+b)(u+v)^2-g'(a+b)
 \left(\frac{u^2}{R(a)}+\frac{v^2}{R(b)}\right).
$$

Cauchy--Schwarz bounds $(u+v)^2$ by $(R(a)+R(b))(u^2/R(a)+v^2/R(b))$. Hence superadditivity of $R$ implies concavity. For $f_0$ one has $R(a)=a(a+1)(a+2)/2$, which is superadditive since $R(a)/a$ is increasing. Subtracting $s+t$ gives concavity of $D_{f_0}$ on the positive quadrant. Its continuous extension to the closed quadrant follows from $q_0(s)=(s+\sqrt{s^2+4s})/2$ for $s\ge0$; in particular, the midpoint inequality extends to boundary points by positive shifts tending to zero.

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

We must also account for the change in inverse arguments. On the support of $h$, $f_0\geq1/2$, so $f_0\le f\le(1+2\varepsilon)f_0$. Put $d=1-2\varepsilon$; monotonicity of the inverses and convexity of $f_0$ with $f_0(0)=0$ give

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
\frac{101}{100}\frac{39}{40}\,D_{f_0}(S,T)
 <\frac{99}{100}D_{f_0}(S,T)\le D_f(S,T).
$$

The upper bound uses $\sqrt{15/16}<39/40$, and $(101/100)(39/40)=3939/4000<99/100$. This proves the claimed triangle inequality, including strictness for nonzero vectors. $\square$

## An example with infinite asymptotic slope

The original statement of Conjecture 2.4 does not impose a finite asymptotic slope. There is also a simpler counterexample in the opposite growth regime, which clarifies the strict-inequality formulation of the source Theorem 2.1. Matkowski had already used the unperturbed exponential generator $e^x-1$ in a two-point counting space (1990, pp. 670–671), as did [Jarczyk and Matkowski (2015), Example 3.2](https://journalofconvexanalysis.com/articles/jca22007/jca22007.pdf#page=18). Increasing the atom masses to two leaves room for a nonconvex perturbation.

## Theorem

On a two-point measure space with $w=2$, the increasing bijection

$$
F(x)=e^x-1+\tfrac1{10}\min(x,1),\qquad x\ge0,
$$

is not convex, has $F(x)/x\to\infty$, and its functional $P_F$ is strictly subadditive for every pair of nonzero nonnegative vectors.

## Proof

The function is continuous, strictly increasing, vanishes at zero and grows to infinity with $F(x)/x\to\infty$. Put $\eta=1/10$ and $H(x)=\min(x,1)$. For $z=1/1000$, use $e^u\leq 1+u+u^2$ for $|u|\leq1$, which follows by the exponential series since $e-2<1$. Then

$$
\frac{F(1-z)+F(1+z)}2-F(1)
 \leq ez^2-\frac{\eta z}{2}<0,
$$

so $F$ is not convex. For $a,b\ge0$ the quantity $H(a+b)-H(a)-H(b)$ belongs to $[-\min(a,b),0]$ and vanishes if $a+b\le1$. Otherwise at least one of $a,b$ is greater than $1/2$, so $(e^a-1)(e^b-1)\ge\tfrac12\min(a,b)$. The exact identity for the exponential addition difference gives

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

Theorem 2.1 in the source imposes an infinite asymptotic slope and describes its additional hypothesis as a sharp inequality for nonproportional functions. Its proof on p. 295 explicitly uses the strict-inequality interpretation of this hypothesis. On that interpretation the preceding example also contradicts the theorem, since the triangle inequality is strict for all nonzero pairs, not just for nonproportional ones. In the proof of that theorem, Eq. (6) on p. 296 imposes the bound $x_1<y$ after an intermediate-value argument which supplies only a positive solution $x_1$, not that bound. For the present generator, put $s=F(2)$, take $0<r\leq1/1000$, and let $t=2F(2+r)-s$. With $a=2$, the definition in the source becomes

$$
 y=F^{-1}\!\left(\frac12 F\!\left(F^{-1}\!\left(\frac{s+t}{2}\right)-F^{-1}(s)\right)\right)
 =F^{-1}(F(r)/2),
$$

and hence $0<y\leq r$. For $0\leq x_1\leq y$, we have $x_1+y\leq1$ and

$$
 F(x_1+y)-F(x_1)=e^{x_1}(e^y-1)+\eta y.
$$

The estimates used in the proof of Theorem 2 imply $e^{x_1}\leq11/10$ and $e^y-1\leq(11/10)y$. It follows that

$$
 F(x_1+y)-F(x_1)\leq\frac{131}{100}r <2r<\frac{t-s}{4},
$$

where the last inequality follows from $t-s=2e^2(e^r-1)$ and $e^2>4$. Thus Eq. (6), which requires the increment to equal $(t-s)/(2a)$, cannot have a solution in the asserted interval, for $t$ arbitrarily close to $s$. This calculation concerns only the asserted interval, not the existence of solutions elsewhere.

## Relation to earlier results

The sufficiency of ordinary convexity together with geometric convexity for variants of the triangle inequality originates with Mulholland ([Mulholland (1949)](https://doi.org/10.1112/plms/s2-51.4.294)) and was extended by Matkowski ([Matkowski (1993)](https://doi.org/10.1007/BF02941335)). Matkowski's Theorem 3(1)–(2) in his 1990 paper, and Lemma 2.8, Theorem 5.5, Remark 5.6 and Lemma 5.7 in his [2014 article](https://doi.org/10.7494/OpMath.2014.34.3.523), describe the earlier normalized-measure cases and sufficient curvature criterion. Matkowski and Świątkowski ([Matkowski and Świątkowski (1993)](https://doi.org/10.4064/fm-143-1-75-85)) prove a positive converse for the unweighted two-variable addition setting under their stated hypotheses. Petrík ([Petrík (2013)](https://doi.org/10.2991/eusflat.2013.76)) shows that geometric convexity need not hold for generators of the unweighted Mulholland inequality; this is not a failure of ordinary convexity in that setting. The known concavity of the base addition map in our main proof is credited above. Our two-atom examples have total measure below one or both atoms larger than one, respectively. Neither lies in the measure range of the source Theorem 2.2, which assumes two disjoint sets of positive finite masses with minimum at most one and sum at least one: in the first case the total mass is $1/2$, and in the second each nonempty set has mass at least two. The counterexamples answer the unrestricted conjecture and do not contradict that positive theorem. No assertion is made for different normalization requirements.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3abd63fcbae83791ea855641bba4d0b43c51891d/results/analysis/matkowski-paranorm-generator-nonconvexity/lean) verifies the first counterexample using just the established concavity of $f_0(q_0(s)+q_0(t))$ on $(0,\infty)^2$, precisely the statement of [Example 2.3 of Matkowski (2026)](https://journalofconvexanalysis.com/articles/jca33018/jca33018.pdf#page=7). This is an explicit hypothesis of the formal theorem. Its applicability is verified by the curvature calculation above. The boundary extension, the perturbation estimates, nonconvexity, slope, the two-atom measure and the strict triangle inequality for the actual simple-function integral are checked within Lean. The second counterexample, the literal refutation of Conjecture 2.4, the refutation of the strict-inequality reading of Theorem 2.1, and the quantitative obstruction to Eq. (6) use no additional mathematical hypotheses in Lean. All eight modules were independently replayed with Lean 4.33.1 and Mathlib. See [formalization details](lean/README.md).

## AI Usage

OpenAI Dot developed the finite-slope perturbation, its quantitative addition-deficit comparison, the exponential counterexample and the formalization.

## AI Reviewers

A separate OpenAI Dot mathematical research reviewer checked the complete proofs, exact source wording and relevant literature. An independent formalization reviewer checked the exact mathematical statements, the external concavity input and the replay of all eight modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/matkowski-paranorm-generator-nonconvexity/note.pdf) used the same two generators and addition-deficit argument. This revision gives explicit midpoint witnesses for nonconvexity, a quantitative form of the interval obstruction, and the rational slack comparison used in the formalization, and adds the formal verification. The principal conclusions are unchanged.

## References

- Justyna Jarczyk and Janusz Matkowski. *Uniform Convexity of Paranormed Generalizations of L^p Spaces*. Journal of Convex Analysis, 22(1):117–144, 2015. [doi:10.68381/jca22007](https://doi.org/10.68381/jca22007) · [arXiv:1305.6069v1](https://arxiv.org/abs/1305.6069v1)
- Janusz Matkowski. *The converse of the Minkowski's inequality theorem and its generalization*. Proceedings of the American Mathematical Society, 109(3):663–675, 1990. [doi:10.1090/S0002-9939-1990-1009994-0](https://doi.org/10.1090/S0002-9939-1990-1009994-0)
- Janusz Matkowski. *On a generalization of Mulholland's inequality*. Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg, 63:97–103, 1993. [doi:10.1007/BF02941335](https://doi.org/10.1007/BF02941335)
- Janusz Matkowski. *Conjugate functions, L^p-norm like functionals, the generalized Hölder inequality, Minkowski inequality and subhomogeneity*. Opuscula Mathematica, 34(3):523–560, 2014. [doi:10.7494/OpMath.2014.34.3.523](https://doi.org/10.7494/OpMath.2014.34.3.523)
- Janusz Matkowski. *Convexity of generators of L^p-like paranorms*. Journal of Convex Analysis, 33(1–2):293–301, 2026. [doi:10.68381/jca33018](https://doi.org/10.68381/jca33018)
- Janusz Matkowski and Tadeusz Świątkowski. *Subadditive functions and partial converses of Minkowski's and Mulholland's inequalities*. Fundamenta Mathematicae, 143(1):75–85, 1993. [doi:10.4064/fm-143-1-75-85](https://doi.org/10.4064/fm-143-1-75-85)
- H. P. Mulholland. *On generalizations of Minkowski's inequality in the form of a triangle inequality*. Proceedings of the London Mathematical Society, s2–51(1):294–307, 1949. [doi:10.1112/plms/s2-51.4.294](https://doi.org/10.1112/plms/s2-51.4.294)
- Milan Petrík. *On functions that solve Mulholland inequality and on compositions of such functions*. Proceedings of the 8th Conference of the European Society for Fuzzy Logic and Technology, pp. 503–508. Atlantis Press, 2013. [doi:10.2991/eusflat.2013.76](https://doi.org/10.2991/eusflat.2013.76)

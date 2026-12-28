# A complete comparison criterion for Daróczy means (2008)

Alexey Kravatskiy, 28 December 2026  
Research led by OpenAI Dot

## Abstract

We give a necessary and sufficient finite comparison test for every pair of two-variable Daróczy means in Burai's 2008 question. The test reduces to the signs of three explicit coefficients, an endpoint inequality, and at most one inequality at an isolated positive root of a six-term exponential sum. The latter is needed only in two specified parameter regions, and the two familiar endpoint conditions are not sufficient there. For rational exponents the root test is polynomial.

## Original question

For $x,y>0$, $\alpha\in[-1,\infty]$ and $p\in\mathbb R$, let

$$D_{\alpha,p}(x,y)=
\begin{cases}
\left(\dfrac{x^p+\alpha(xy)^{p/2}+y^p}{\alpha+2}\right)^{1/p},
&\alpha<\infty,\quad p\ne0,\\
\sqrt{xy},&\alpha=\infty\ \text{or}\ p=0 .
\end{cases}$$

Here $D_{\alpha,p}\le D_{\beta,q}$ means the pointwise inequality for every $x,y>0$.

> It remains an open problem to find a necessary and sufficient condition on all parameters such that $D_{\alpha,p}\le D_{\beta,q}$ be valid.

Burai, Remark 2.8, p. 231 [1].

## Complete criterion

Classify $(\alpha,p)$ as type $0$ when $\alpha=\infty$ or $p=0$, type $+$ when $\alpha$ is finite and $p>0$, and type $-$ when $\alpha$ is finite and $p<0$.

**Theorem.** Means of different types compare exactly in the order $-<0<+$; all type-$0$ means are equal. The comparison between two type-$-$ means is equivalent to $D_{\beta,-q}\le D_{\alpha,-p}$.

For the remaining case $\alpha,\beta<\infty$ and $p,q>0$, set $r=q/p$, $A=\alpha+2$, $B=\beta+2$, and define, for $u\ge0$,

$$F(u)=\frac1r\log\frac{\beta+2\cosh(ru)}B
-\log\frac{\alpha+2\cosh u}A,\tag{1}$$

$$N(u)=\alpha\sinh(ru)-\beta\sinh u
+2\sinh((r-1)u),\tag{2}$$

$$c_j=\alpha r^{2j+1}-\beta+2(r-1)^{2j+1}
\quad(j=0,1,2).\tag{3}$$

The comparison holds if and only if the following test accepts.

1. If $c_0=c_1=c_2=0$, accept: the two means are identical.
2. Otherwise write $c$ for the first nonzero coefficient in (3). If $c<0$ or $B>A^r$, reject.
3. If $c>0$ and $B\le A^r$, count the distinct strictly positive zeros of $N$. If there are fewer than two, accept. Otherwise there are exactly two simple zeros $u_1<u_2$, and the comparison holds exactly when

$$\frac{\beta+2\cosh(ru_2)}B
\ge \left(\frac{\alpha+2\cosh u_2}A\right)^r.\tag{4}$$

The test (4) can be needed only in the regions

$$\begin{array}{ll}
1<r<2,\ \alpha>0,\ \beta>0,\\
0<r<\tfrac12,\ \alpha>0,\ \beta<0 .
\end{array}$$

Thus outside these two regions the coefficient signs and the endpoint inequality alone decide the comparison.

## Proof

### Reduction to a bounded-root problem

By symmetry we may set $v=\tfrac12\log(x/y)\ge0$. For finite $\alpha$ and $p\ne0$,

$$D_{\alpha,p}(x,y)=\sqrt{xy}
\left(\frac{\alpha+2\cosh(pv)}{\alpha+2}\right)^{1/p}.$$

The base is at least one, and is strictly larger for $v>0$. This gives the type order and, using $D_{\alpha,p}D_{\alpha,-p}=xy$, the negative-exponent reduction.

For positive exponents put $u=pv$. The logarithmic difference of the means is $F(u)/p$. In particular the comparison holds exactly when $F\ge0$ on $[0,\infty)$. We have

$$F(0)=0,\qquad
\lim_{u\to\infty}F(u)=\log A-\frac1r\log B.$$

Thus $B\le A^r$ is necessary. Moreover differentiation, as in Burai's original argument, gives

$$F'(u)=\frac{2N(u)}
 {(\beta+2\cosh(ru))(\alpha+2\cosh u)}.\tag{5}$$

The denominator is positive.

A nonzero exponential sum $\sum_{i=1}^{m}a_i e^{\lambda_i u}$ with distinct real exponents and nonzero coefficients has at most $m-1$ real zeros, counted with multiplicity. Indeed, divide by the exponential of its least exponent and differentiate. The derivative has $m-1$ terms. Induction, starting with a single term, and Rolle's theorem with multiplicities give the bound. Applying it to any finite collection of zeros proves the assertion on the entire real line.

After collecting coincident exponents and dropping zero coefficients, $N$ is an odd exponential sum with at most six terms. Unless it vanishes identically, it has at most five real zeros counted with multiplicity. Zero is one of them, and each strictly positive zero has a negative counterpart of the same multiplicity. Hence there are at most two strictly positive zeros counted with multiplicity.

The first three odd derivatives of $N$ at zero are $c_0,c_1,c_2$. After collecting coinciding frequencies, write $N(u)=\sum_{i=1}^{h} b_i\sinh(\omega_i u)$, where $h\le3$ and the positive $\omega_i$ are distinct. If all three derivatives vanish, the first $h$ equations form a nonsingular Vandermonde system on $\omega_i^2$, with unknowns $b_i\omega_i$. Hence $N\equiv0$, and $F\equiv0$ by (5). Otherwise the first nonzero $c_j$ gives the sign of $N$ for sufficiently small positive $u$. If it is negative, $F<0$ near zero. If positive, $F$ increases from zero initially. In particular $c_0=rA-B$ is exactly the diagonal condition in Burai's Theorem 2.5.

### The only possible negative minimum

Assume the initial sign is positive and $B\le A^r$. If $F$ takes a negative value, its initial positive values and its nonnegative limit force a negative global minimum at an interior positive point. The function is analytic and nonconstant, so its derivative changes from negative to positive at this minimum. Since the derivative is positive near zero, there must be an earlier positive zero where its sign changed from positive to negative.

By the zero bound, these are exactly two distinct simple positive zeros of $N$. The negative minimum can occur only at the larger. Conversely, if two distinct positive zeros occur, both are simple, and the derivative has signs $+,-,+$ in the three complementary intervals. The only possible negative global minimum is therefore at $u_2$. By (1), the condition $F(u_2)\ge0$ is precisely (4). This proves the criterion, including the cases of a tangent zero or equality in the endpoint condition.

### Excluding other parameter regions

For $a,b>0$ the ratio $\sinh(au)/\sinh(bu)$, for $u>0$, is strictly increasing when $a>b$ and decreasing when $a<b$. Its logarithmic derivative is $a\coth(au)-b\coth(bu)$; the assertion follows because $z\coth z$ is strictly increasing for $z>0$.

Suppose two distinct positive zeros occur and the initial sign of $N$ is positive. Both zeros are simple, so $N$ has sign sequence $+,-,+$.

If $r>1$ and $\alpha<0$, the largest frequency is $r$ with negative coefficient; $N$ is eventually negative, a contradiction. If $\alpha=0$, the quotient $N/\sinh u$ is monotone. If $\alpha>0$ and $r\ge2$, that quotient is nondecreasing. Neither permits the sign sequence. If $1<r<2$ and $\alpha>0,\ \beta\le0$, all terms in (2) are nonnegative, with a strictly positive term. For $r=1$, $N=(\alpha-\beta)\sinh u$. Only the first exceptional region remains.

If $0<r<1$, write

$$N=\alpha\sinh(ru)-\beta\sinh u-2\sinh((1-r)u).$$

For $\beta>0$, the largest frequency has negative coefficient. For $\beta=0$, division by $\sinh((1-r)u)$ gives a monotone function. For $\beta<0$ and $\alpha\le0$, division by $\sinh u$ gives a nondecreasing function. Finally if $\beta<0$, $\alpha>0$ and $r\ge1/2$, division by $\sinh((1-r)u)$ gives a nondecreasing function. These cases again exclude the sign sequence. Only the second exceptional region remains, completing the proof.

## An interior test is genuinely necessary

Take $r=\tfrac32$, $\alpha=\tfrac14$, and $\beta=273/200$. Then $A=9/4$, $B=673/200$, so

$$B<rA=A^r=27/8.$$

At $u=\log4$, however,

$$\frac{\alpha+2\cosh u}{A}=2,\qquad
\frac{\beta+2\cosh(ru)}{B}=\frac{1898}{673}.$$

Since $1898^2=3602404<3623432=8\cdot673^2$, $F(u)<0$. For example, take $p=2,q=3,x=4,y=1$. Both necessary endpoint conditions thus hold strictly but the comparison fails.

## Finite root determination

The same exponential-sum induction gives a recursive way to determine the finite positive root set of $N$: divide by the exponential of the least exponent and determine the zeros of the derivative, which has one fewer term. Between successive critical points the normalized sum is strictly monotone, so there is at most one zero, with its existence determined by endpoint values and limits. Retain any zeros at critical points as well. A single-term sum has no zeros. This yields finitely many monotone scalar root definitions and sign tests. Here exact comparison of arbitrary real input values is understood mathematically; no computability claim is made for arbitrary noncomputable parameters.

If $r=a/b$ for positive integers $a,b$, put $z=e^{u/b}>1$ and $M=\max(a,b)$. Multiplying $2N$ by $z^M$ gives the polynomial

$$\begin{aligned}
&\alpha(z^{a+M}-z^{M-a})-\beta(z^{b+M}-z^{M-b})\\
&\qquad+2(z^{a-b+M}-z^{b-a+M}).
\end{aligned}$$

In (4) both sides are positive; raising to the $b$th power gives an algebraic sign comparison when $\alpha,\beta$ are rational. This explains the finite nature of the criterion, even in the two exceptional regions. We do not claim an elementary closed-form boundary in these regions.

## Related Work

Burai's Lemmas 2.1–2.2 give the sign-type and same-parameter cases. Theorem 2.5 gives the diagonal condition, and Theorem 2.7 proves sufficiency under that condition with $\alpha,\beta\ge0$ and $0<2p\le q$. The derivative numerator in (5) is implicit in the latter proof. Our additional step is a uniform bound of two positive zeros, converting the whole comparison problem into the finite criterion with at most one interior value test.

The Bonn 2008–09 programme report of Burai, Házy and Juhász [2, pp. 5, 7] repeats the comparison problem and mentions nearly complete manuscripts concerning its first two topics, the second involving comparison and Minkowski-type questions. That report does not state a completed comparison theorem; the manuscripts themselves were not identified or inspected. Yang [3] gives sharp Schur power convexity conditions for Daróczy means, a different comparison in the arguments of a single mean. We found no published exact equivalent of the theorem in the subsequent sources examined, including modern literature and AI-assisted archives. This is a scoped literature check, not a guarantee of absolute priority.

## AI Usage

OpenAI Dot led the mathematical derivation, verified the primary source and prepared the exposition.

## AI Reviewers

A different OpenAI Dot researcher independently audited the full comparison criterion, root count, equality cases, source statement and subsequent literature. The review confirmed the mathematical result and clarified prior attribution and the programme-report caveat. This is an independent AI review, not human peer review or formal verification.

## References

1. Pál Burai. *Comparability of Certain Homogeneous Means*. In *Inequalities and Applications*, International Series of Numerical Mathematics 157, pp. 229–232, Birkhäuser Basel, 2008. [DOI](https://doi.org/10.1007/978-3-7643-8773-0_21), [author-uploaded publisher PDF, p. 231](https://www.researchgate.net/profile/Pal-Burai/publication/227127917_Comparability_of_Certain_Homogeneous_Means/links/61b7478aa6251b553ab64475/Comparability-of-Certain-Homogeneous-Means.pdf#page=3).
2. Pál Burai, Attila Házy and Tibor Juhász. *Report on Junior Trimester Program “Analysis”*. Hausdorff Research Institute for Mathematics, Bonn, 2008–09. [Report, pp. 5 and 7](https://www.mathematics.uni-bonn.de/en/programs/assets/report-tp_2008_09.pdf#page=5).
3. Zhen-Hang Yang. *Schur power convexity of the Daróczy means*. Mathematical Inequalities & Applications 16(3), 751–762, 2013. [DOI](https://doi.org/10.7153/mia-16-57), [publisher PDF](https://files.ele-math.com/articles/mia-16-57.pdf).

# Positive weights for interlaced Jacobi quadrature (1997)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 522

Alexey Kravatskiy

Research led by OpenAI Dot

First published 22 December 2026; revised 1 January 2027.

## Abstract

We prove strict positivity for the interpolatory rule on the zeros of a Jacobi polynomial and its derivative when the integration weight is the Jacobi weight multiplied by $(1-x^2)^u$, for $0<u\le1$. This resolves the conjecture of Milovanović recorded by Gautschi in 1997 at $u=1/2$. Universal nonnegativity holds exactly for $0\le u\le1$; outside this range a negative coefficient already occurs at degree two.

In his study of moments in quadrature, Gautschi [1, pp. 112–113, Conjecture 4.1 and (4.1)–(4.2)] attributed the following question to Gradimir V. Milovanović (personal communication, December 1993, his reference [14]). Fix $n\ge1$ and $\alpha,\beta>-1$. The nodes are the combined zeros of $P_n^{(\alpha,\beta)}$ and $P_{n-1}^{(\alpha+1,\beta+1)}$.

> Does the interpolatory $(2n-1)$-point rule on these nodes for the weight
> $$
>   (1-x)^{\alpha+1/2}(1+x)^{\beta+1/2},\qquad -1<x<1,
> $$
> have nonnegative coefficients for every choice of $n,\alpha,\beta$?
> 
> [Gautschi, Conjecture 4.1, pp. 112–113 (1997), paraphrased with corrected weight](https://www.cs.purdue.edu/homes/wxg/selected_works/section_07/152.pdf#page=9).

The second factor in the printed (4.2) repeats $1-x$; the intended $1+x$ is explicit in Gautschi's later formulation [2, §4.1, p. 126, (25)–(27)], where strict positivity is conjectured, and in Spalević's account [5, p. 54, §7.6.2(a)]. The symmetric Fejér case $\alpha=\beta=-1/2$ was already known. Gautschi reports numerical confirmation of Milovanović's conjecture, extending his tests to $n=2,\ldots,100$ in [2, p. 127]. Spalević likewise records the general statement as a conjecture. The present theorem treats the intended weight, not the literal misprint, and determines the full interval of common exponents.

**Theorem.** For every $n\ge1$ and $\alpha,\beta>-1$, let $S$ be the $2n-1$ distinct zeros of those two polynomials. For real $u$ such that $\alpha+u,\beta+u>-1$, define the coefficients of the interpolatory quadrature rule on $S$ for the weight
$$
W_u(x)=(1-x)^{\alpha+u}(1+x)^{\beta+u}.
$$
The rule is exact for every polynomial of degree at most $2n-2$. Every coefficient is strictly positive if $0<u\le1$. At $u=0$ the coefficients on $P_n^{(\alpha,\beta)}$'s zeros are positive, and those on its derivative's zeros are zero. For each fixed $u<0$ or $u>1$, some admissible $\alpha,\beta$ at $n=2$ give a strictly negative coefficient on the derivative's sole zero. Consequently the set of exponents for which every admissible rule has nonnegative coefficients is precisely $[0,1]$.

*Proof.* Write $t=(1-x)/2$, $A=\alpha+1$, $B=\beta+1$, and
$$
h(t)=t(1-t),\qquad d\mu_{A,B}(t)=t^{A-1}(1-t)^{B-1}\,dt,\quad 0<t<1.
$$
The measure $W_u(x)\,dx$ becomes $2^{A+B+2u-1}\,d\mu_{A+u,B+u}(t)$. This factor is positive. The affine change preserves degrees and transforms cardinal polynomials on the original node set to cardinal polynomials on the shifted node set, so we may establish the signs in $t$-coordinates.

Let $P$ be the monic multiple of $P_n^{(A-1,B-1)}(1-2t)$, and let $Q=P'/n$ be the monic multiple of $P_{n-1}^{(A,B)}(1-2t)$. Denote their respective zero sets by $S_P,S_Q$. The standard Jacobi identities [4, §18.2(vi), Table 18.3.1, (18.9.15), Table 18.8.1, first row] give $n$ and $n-1$ simple roots in $(0,1)$. A root of $P$ cannot be a root of $P'$, so they are disjoint. When $n=1$, $S_Q$ is empty and exactness for constants makes the single coefficient the positive total mass of the target measure, for every admissible $u$. Assume below that $n\ge2$. The Gaussian quadrature rules on $S_P$ for $\mu_{A,B}$ and on $S_Q$ for $\mu_{A+1,B+1}$ have strictly positive coefficients and are exact through degrees $2n-1$ and $2n-3$, respectively [4, (3.5.18)–(3.5.20$_1$)].

For every shifted node $v\in S_P\cup S_Q$ set
$$
F_v(t)=\prod_{\substack{r\in S_P\cup S_Q\\r\ne v}}(t-r).
$$
The shifted rule coefficient is
$$
\lambda_v(u)=\frac{\displaystyle\int F_v\,d\mu_{A+u,B+u}}{F_v(v)}. \tag{1}
$$
Indeed $F_v/F_v(v)$ is one at $v$ and zero at all other nodes, with degree $2n-2$. The cardinal polynomials interpolate each polynomial of degree at most $2n-2$: subtract their prescribed linear combination from that polynomial and use the $2n-1$ distinct zeros. This yields exactness and uniqueness of the rule by integration and substitution of each cardinal polynomial. All the measures in (1) are finite by Euler's beta integral [4, (5.12.1)].

The numerator's required sign differs by node type. At $v\in S_P$, since $P'=nQ$,
$$
F_v(v)=P'(v)Q(v)=nQ(v)^2>0.
$$
At $v\in S_Q$, it is $P(v)Q'(v)=P(v)P''(v)/n$. The shifted Jacobi differential equation is
$$
hP''+[A-(A+B)t]P'+n(n+A+B-1)P=0.
$$
At such a node $P'(v)=0$, hence
$$
F_v(v)=-\frac{n+A+B-1}{h(v)}P(v)^2<0. \tag{2}
$$
These strict signs are the reason we use different polynomials for the two node sets.

We first establish a Gaussian identity for a finite nonzero measure $\mu$ with density on $(0,1)$, and an $m$-node Gaussian formula exact through degree $2m-1$, $m\ge1$. Let $p_m$ be monic with those nodes as roots. If a polynomial $F$ vanishes at those nodes and $\deg F\le2m$, then for real $z\notin[0,1]$,
$$
p_m(z)^2\int\frac{F(t)}{|z-t|}\,d\mu(t)
=F(z)\int\frac{p_m(t)^2}{|z-t|}\,d\mu(t). \tag{3}
$$
To see this, the polynomial $p_m(z)^2F(t)-F(z)p_m(t)^2$ vanishes at $z$. Its quotient by $t-z$ has degree at most $2m-1$ and vanishes on the Gaussian nodes. Its integral is zero by Gaussian exactness. Since $(t-z)/|z-t|$ is constant on $(0,1)$, (3) follows. Both integrals are finite: the polynomials are bounded on $[0,1]$ and the denominator is bounded away from zero. The right integral is strictly positive because the finite root set of $p_m$ has measure zero and $\mu$ is nonzero. Thus $F(z)>0$ implies strict positivity of the left integral without its prefactor.

For $s>0$ the roots
$$
z_-=\frac{1-\sqrt{1+4s}}2<0,\qquad
z_+=\frac{1+\sqrt{1+4s}}2>1
$$
satisfy $s+h(t)=(t-z_-)(z_+-t)$. On the integration interval,
$$
\frac1{s+h(t)}
=\frac1{z_+-z_-}\left(\frac1{|z_–t|}+\frac1{|z_+-t|}\right).
$$
If $F(z)>0$ on both sides of $[0,1]$, (3) makes the integral of $F(t)/(s+h(t))$ strictly positive for every $s>0$.

Now suppose $0<u<1$. Put $p=u-1$ and $C_p=\int_0^\infty s^p/(1+s)\,ds$. This is finite and strictly positive: the integrand is bounded above by $s^p$ on $(0,1]$ and by $s^{p-1}$ on $[1,\infty)$, with integrable powers at the respective endpoints. Substitution $s=h(t)r$ gives the single positive Stieltjes mixture
$$
h(t)^{u-1}=\frac1{C_p}\int_0^\infty\frac{s^p}{s+h(t)}\,ds. \tag{4}
$$
If $\int |F|h^{u-1}\,d\mu<\infty$, the absolute double integral for (4) is $C_p\int |F|h^{u-1}\,d\mu$ by Tonelli. Fubini then yields
$$
\int Fh^{u-1}\,d\mu=\frac1{C_p}\int_0^\infty
s^p\left(\int\frac{F(t)}{s+h(t)}\,d\mu(t)\right)ds>0. \tag{5}
$$
The strict inequality follows from the strict inner sign at every positive $s$ and the positive measure of this half-line.

At $u=1$ there is a simpler version of (5). If $F$ is monic of degree $2m$ and vanishes on the Gaussian nodes, then $F-p_m^2$ has degree at most $2m-1$, vanishes on the Gaussian nodes, and integrates to zero. Consequently
$$
\int F\,d\mu=\int p_m^2\,d\mu>0. \tag{6}
$$

Apply (5) or (6) to each node in (1).

*A node of $P$.* If $v\in S_P$, take $F=F_v$, $\mu=\mu_{A+1,B+1}$, $m=n-1$. The monic polynomial $F_v$ has even degree $2m$, all roots in $(0,1)$, and vanishes at every $Q$-node. It is consequently positive outside $[0,1]$. The identity
$$
h^{u-1}\,d\mu_{A+1,B+1}=d\mu_{A+u,B+u}
$$
holds on $(0,1)$; the required absolute integral is finite since the target measure is finite and $F_v$ bounded. The numerator of (1) is positive.

*A node of $Q$.* If $v\in S_Q$, take instead the monic polynomial $H_v(t)=t(t-1)F_v(t)=-h(t)F_v(t)$, which has degree $2n$, and use $\mu=\mu_{A,B}$, $m=n$. It vanishes on every $P$-node and is positive outside $[0,1]$: the even-degree $F_v$ is positive there, and $t(t-1)>0$ there as well. This additional factor changes the sign on $(0,1)$ while keeping the Gaussian cancellation. Crucially, even when $A+u-1$ or $B+u-1$ is nonpositive, the required absolute integral is finite:
$$
|H_v|h^{u-1}\,d\mu_{A,B}=|F_v|\,d\mu_{A+u,B+u}.
$$
Thus (5) or (6) gives $\int H_vh^{u-1}\,d\mu_{A,B}>0$, which is precisely $-\int F_v\,d\mu_{A+u,B+u}>0$.

Both signs agree with the corresponding denominator signs, proving strict positivity for $0<u\le1$.

At $u=0$, the Gaussian formula on $S_P$ has degree of exactness at least $2n-2$. Uniqueness of the interpolatory rule on the combined set means that its weights are the positive Gaussian coefficients at the $P$-nodes, with zero weights at the extra $Q$-nodes.

It remains to show that the full exponent interval is sharp. For $n=2$ the monic polynomial is
$$
P(t)=t^2-\frac{2(A+1)}{A+B+2}t+
  \frac{A(A+1)}{(A+B+1)(A+B+2)}, \tag{7}
$$
obtained by expanding the finite Jacobi representation [4, (18.5.8)] at degree two and dividing by its leading coefficient. In fact (18.5.8) gives $P_2^{(A-1,B-1)}(1-2t)=\tfrac12(A+B+1)(A+B+2)P(t)$. For the sole derivative node, $F_v=P$, and (2) gives $P(v)<0$. It suffices to find admissible $A,B$ with positive target expectation of (7). Under the normalized beta measure with positive parameters $a,b$, the first two moments are $a/(a+b)$ and $a(a+1)/((a+b)(a+b+1))$, by the beta integral and gamma recurrence [4, (5.12.1), (5.5.1)].

If $u<0$, set $A=B=1-u>1$. The target beta measure has parameters $(1,1)$. Therefore its expectation of (7) equals
$$
\frac13-\frac12+\frac{A}{2(2A+1)}>0.
$$
The last inequality is equivalent to $A>1$.

If $u>1$, set $A=1,\ B=b+1$, where $b=8+8/(u-1)$. All parameters are admissible. The expectation of (7) under the target beta measure equals
$$
\frac{(u+1)(u+2)}{(b+2u+2)(b+2u+3)}
-\frac4{b+4}\frac{u+1}{b+2u+2}
+\frac2{(b+3)(b+4)}.
$$
Putting the terms over the positive common denominator $(b+2u+2)(b+2u+3)(b+3)(b+4)$ gives the numerator
$$
u\big[(u-1)(b^2-b-4)-4b-8\big].
$$
Since $(u-1)b=8(u-1)+8$ and $b>8$, the bracket is $(u-1)(7b-4)+4b-8>0$. In either case the positive expectation, multiplied by the positive beta mass, has sign opposite to $P(v)$, so (1) gives a negative weight. The affine factor in the original coordinates is positive and preserves this sign, completing the proof. □

## Related work and scope

The separate positivity problem for generalized Gauss–Radau and Gauss–Lobatto formulas with repeated endpoint nodes was resolved by Joulak and Beckermann [3, §1, (1)–(2), Theorem 1]; see also [5, §7.6.2(b)]. Their interior nodes are the zeros of a single orthogonal polynomial for a modified measure, and their rules also use endpoint values or derivatives. Our question concerns two sets of interior Jacobi zeros. The preceding Askey one-polynomial question and the distinct logistic-weight conjecture in [1, §4] are not addressed here.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9a0a84e1bd8e0c88ddd5b297ae41fcc04644ccc5/results/analysis/milovanovic-gautschi-jacobi-quadrature/lean) verifies the actual source-coordinate interpolatory rule and its uniqueness, the coefficient signs on the whole exponent range (including both endpoints), and both explicit degree-two obstructions. It uses four established results for the Jacobi polynomials: their simple interior roots and factorization, Gaussian exactness and positivity for the Jacobi measure, the derivative identity, and the differential equation, with the respective source locators given in the proof. The beta integral facts are derived from the existing [Mathlib gamma–beta library](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean#L537). The affine change, monic normalization, root disjointness, quadrature exactness, signed integration and sharpness arguments are formalized rather than assumed. All 21 modules were independently replayed successfully; the 12 main axiom reports use only standard Lean axioms, with the four established results remaining explicit theorem premises. The modified proof above is the one formalized.

## AI Usage

OpenAI Dot developed the Gaussian-resolvent and Stieltjes-mixture proof, established the explicit sharpness choices, and prepared the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, the mathematical proof, literature and formal correspondence, and independently replayed Lean. This is AI verification, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/08a38f7b736a3c1b9fe2cda884c3b9f1150bd2f1/results/analysis/milovanovic-gautschi-jacobi-quadrature/note.pdf) used two symmetric beta mixtures and limiting sharpness arguments. The revised proof uses a single Stieltjes mixture and explicit finite parameter choices. It follows the Lean formalization, states the tilted-parameter admissibility explicitly, and clarifies the source typo and earlier corrected formulations. The conclusions are unchanged.


## References

[1] Walter Gautschi. Moments in quadrature problems. *Computers & Mathematics with Applications*, 33(1–2):105–118, 1997. [doi:10.1016/S0898-1221(96)00223-4](https://doi.org/10.1016/S0898-1221(96)00223-4)

[2] Walter Gautschi. Experimental mathematics involving orthogonal polynomials. In Walter Gautschi, Giuseppe Mastroianni, and Themistocles M. Rassias, editors, *Approximation and Computation: In Honor of Gradimir V. Milovanović*, Springer Optimization and Its Applications 42, pp. 117–134. Springer, 2011. [doi:10.1007/978-1-4419-6594-3_9](https://doi.org/10.1007/978-1-4419-6594-3_9)

[3] Hédi Joulak and Bernhard Beckermann. On Gautschi's conjecture for generalized Gauss–Radau and Gauss–Lobatto formulae. *Journal of Computational and Applied Mathematics*, 233(3):768–774, 2009. [doi:10.1016/j.cam.2009.02.083](https://doi.org/10.1016/j.cam.2009.02.083) [arXiv:0803.2281v1](https://arxiv.org/abs/0803.2281v1)

[4] F. W. J. Olver, A. B. Olde Daalhuis, D. W. Lozier, B. I. Schneider, R. F. Boisvert, C. W. Clark, B. R. Miller, B. V. Saunders, H. S. Cohl, and M. A. McClain, editors. [*NIST Digital Library of Mathematical Functions*](https://dlmf.nist.gov/). National Institute of Standards and Technology, release 1.2.9 edition, 2026.

[5] Miodrag M. Spalević. Interpolation and approximation. In Claude Brezinski and Ahmed Sameh, editors, *Walter Gautschi, Volume 1: Selected Works with Commentaries*, pp. 49–56. Birkhäuser, 2014. [doi:10.1007/978-1-4614-7034-2_7](https://doi.org/10.1007/978-1-4614-7034-2_7)

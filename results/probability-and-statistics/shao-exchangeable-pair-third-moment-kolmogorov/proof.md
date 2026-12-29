# The sharp third-moment normal-approximation rate for exchangeable pairs (2010)

## The original question

In [Shao's ICM 2010 lecture, Open Question 1, printed p. 2331](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2010.4/ICM2010.4.pdf#page=167), the exchangeable pair \((W,W')\) satisfies \(E(W-W'\mid W)=\lambda(W-R)\), with \(0<\lambda<1\). Set \(\Delta=W-W'\) and \(\widehat K_1=E(\Delta^2\mid\mathcal F)/(2\lambda)\), where the sigma-algebra \(\mathcal F\) contains \(\sigma(W)\). Shao asks whether, perhaps with additional assumptions, a universal constant \(A\) gives
\[
  \sup_z|P(W\le z)-\Phi(z)|
  \ \le A\left(E|1-\widehat K_1|+\frac{E|\Delta|^3}{\lambda}+E|R|\right).
  \tag{Q}
\]
Here \(\Phi\) is the standard normal distribution function, and \(P,E\) denote probability and expectation. This note refutes the universal inequality, even under the exact regression and variance conditions, and establishes the sharpness of the classical square-root dependence on the third moment. We do not characterize all possible additional sufficient assumptions. The source appeared in the proceedings of ICM 2010, published in 2011, [DOI 10.1142/9789814324359_0148](https://doi.org/10.1142/9789814324359_0148).

## 1. Statement

For a real random variable \(W\) define the Kolmogorov distance to the standard normal law by
\[
 d_K(W)=\sup_{z\in\mathbb R}|P(W\le z)-\Phi(z)|.
\]
Write \(P\) and \(E\) for probability and expectation. We will give a sequence of finite-support exchangeable pairs \((W_n,W_n')\) and numbers \(\lambda_n\in(0,1)\) such that, with \(\Delta_n=W_n-W_n'\),
\[
 E(\Delta_n\mid W_n)=\lambda_n W_n,\qquad
 E(\Delta_n^2\mid W_n)=2\lambda_n,\qquad
 EW_n=0,\quad EW_n^2=1.
 \tag{1}
\]
For \(h_n=1/n\) the construction satisfies
\[
 \|\Delta_n\|_\infty=h_n,\qquad
 D_n:=\frac{E|\Delta_n|^3}{\lambda_n}\asymp h_n^2,\qquad
 d_K(W_n)\asymp h_n.
 \tag{2}
\]
The notation \(\asymp\) means that the ratio is bounded above and below by positive absolute constants, uniform in \(n\ge2\). Furthermore, for every fixed \(r>0\), \(\sup_n E|W_n|^r<\infty\); indeed the distributions have a uniform Gaussian-type tail. We will also see that the normalized conditional signed third-moment term \(E|E(\Delta_n^3\mid W_n)|/\lambda_n\) is of order \(h_n^2\), so the example demonstrates sharpness of the square-root dependence even for this improvement of the absolute third-moment quantity.

Taking \(R=0\) and \(\mathcal F=\sigma(W_n)\), (1) gives \(\widehat K_1=1\) identically. Thus (Q) would imply \(d_K(W_n)\le A D_n\), contrary to (2) as \(n\to\infty\). The example also shows that no larger power than \(1/2\) of the absolute cubic error can give a uniform bound without further hypotheses.

The construction uses an unevenly spaced state space for a reversible Markov chain. A typical fine-grid jump is tiny, while an isolated site at zero has two slightly larger possible jumps. The reversible stationary law places mass of the order of the larger spacing on that site. That atom forces a distribution-function error of the same order, but the contribution of the larger jumps to the average cubic step error has an extra spacing factor. At every site we choose the transition probabilities to satisfy both Stein conditions exactly.

## 2. The finite reversible chain

Fix an integer \(n\ge2\) and suppress its subscript for the moment. Set \(h=1/n\), \(b_0=h^3\), \(M=2/b_0\) and \(\lambda=b_0^2/4\). Define the finite symmetric subset of the real line
\[
 \mathcal X=\{0\}\cup\{\pm x_j:0\le j\le J\},\qquad
 x_j=h+j b_0,\qquad
 J=\frac{M-h}{b_0}=2n^6-n^2.
\]
Thus \(x_0=h\), \(x_J=M\). All consecutive spacings are \(b_0\) except the two gaps neighboring zero, of length \(h\).

At each interior state \(x\) of \(\mathcal X\), let \(a\) be the distance to its immediate left neighbor and \(b\) the distance to its immediate right neighbor. Give the left and right jumps probabilities
\[
 L(x)=\lambda\frac{2+b x}{a(a+b)},\qquad
 U(x)=\lambda\frac{2-a x}{b(a+b)},
 \tag{3}
\]
respectively. The remaining probability is a holding probability. At the endpoint \(M\), give its sole neighboring state \(M-b_0\) probability \(1/2\), retaining \(1/2\) at \(M\). At \(-M\) use the reflected rule.

These formulas define a stochastic matrix. For all interior states other than \(0,\pm h\), \(a=b=b_0\) and \(|b_0 x|<2\), so the two probabilities in (3) are strictly positive. At \(0\) they are \(\lambda/h^2\); at \(h\) we have \(a=h,b=b_0\) and \(2-a x=2-h^2>0\), \(2+b x=2+b_0 h>0\). Reflection treats \(-h\). For any interior state, direct calculation gives
\[
 aL(x)-bU(x)=\lambda x,\qquad
 a^2L(x)+b^2U(x)=2\lambda.
 \tag{4}
\]
Since both jump lengths are at least \(b_0\), the second equality implies
\[
 L(x)+U(x)\le 2\lambda/b_0^2=1/2.
\]
Thus the holding probability is nonnegative, at least \(1/2\). At \(M\), the only nonzero increment \(W-W'\) is \(b_0\) with probability \(1/2\); its conditional mean is \(b_0/2=\lambda M\), and its second moment is \(b_0^2/2=2\lambda\). At \(-M\) the signs reverse for the mean and not for the second moment. This checks (4), interpreted as the two moments of \(\Delta=W-W'\), also at both boundaries. Moreover \(0<\lambda<1\).

The chain is irreducible on its finite line. Define positive stationary weights \(\pi(x)\) by setting an arbitrary positive unnormalized weight at \(0\), recursively choosing the weight at the consecutive state \(y>x\) to satisfy
\[
  \pi(x) U(x)=\pi(y)L(y)
\]
where the endpoint probabilities are used where appropriate, and then normalizing all weights to sum to one. The analogous recursion to the left of zero is possible since every consecutive transition in either direction has positive probability. Detailed balance holds on each edge (and trivially for holding/nonadjacent transitions), proving stationarity and reversibility. Reflection of the state space preserves the transition probabilities, since it exchanges \(L\) and \(U\) in (3). The unique normalized detailed-balance solution is consequently symmetric, \(\pi(-x)=\pi(x)\).

Take \(W\) distributed as \(\pi\), and let \(W'\) be the next state of this Markov chain. Their joint law \(\pi(x)P(x,y)\) is symmetric in \(x,y\), so the pair is exchangeable. By (4) and the endpoint calculation,
\[
 E(\Delta\mid W)=\lambda W,\qquad E(\Delta^2\mid W)=2\lambda.
\]
Symmetry gives \(EW=0\). By stationarity and the equality of the two second moments \(EW^2=EW'^2\),
\[
 E\Delta^2=2E(W\Delta)=2\lambda EW^2.
\]
The conditional second-moment identity gives \(E\Delta^2=2\lambda\), hence \(EW^2=1\) exactly. This proves all of (1). The maximum possible jump is \(h\), occurring with strictly positive probability at \(0,\pm h\).

## 3. The stationary mass at the coarse site

We next prove \(\pi(0)\asymp h\), with constants independent of \(n\); this controls both the normal approximation error and the average cubic jump.

First, the transition from zero to \(x_0=h\) has probability \(\lambda/h^2\), while the return probability is \(\lambda(2+b_0 h)/(h(h+b_0))\). Detailed balance gives
\[
 \frac{\pi(h)}{\pi(0)}
 =\frac{h+b_0}{h(2+b_0 h)}.
 \tag{5}
\]
For every \(n\ge2\), we have \(b_0\le h\), \(h\le1/2\), and (5) lies between \(1/3\) and \(1\). Next the transition from \(h\) to \(x_1=h+b_0\) uses
\[
 U(h)=\frac{\lambda(2-h^2)}{b_0(h+b_0)},\qquad
 L(x_1)=\frac{\lambda(2+b_0 x_1)}{2b_0^2}.
\]
It follows from (5) and
\[
 \frac{\pi(x_1)}{\pi(h)}
 =\frac{2b_0(2-h^2)}{(h+b_0)(2+b_0 x_1)}
 \tag{6}
\]
that
\[
 c_1 b_0/h\ \le\ \pi(x_1)/\pi(0)\ \le C_1 b_0/h
 \tag{7}
\]
for absolute positive constants. For example, \(2-h^2\ge7/4\), \(h+b_0\in[h,2h]\), \(2+b_0x_1\in[2,3]\); thus (6) lies between \((1/2)b_0/h\) and \(2b_0/h\).

For every \(1\le i<J\), the spacings at \(x_i,x_{i+1}\) are the uniform fine spacing \(b_0\), including the down-transition at the endpoint in (3)'s limiting formula: \(\lambda(2+b_0 M)/(2b_0^2)=2\lambda/b_0^2=1/2\). Thus detailed balance gives the exact ratio
\[
 \frac{\pi(x_{i+1})}{\pi(x_i)}
 =\frac{2-b_0 x_i}{2+b_0(x_i+b_0)}.
 \tag{8}
\]
The numerator is positive because \(x_i<M=2/b_0\). To bound its product, note that (8) is at most \(1-b_0 x_i/2\le\exp(-b_0 x_i/2)\). For \(1\le j\le J\),
\[
 \begin{split}
 \frac{\pi(x_j)}{\pi(x_1)}
 &\le \exp\left(-\frac{b_0}{2}\sum_{i=1}^{j-1}x_i\right)\\
 &=\exp\left(-\frac{x_j^2-x_1^2}{4}
               +\frac{(j-1)b_0^2}{4}\right)
 \le C_2 e^{-x_j^2/4}.
 \end{split}
 \tag{9}
\]
The second equality follows by summing \(x_{i+1}^2-x_i^2=2b_0 x_i+b_0^2\), and the last bound uses \(x_1\le1\) and \((j-1)b_0^2=b_0(x_j-x_1)\le b_0M=2\). The empty product at \(j=1\) obeys the same bound.

For the matching lower estimate on a fixed bounded range, restrict to indices with \(x_j\le1\). For \(i<j\), \(b_0 x_i/2\le b_0/2<1/2\); the inequalities \(\log(1-z)\ge -2z\) for \(0\le z\le1/2\) and \(\log(1+z)\le z\) for \(z\ge0\) give
\[
 \log\frac{2-b_0 x_i}{2+b_0(x_i+b_0)}
 \ge -b_0 x_i-\frac{b_0(x_i+b_0)}2
 \ge-2b_0.
\]
There are at most \(1/b_0\) factors (since \((j-1)b_0=x_j-x_1\le1\)). It follows that
\[
 \frac{\pi(x_j)}{\pi(x_1)}\ge e^{-2}\qquad (x_1\le x_j\le1).
 \tag{10}
\]
Since \(x_1=h+b_0\le5/8\), the number of such states is
\(\lfloor(1-x_1)/b_0\rfloor+1\ge 3/(8b_0)\). For the upper estimate, the function \(e^{-x^2/4}\) is nonincreasing on \([0,\infty)\), so
\[
 \sum_{j=1}^J e^{-x_j^2/4}
 \le 1+\frac1{b_0}\int_0^\infty e^{-x^2/4}\,dx
 \le C_3/b_0
\]
by comparison with integrals on each preceding interval of length \(b_0\). Combining (7), (9) and (10), we obtain
\[
  \frac{c_2}{h}
  \le \sum_{j=1}^J\frac{\pi(x_j)}{\pi(0)}
  \le \frac{C_4}{h}.
 \tag{11}
\]
Normalize the symmetric weights:
\[
 1=\pi(0)\left(1+2\frac{\pi(h)}{\pi(0)}
                  +2\sum_{j=1}^J\frac{\pi(x_j)}{\pi(0)}\right).
\]
Using (5) and (11) gives the required bounds
\[
 c_3 h\le\pi(0)\le C_5 h,\qquad
 c_4 h\le\pi(h)=\pi(-h)\le C_6 h.
 \tag{12}
\]
All constants are absolute. The same calculation gives \(\pi(x_j)\le C b_0 e^{-x_j^2/4}\) for \(j\ge1\). Consequently \(\sup_n E|W_n|^r<\infty\) for each fixed \(r>0\): the fine-grid part is bounded by the Riemann sums of the Gaussian-damped power, which are uniformly bounded (for instance compare the power against \(C_r e^{x^2/8}\) and use the monotone Gaussian bound), and the three central sites cause no problem. The same argument gives the stronger uniform exponential-square bound for any fixed coefficient less than \(1/4\).

## 4. The third-moment scale and the normal-approximation error

Let \(C=\{0,h,-h\}\) denote the three central states. At a state outside \(C\) the only nonzero increments have absolute size \(b_0\); at any state inside \(C\) all increments have size at most \(h\). The conditional second moment in (1) is constant. Therefore
\[
 \frac{E|\Delta|^3}{\lambda}
 \le 2 b_0\,P(W\notin C)+2h\,P(W\in C)
 \le 2 h^3+ C_7 h^2
 \le C_8 h^2,
 \tag{13}
\]
by (12). At zero both nonzero increments have absolute size \(h\), so \(E(|\Delta|^3\mid W=0)=h E(\Delta^2\mid W=0)=2\lambda h\). Consequently
\[
 \frac{E|\Delta|^3}{\lambda}\ge 2h\,\pi(0)\ge 2 c_3 h^2.
 \tag{14}
\]
This proves the two-sided cubic-moment estimate in (2).

The stationary law is symmetric, and hence
\[
 P(W\le0)-\Phi(0)=\frac{\pi(0)}{2}\ge\frac{c_3 h}{2}.
 \tag{15}
\]
The lower Kolmogorov error in (2) follows immediately. Together (13) and (15) refute (Q): for a universal constant \(A\), the supposed inequality would force \(c_3 h/2\le A C_8 h^2\) for every \(h=1/n\), an impossibility as \(n\to\infty\).

For completeness, the matching upper bound is classical. In Shao's original Theorem 2.2, Eq.(2.17), with \(R=0, \widehat K_1=1\), the difference of the expectations of any test function with Lipschitz constant at most one is at most \(E|\Delta|^3/(2\lambda)\). Equation (2.18) then bounds \(d_K(W)\) by twice the square root of that quantity. Equivalently, one can approximate each threshold indicator by upper and lower continuous linear ramps over an interval of length \(t>0\); their Lipschitz constants are \(1/t\), and the normal law places probability at most \(t/\sqrt{2\pi}\) in such an interval. This yields
\[
 d_K(W)\le D/(2t)+t/\sqrt{2\pi},\quad D=E|\Delta|^3/\lambda.
\]
Choose \(t=\sqrt D\) if \(D>0\) to obtain the uniform order \(d_K(W)=O(\sqrt D)\). This upper bound is not a new contribution. It also follows directly from the known Stein bound restated explicitly as Eq.(2.3) in Chen and Shao (2012). Our contribution is the example showing that this square-root exponent cannot be improved in general, even with exact regression and exact conditional variance, and that uniform boundedness of the jumps alone, or even \(\|\Delta_n\|_\infty\to0\), does not give the requested bound in terms of the *average* cubic error.

The same example addresses the power of the conditional third moment in a later upper bound. In Shao and Zhang (2019), Corollary 2.2, the absolute cubic quantity can be replaced inside the square root by \(D_{\mathrm{cond}}=E|E(\Delta^3\mid W)|/\lambda\). Our construction also has \(D_{\mathrm{cond}}\asymp h^2\). For an interior state \(x\) with left and right gaps \(a,b\), direct substitution of (3) gives
\[
 E(\Delta^3\mid W=x)=a^3L(x)-b^3U(x)
                   =\lambda\bigl(2(a-b)+ab x\bigr).
\]
At \(x=h\), \(a=h\) and \(b=b_0=h^3\), this is at least \(2\lambda(h-b_0)\ge(3/2)\lambda h\). Since \(\pi(h)\ge c_4 h\), this yields \(D_{\mathrm{cond}}\ge c h^2\); Jensen gives \(D_{\mathrm{cond}}\le D=O(h^2)\). Thus the square-root exponent for this later quantity is also sharp even in the same exact-regression/variance class. This is a companion of the 2010 result, not a separately posed question.



## Related work and scope

The general principle of taking two successive states in a stationary reversible chain to form an exchangeable pair is classical. Neither this principle nor the square-root upper bound on the Kolmogorov distance is new. The latter is due to Stein (1986), Theorem III.1, and is also implicit in Shao's original Eqs. (2.17)–(2.18). Chen's 2021 survey, p. 1860, explicitly attributes the classical bound to Stein. The new ingredient is the nonuniform grid with exact first and second conditional moments, allowing the lower error scale in (2).

The question's author subsequently gave refined bounds with other conditions or error terms. Chen and Shao (2012), p. 14, Eq. (2.3), restate Stein's square-root bound, while their Theorem 2.1 requires a fourth-moment majorant and additional error terms. Shao and Zhang (2019), Theorem 2.1, include the term \(E|E(\Delta\Delta^*\mid W)|/\lambda\) for a symmetric dominating random variable \(\Delta^*\). Corollary 2.1 gives a bound in terms of the largest jump, and Corollary 2.2 gives the improved square-root bound involving \(E|E(\Delta^3\mid W)|/\lambda\). See pp. 3–4 of their 2017 preprint, arXiv:1710.01554v1. The constructed pairs meet both the required exact moment conditions and the normalization \(E|W|\le1\); the examples are consistent with those prior theorems. In particular, the prior bounded-jump theorem (Shao 2010, Eq. (2.21)) gives a correct order \(O(h)\) for these examples. An additional hypothesis \(\|\Delta\|_\infty\le C E|\Delta|^3/\lambda\) for a fixed \(C\) in the exact-regression and exact-variance class is sufficient for the linear bound by that theorem. This sufficient condition is an immediate application of prior work, not an additional new result.

Chen and Fang (2015) give an optimal third-moment bound for a specific random-permutation representation. That theorem uses structural conditions which an arbitrary reversible chain need not have. No earlier matching lower example was identified in the sources checked, but we make no absolute firstness claim. The result is a negative answer to the universal inequality in Open Question 1 and a sharp characterization of the *power of the cubic term* in the worst case, not a classification of all additional sufficient hypotheses.

## References

- [Shao, ICM 2010 (published 2011), Stein's Method, Self-normalized Limit Theory and Applications](https://doi.org/10.1142/9789814324359_0148), pp. 2325–2350.
- [Stein (1986), Approximate Computation of Expectations](https://books.google.com/books/about/Approximate_Computation_of_Expectations.html?id=6C2g7_-KnhsC), Lecture Notes–Monograph Series 7, Theorem III.1.
- [Chen and Shao (2012), Berry-Esseen Inequality for Unbounded Exchangeable Pairs](https://doi.org/10.1007/978-1-4614-1966-2_2), pp. 13–30.
- [Shao and Zhang (2019), Berry-Esseen bounds of normal and nonnormal approximation for unbounded exchangeable pairs](https://doi.org/10.1214/18-AOP1255); [arXiv:1710.01554v1](https://arxiv.org/abs/1710.01554v1).
- [Chen and Fang (2015), On the error bound in a combinatorial central limit theorem](https://doi.org/10.3150/13-BEJ569).
- [Chen (2021), Stein's method of normal approximation: Some recollections and reflections](https://doi.org/10.1214/21-AOS2083).

## AI Usage

OpenAI Dot developed the finite reversible-chain construction, the normalization estimates, and the manuscript.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked the argument, source formulation, and related work. No formal proof-assistant verification or human review is claimed.

# The counting function for triples with products near Fibonacci numbers (2013)

## Question and theorem

Let \(F_0=0,F_1=1,F_{n+2}=F_{n+1}+F_n\), and let
\[
\|t\|_F=\min_{n\ge0}|t-F_n|,\qquad
f(x)=\#\{a>b>c\ge1:\max(\|ab\|_F,\|ac\|_F,\|bc\|_F)\le x\}.
\]
The variables \(a,b,c\) are integers. Luca and Szalay (2013), [Section 4, p. 231](https://www.fq.math.ca/Papers1/51-3/LucaSzalay.pdf#page=4), conjectured that \(\log f(x)/\log x\to3/2\). Their Theorem 1.1 gave \(x^{3/2}\ll f(x)\le x^{2+o(1)}\).

**Theorem.** As \(x\to\infty\), \(f(x)\asymp x^{3/2}\).

## Proof

Throughout let \(x\ge9\). The \(\binom{\lfloor\sqrt{x}\rfloor}{3}\) triples selected from the positive integers at most \(\sqrt{x}\) qualify because their products are at most \(x\), and \(F_0=0\). This is the lower bound of Luca–Szalay.

For a qualifying triple, Luca–Szalay's earlier distance theorem (2013), quoted as Eq. (1.2) in the counting-function paper, gives
\[
\max(\|ab\|_F,\|ac\|_F,\|bc\|_F)>\exp(0.034\sqrt{\log a}).
\]
Thus \(\log a=O((\log x)^2)\). Each nearest Fibonacci center is at most \(a^2+x\). Binet's formula gives at most \(O((1+\log x)^2)\) possible indices, as in their Eq. (2.3).

For each product choose its nearest Fibonacci center (the smaller index in a tie); write \(U,V,W\) for the centers of \(ab,ac,bc\) respectively. This choice is nondecreasing as the input increases (the boundaries between consecutive distinct centers are their midpoints), hence \(U\ge V\ge W\). All errors are at most \(x\). Fibonacci growth, for example \(F_{n+2}\ge2F_n\) for \(n\ge1\), implies
\[
\sum_{n:F_n>3x}F_n^{-1/2}=O(x^{-1/2}).
\tag{1}
\]
Indeed the first index above \(3x\) has value above \(3x\), and each of the two parity subsequences then contributes a geometric series.

We distinguish the number of products larger than \(4x\).

**Case 1: \(ab\le4x\).** Here \(b\le2\sqrt{x}\), the number of \(c\)'s is at most \(b\), and the number of \(a\)'s at most \(4x/b\). Summing gives \(O(x^{3/2})\).

**Case 2: \(ab>4x\ge ac\).** Fix \(U>3x\). Since \(ab\asymp U\) and \(a>b\), \(b\ll\sqrt U\). Also \(c\le4x/a\ll xb/U\). For each \(b,c\), there are at most \(1+2x/b\) integers \(a\) satisfying \(|ab-U|\le x\). Therefore the count at this center is
\[
\ll \sum_{b\ll\sqrt U}\frac{xb}{U}(1+x/b)
\ll x+x^2/\sqrt U.
\]
There are \(O((1+\log x)^2)\) centers. Using (1), their total is \(O(x(1+\log x)^2+x^{3/2})=O(x^{3/2})\).

**Case 3: \(ac>4x\ge bc\).** Fix \(U,V>3x\) and put \(R=U/V\ge1\). Since \(ab=U+e_1\) and \(ac=V+e_2\), with \(|e_i|\le x\),
\[
b/c\asymp R,\qquad |b-Rc|=|be_2-ce_1|/V\ll xRc/V.
\]
The condition \(bc\le4x\) implies \(c\ll\sqrt{x/R}\). For each \(c\) the number of possible \(b\)'s is \(O(1+xRc/V)\), and for each pair the count of \(a\)'s is \(O(1+x/b)=O(1+x/(Rc))\). If the upper bound for \(c\) is below one there is nothing to count. Otherwise summing and using the elementary harmonic-sum bound,
\[
\begin{aligned}
\sum_{1\le c\ll\sqrt{x/R}}(1+xRc/V)(1+x/(Rc))
&\ll \sqrt{x/R}+(x/R)(1+\log x)+x^2/V\\
&\qquad +(x^2/V)\sqrt{x/R}\\
&\ll x(1+\log x)+x^{5/2}/\sqrt{UV}.
\end{aligned}
\]
The first term over all pairs of center indices gives \(O(x(1+\log x)^5)\). By (1) the second sums to \(O(x^{3/2})\).

**Case 4: \(bc>4x\).** All centers satisfy \(U\ge V\ge W>3x\). Put
\[
A=\sqrt{UV/W},\quad B=\sqrt{UW/V},\quad C=\sqrt{VW/U}.
\]
Thus \(A\ge B\ge C\), \(AB=U,AC=V,BC=W\). Write \(ab=U(1+\varepsilon_1)\), \(ac=V(1+\varepsilon_2)\), \(bc=W(1+\varepsilon_3)\). Then \(|\varepsilon_i|\le x/W<1/3\), and
\[
b=B\sqrt{(1+\varepsilon_1)(1+\varepsilon_3)/(1+\varepsilon_2)},\qquad
c=C\sqrt{(1+\varepsilon_2)(1+\varepsilon_3)/(1+\varepsilon_1)}.
\]
The factors are bounded above and below by absolute positive constants. Their derivatives are bounded when the three arguments \(1+\varepsilon_i\) lie in \([2/3,4/3]\). Hence \(b\asymp B,c\asymp C\), and
\[
|c-C|\ll Cx/W=x/B.
\]
Since \(c\ge1\), \(C\gg1\). This leaves \(O(1+x/B)\) possible \(c\)'s. Conditional on \(c\), the same ratio constraint from Case 3 gives \(|b-(U/V)c|\ll xB/V=xB/(AC)\), hence \(O(1+xB/(AC))\) possible \(b\)'s. For each pair, the count of \(a\)'s is \(O(1+x/B)\). The total for one box is
\[
\begin{aligned}
O((1+x/B)^2(1+xB/(AC)))
&=O(1+x/B+x^2/B^2+xB/(AC)+x^2/(AC)+x^3/(ABC))\\
&=O(x+x^3/\sqrt{UVW}).
\end{aligned}
\]
Here \(B^2\ge BC=W>3x\), \(AC=V>3x\), \(A\ge B\) and \(C\gg1\) control all lower-degree terms. Summing the first term over \(O((1+\log x)^6)\) index triples gives \(O(x(1+\log x)^6)\). By (1), the sum of the final terms is \(O(x^{3/2})\).

In every case the logarithmic terms \(x(1+\log x)^j\) with fixed \(j\) are \(O(x^{3/2})\) as \(x\to\infty\). The four cases therefore yield the upper bound \(f(x)=O(x^{3/2})\), proving the theorem.

The only non-elementary input is the established distance theorem of Luca–Szalay (2013). The result proves their exact logarithmic-exponent conjecture and the stronger matching order; it does not assert a multiplicative asymptotic constant.

## References

- F. Luca and L. Szalay, On the counting function of triples whose pairwise products are close to Fibonacci numbers, *Fibonacci Quarterly* 51(3), 228–232 (2013). [Paper](https://www.fq.math.ca/Papers1/51-3/LucaSzalay.pdf).
- F. Luca and L. Szalay, On the Fibonacci distances of ab, ac and bc, *Annales Mathematicae et Informaticae* 41, 137–163 (2013). [Paper record](https://publikacio.uni-eszterhazy.hu/2726/).

## AI Usage and Reviewers

OpenAI Dot's research agent discovered the counting argument. A separate OpenAI Dot mathematical reviewer independently checked the original question, index cutoff, all four counting cases, and geometric summation. No human peer review or Lean formalization is claimed.

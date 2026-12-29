# A counterexample to Raşa's shifted Bernstein log-convexity conjecture (2019)

**Abstract.** Raşa conjectured that the overlap of two binomial probability mass functions whose parameters differ by a fixed shift is log-convex in the first parameter. We show that this fails already for Bernstein polynomials of degree two, with shift $3/4$. A centered quartic identity exhibits the negative logarithmic curvature at the interior midpoint.

## The conjecture

For $n\ge1$ and $0\le k\le n$, write
$$
 b_{n,k}(x)=\binom nk x^k(1-x)^{n-k},\qquad 0\le x\le1,
$$
for the fundamental Bernstein polynomials. For $0\le r<1$, Raşa introduced
$$
 F_{n,r}(x)=\sum_{k=0}^n b_{n,k}(x)b_{n,k}(x-r),
 \qquad r\le x\le1.
$$
The conjecture is stated as follows.

> $F_{n,r}$ is a log-convex function.
 The question is Conjecture 2 of Problem 3 in the 2019 conference report ([Conference report (2019)](https://studmath.uken.krakow.pl/article/download/7952/7192/#page=22), p. 188), [PDF p. 22](https://studmath.uken.krakow.pl/article/download/7952/7192/#page=22), and appears with the same formula as Conjecture 6.2 in ([Raşa (2019)](https://doi.org/10.1007/s00025-019-1081-0), p. 8). We refute it with $n=2$ and $r=3/4$.

## Counterexample

Write
$$
 A=x(x-r),\qquad B=(1-x)(1-x+r).
$$
Since $\binom21=2$, the three summands in $F_{2,r}$ give
$$
 F_{2,r}(x)=A^2+4AB+B^2.
$$
Set
$$
 x_0=\frac{1+r}{2},\qquad t=x-x_0,\qquad c=\frac{1-r^2}{4}.
$$
The two products then become $A=c+t+t^2$ and $B=c-t+t^2$. Substituting yields the centered identity
$$
 F_{2,r}(x_0+t)=6(c+t^2)^2-2t^2.
$$
In particular
$$
 F_{2,r}(x_0)=6c^2,\qquad
 F_{2,r}'(x_0)=0,\qquad
 F_{2,r}''(x_0)=24c-4=2-6r^2.
$$
Take $r=3/4$; then $x_0=7/8$ is strictly inside $[3/4,1]$, and $c=7/64$. Consequently
$$
 F_{2,3/4}(7/8)=\frac{147}{2048},
 \qquad F_{2,3/4}''(7/8)=-\frac{11}{8}.
$$
The function is positive in a neighborhood of $7/8$, as is also clear from the original sum of positive products at interior points. Hence its logarithm is twice differentiable there, and
$$
 \left(\log F_{2,3/4}\right)''(7/8)
 =\frac{F_{2,3/4}''(7/8)}{F_{2,3/4}(7/8)}
   -\left(\frac{F_{2,3/4}'(7/8)}{F_{2,3/4}(7/8)}\right)^2
 =-\frac{2816}{147}<0.
$$
This violates convexity of the logarithm and disproves the conjecture. The same calculation gives a counterexample at the midpoint for every $1/\sqrt3<r<1$.

## Related results

The case $r=0$ reduces to the sum of squares of the Bernstein polynomials, whose log-convexity was established by Raşa and further proved by Alzer ([Raşa (2018)](https://doi.org/10.1007/s00025-018-0868-8); [Raşa (2019)](https://doi.org/10.1007/s00025-019-1081-0); [Alzer (2020)](https://doi.org/10.1007/s00025-020-1156-y)). The two other conjectures posed alongside the shifted overlap are distinct: Komisarski ([Komisarski (2020)](https://doi.org/10.1016/j.jmaa.2020.124107)) refuted Conjecture 6.1 and proved Conjecture 6.3; see also the correction of the symmetry condition in Conjecture 6.1 in ([Acu et al. (2020)](https://doi.org/10.3390/math8112056), Remark 7). Schubr ([Schubr (2026)](https://doi.org/10.5281/zenodo.25595968)) subsequently treated that corrected symmetric-convex problem. Acu and Raşa's 2025 survey ([Acu–Raşa (2025)](https://doi.org/10.65135/atsf.2025.3)) reviews related entropy and information-potential properties. None of these results is used in the counterexample above. The result concerns only the original shifted log-convexity conjecture.

## AI Usage
OpenAI Dot developed the degree-two counterexample and its proof.

## AI Reviewers
Two separate OpenAI Dot researchers independently checked the mathematical argument, exact original question and scoped prior work. The second performed a blind control review and independently derived the centered quartic identity used above. No human peer review or proof-assistant verification is claimed.

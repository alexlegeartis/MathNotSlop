# Bounded variation does not suffice for gluing absolutely continuous functions

Original [Question 7.11](https://arxiv.org/pdf/2308.04628v1#page=24). The answer is negative even when the restrictions are polynomials and the joined function has variation at most 3.

Let \(C\) be the standard Cantor staircase. In the \(i\)-th of the \(2^j\) basic Cantor intervals at stage \(j\), choose the left endpoint \(a_{ji}\) and the left endpoint \(b_{ji}\) of its removed middle third, indexed \(0\le i<2^j\). Thus \(C(a_{ji})=i/2^j\), \(C(b_{ji})=(i+1/2)/2^j\), and \(0<b_{ji}-a_{ji}\le3^{-j}\).

Put \(y_j=2^{-j-1}\), \(L=[0,1]\times\{0\}\), and
\[
\sigma_1=L\cup\bigcup_{j\ge1}\{(a_{ji},y_j):0\le i<2^j\},\qquad
\sigma_2=L\cup\bigcup_{j\ge1}\{(b_{ji},y_j):0\le i<2^j\}.
\]
They are compact and intersect exactly in \(L\). Define \(f=0\) on \(\sigma_1\) and \(f(x,y)=y\) on \(\sigma_2\). The restrictions are polynomials, agree on \(L\), and the joined function is continuous.

For any \(z=(x,y)\), \(w=(x',y')\) in \(\sigma=\sigma_1\cup\sigma_2\),
\[
|f(z)-f(w)|\le|C(x)-C(x')|+2|y-y'|.
\]
At a fixed positive level \(j\), a cross-color pair has function difference \(y_j\), and its Cantor coordinates are separated by at least \(y_j\). Within one color the difference is zero. At distinct levels the difference is at most \(\max(y,y')\le2|y-y'|\). On \(L\) both values are zero. Monotone ridge functions of range length one have Ashton--Doust variation at most one: integrate the strict crossing counts of parallel level lines against the one-dimensional Stieltjes measure, or use the norm-decreasing ridge projection from the one-dimensional variation algebra. Consequently \(\operatorname{var}(f;\sigma)\le3\), so \(f\in BV(\sigma)\).

For any polynomial \(p\) in two real variables let \(M\) bound its Lipschitz constant on the unit square. At height \(y_j\) follow the increasing horizontal list
\[
(a_{j0},y_j),(b_{j0},y_j),\ldots,(a_{j,2^j-1},y_j),(b_{j,2^j-1},y_j).
\]
Its variation factor is exactly one, since its polygonal path is a segment traversed monotonically. The contributions of just the successive within-pair differences give
\[
\begin{aligned}
\operatorname{var}(f-p;\sigma)
&\ge\sum_{i=0}^{2^j-1}\bigl|y_j-p(b_{ji},y_j)+p(a_{ji},y_j)\bigr|\\
&\ge2^j y_j-M\sum_i(b_{ji}-a_{ji})\\
&\ge\tfrac12-M(2/3)^j .
\end{aligned}
\]
Taking \(j\to\infty\) shows that the BV distance from \(f\) to every polynomial is at least \(1/2\). Since \(AC(\sigma)\) is their closure in the BV norm, \(f\notin AC(\sigma)\) and its distance to \(AC(\sigma)\) is at least \(1/2\).

The 2022 Doust–Leinert–Stoneham example does not have bounded variation, unlike this example. The exact quotation is from the 2023 public preprint; the paper appeared in 2025 (DOI 10.4064/sm230808-29-10). No claim on general Tietze extension. Independent OpenAI Dot review checked the mathematical mechanism and source.

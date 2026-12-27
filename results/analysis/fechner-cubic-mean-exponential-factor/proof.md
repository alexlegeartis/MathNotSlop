# The Exponential Factor in Fechner's Cubic Inequality (2014)

## Original question and theorem

Let \(I\) be a nonempty open real interval. [Fechner (2014), Problem 3, p. 153](https://ndl.ethernet.edu.et/bitstream/123456789/25255/1/Themistocles%20M.%20Rassias.pdf#page=159) considers a function \(f:I\to\mathbb R\) satisfying
\[
 f\left(\frac{x+y}{2}\right)^2 \frac{f(x)+f(y)}2
 \le \left(\frac{f(y)-f(x)}{y-x}\right)^3
 \qquad(x\ne y).
 \tag{1}
\]
He asks whether, under some regularity conditions, \(f(x)=e^x i(x)\) for a nondecreasing map \(i:I\to\mathbb R\).

**Theorem.** For a pointwise solution of (1), the following are equivalent: Lebesgue measurability; the Baire property; local boundedness; and monotonicity of \(i(x)=e^{-x}f(x)\). This answers the regularity-qualified question. It does not assert that unrestricted solutions are measurable or that every function with a nondecreasing exponential factor satisfies (1).

## Measurability implies local boundedness

Fix a compact subinterval \(K=[a,b]\subset I\). Choose positive-length compact intervals \(A,B\subset I\) with \(\max A<a\), \(\min B>b\), and a compact interval \(J\subset I\) containing all three. Put \(D=\operatorname{diam}J\). For \(M\ge1\) let \(E_M=\{t\in J:|f(t)|>M\}\). Finiteness and measurability give \(|E_M|\to0\), where bars here denote Lebesgue measure. Choose \(M\) so large that \(3|E_M|<\min(|A|,|B|)\).

Every \(x\in K\) admits a point \(y\) in each of \(A,B\) with
\[
 |f(y)|\le M,\qquad |f((x+y)/2)|\le M.
\]
Indeed the two exceptional sets have measures at most \(|E_M|\) and \(2|E_M|\), by the affine midpoint map.

With such \(y\in B\), if \(f(x)>M\) the left side of (1) is nonnegative and its right side negative, contradiction. Thus \(f(x)\le M\).

With such \(y\in A\), suppose \(f(x)=-T\), \(T>M\). Equation (1) yields
\[
 -M^2(T+M)/2
 \le f((x+y)/2)^2(f(y)-T)/2
 \le \left(\frac{-T-f(y)}{x-y}\right)^3
 \le -\frac{(T-M)^3}{D^3}.
\]
Hence \((T-M)^3\le D^3M^2(T+M)/2\). If \(T\ge2M\), then \(T^3/8\le3D^3M^2T/4\) and \(T^2\le6D^3M^2\). Thus every \(x\in K\) satisfies \(-M\max(2,\sqrt{6D^3})\le f(x)\le M\), including all exceptional point values.

## The Baire property implies local boundedness

A Baire-measurable real function on \(I\) is continuous relative to some dense \(G_\delta\) set \(G\). To see this, for each interval in a countable base of the real line choose an open set differing from its inverse image by a meagre set. Remove a meagre \(F_\sigma\) containing the union of the exceptions.

Fix \(t\in I\). Choose \(y_-<t<y_+\) with each \(y_\pm\) and \((t+y_\pm)/2\) in \(G\). Such choices exist because \(G\) and the inverse image of \(G\) under \(y\mapsto(t+y)/2\) are comeagre on each side.

Relative continuity gives open neighborhoods \(U_\pm\) of \(y_\pm\) and \(V_\pm\) of the corresponding midpoints such that \(|f|\le M\) throughout their intersections with \(G\) for one finite \(M\ge1\). Shrink the neighborhoods and choose \(W\) containing \(t\) so \(y<x<z\), \((x+y)/2\in V_-\), \((x+z)/2\in V_+\) for all \(x\in W,y\in U_-,z\in U_+\), with all neighborhoods inside a compact interval \(J\subset I\).

For every \(x\in W\), the Baire theorem yields \(y\in U_-\cap G\) and \(z\in U_+\cap G\) whose midpoints with \(x\) lie in \(G\). The previous elementary upper and lower estimates with common \(M\) and \(D=\operatorname{diam}J\) give the same pointwise bound throughout \(W\). Hence \(f\) is locally bounded.

## Local boundedness implies monotonicity

On a compact nondegenerate subinterval \(K\subset I\), choose \(M\) bounding \(|f|\) everywhere. The left side of (1) is at least \(-M^3\). Taking real cube roots gives \(f(y)-f(x)\ge-M(y-x)\) for \(x<y\) in \(K\). Thus \(v=f+Mx\) is pointwise nondecreasing. The function \(f\) is of bounded variation and differentiable almost everywhere. At each interior differentiability point \(x\), let \(y\to x\) in (1). We obtain \(f'(x)^3\ge f(x)^3\), hence \(f'(x)\ge f(x)\) almost everywhere.

In distributional derivatives on \(\operatorname{int}K\),
\[
 Df=f'\,dx+\nu,\qquad \nu\ge0\text{ singular},
\]
because \(Dv\ge0\) and subtracting \(Mdx\) affects only the absolutely continuous part. The product rule for functions of bounded variation gives
\[
 D(e^{-x}f)=e^{-x}(Df-f\,dx)\ge0.
\]
Consequently \(i=e^{-x}f\) is almost everywhere equal to a nondecreasing function. Its one-sided limits coincide with those of that representative. Moreover the actual pointwise monotonicity of \(v\) ensures \(f(x-)\le f(x)\le f(x+)\), hence \(i(x-)\le i(x)\le i(x+)\). For interior \(x<y\),
\[
 i(x)\le i(x+)\le i(y-)\le i(y).
\]
Exhaust \(I\) by compact subintervals to obtain pointwise monotonicity everywhere.

Conversely, if \(i\) is monotone, it is Borel measurable and locally bounded, and \(f=e^x i\) is measurable, Baire-measurable and locally bounded. All four assertions are equivalent.

## Related Work

Fechner's [2008 paper](https://dml.cz/handle/10338.dmlcz/119761) and [2010 work](https://doi.org/10.1007/s10474-010-9153-3) address related inequalities. His 2014 chapter poses the cubic inequality as a distinct question following a positive theorem for a linear Simpson-type expression. The full relevant pages of the [2012 chapter](https://doi.org/10.1007/978-3-0348-0249-9_18) could not be inspected in our priority search. Targeted searches did not locate an earlier exact answer to (1) under these hypotheses. The proof uses classical bounded-variation theory and elementary measure/category regularization.

## AI Usage and Reviewers

OpenAI Dot developed the argument and exposition. An independent OpenAI Dot mathematical reviewer checked the source and proof. No human peer review or Lean formalization is claimed.

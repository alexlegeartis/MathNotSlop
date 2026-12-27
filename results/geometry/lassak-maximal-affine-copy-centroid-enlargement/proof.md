# A Strict Improvement of the Centroid Enlargement Bound (1998)

## Original question
All convex bodies here are compact, convex, and have nonempty interior. The support function of \(K\) is \(h_K(u)=\max_{x\in K}\langle u,x\rangle\). In Proposition 1, Lassak ([1998, p. 67](https://doi.org/10.1023/A:1005055415136)) ([full article](https://www.academia.edu/115993970/Approximation_of_Convex_Bodies_by_Centrally_Symmetric_Bodies)) proves that if \(K\) is an affine image of \(D\) of maximum possible volume contained in \(C\), and \(g\) is the centroid of \(K\), then \(C\subset g+d^2(K-g)\). Immediately afterwards he asks:
> “The question remains how to lessen the value \(d^2\) in Proposition 1.”
> Lassak, p. 67.

The maximal-volume image \(K\) is fixed. The question is not the independent optimization of an affine image for a Banach–Mazur type distance.

## Theorem
For every \(d\ge3\), put
\[
 \eta=(8d^3)^{-d},\qquad \varepsilon_d=\eta^2/16 .
\]
For every pair of convex bodies \(C,D\subset\mathbb R^d\) and every affine image \(K\) of \(D\) of maximal volume contained in \(C\), with centroid \(g\),
\[
 C\subset g+(d^2-\varepsilon_d)(K-g).
\]
In dimension two the factor \(4\) is optimal, and in dimension one the optimal factor is \(1\).


## The rank-one estimate
The assertion is affine invariant. Translate so that the centroid of \(K\) is zero. It suffices to bound the support of \(C\) in each nonzero linear functional \(\ell\), normalized by \(\max_K\ell=1\). Write \(\min_K\ell=-a\) with \(a>0\), and choose \(p\in K\) attaining this minimum. Choose \(r\in C\) maximizing \(\ell\), and put \(m=\ell(r)\ge1\).

For \(0<\lambda\le1\), consider the affine map
\[
 T_\lambda(x)=\lambda x+(1-\lambda)
 \bigl((1-\theta(x))p+\theta(x)r\bigr),
 \qquad \theta(x)=\frac{\ell(x)+a}{1+a}.
\]
Since \(0\le\theta(x)\le1\) on \(K\), the image is in \(C\). Its positive determinant is
\[
 \lambda^{d-1}\left(\lambda+(1-\lambda)
                   \frac{m+a}{1+a}\right).
\]
Maximality of \(K\) bounds this determinant by \(1\) for every \(\lambda\). Substitute \(\lambda=1-h\) for \(h\downarrow0\). The coefficient of \(h\) is \((m+a)/(1+a)-d\), which cannot be positive. Thus
\[
 m\le d+(d-1)a .\tag{1}
\]

## A nearly extremal centroid produces a large cone
Use affine height \(t=(\ell+a)/(1+a)\), with \(p\) at height zero and the opposite support at height one. Choose horizontal coordinates with \(p=(0,0)\) and denote the horizontal sections of \(K\) by \(K_t\). For \(0<s<t<1\), convexity with \(p\) gives \(t^{-1}K_t\subset s^{-1}K_s\). Consequently
\[
 b(t)=\frac{\operatorname{vol}_{d-1}(K_t)}{t^{d-1}}
\]
is nonincreasing. The height distribution under uniform volume on \(K\) has density proportional to \(t^{d-1}b(t)\), with mean \(a/(1+a)\).

For \(y\ge0\) let \(S(y)=\sup\{t\in(0,1):b(t)>y\}\), with empty supremum zero. The layer-cake representation is \(b(t)=\int_0^\infty\mathbf{1}_{\{t<S(y)\}}\,dy\) for almost every \(t\). By Fubini, the constant
\[
 Z=\int_0^\infty S(y)^d\,dy
   =d\int_0^1 t^{d-1}b(t)\,dt
\]
is positive and finite. For expectation with respect to the probability measure \(S(y)^d\,dy/Z\) we obtain
\[
 \frac{a}{1+a}=\frac{d}{d+1}\mathbb E S.
\]
In particular \(a\le d\). Write
\[
 \delta=1-\mathbb E S=\frac{d-a}{d(a+1)}.
\]

Set \(t_0=1-\eta/(4d)\) and let \(Q\) be the convex hull of \(p\) and the section at height \(t_0\). This cone is contained in \(K\). Its relative volume satisfies
\[\begin{aligned}
 \frac{\operatorname{vol}Q}{\operatorname{vol}K}
 &=\frac{t_0^d b(t_0)}{Z}
 \ge t_0^d\mathbb P(S>t_0) \\
 &\ge t_0^d\left(1-\frac{\delta}{1-t_0}\right).
 
\end{aligned}\tag{2}\]
Indeed \(S\le1\), and the set of \(y\) with \(S(y)>t_0\) has length at most \(b(t_0)\) by monotonicity of \(b\). The final inequality is Markov's inequality for \(1-S\).

Suppose \(m\ge d^2-\varepsilon_d\). From (1),
\(a\ge d-\varepsilon_d/(d-1)\), hence
\[
 \delta\le\frac{\varepsilon_d}{d(d-1)}
 \le\frac{\eta^2}{16d}.
\]
Then \(\delta/(1-t_0)\le\eta/4\) and \(t_0^d\ge1-\eta/4\) by Bernoulli's inequality. Equation (2) gives
\[
 \operatorname{vol}Q\ge (1-\eta/2)\operatorname{vol}K.
 \tag{3}
\]

## Reversing the cone
Now take an affine normalization in which \(B\subset K\subset dB\), where \(B\) denotes the Euclidean unit ball, by John's theorem (John 1948). Carry along \(p,r,Q\) and the affine height function without changing their height values.

For each Euclidean unit direction \(u\) let \(\Delta=h_K(u)-h_Q(u)\). If \(\Delta>0\), take \(v\in K\) with \(\langle u,v\rangle=h_K(u)\) and put \(\alpha=\Delta/(2d)\in(0,1]\). The ball \((1-\alpha)v+\alpha B\) lies in \(K\) and in the cap \(\{x:\langle u,x\rangle\ge h_Q(u)\}\), because \(h_K(u)+1\le2d\). Its intersection with \(Q\) has volume zero. Thus
\[
 \frac{\operatorname{vol}(K\setminus Q)}{\operatorname{vol}K}
 \ge \left(\frac{\Delta}{2d^2}\right)^d.
\]
Using (3) and the value of \(\eta\) yields \(\Delta\le2d^2\eta^{1/d}=1/(4d)\). Because \(h_K(u)\ge1\), the support-function characterization of inclusion gives
\[
 (1-1/(4d))K\subset Q .\tag{4}
\]
The dilation in (4) is about the John center, used here only for the intermediate construction.

The height of \(r\) is \(t_r=(m+a)/(1+a)\). Since \(a\le d\) and \(m\ge d^2-\varepsilon_d>1\),
\[
 t_r\ge d-\frac{\varepsilon_d}{d+1}>t_0 .
\]
Let \(A\) be the affine transformation fixing the hyperplane of height \(t_0\) pointwise and sending \(p\) to \(r\). It maps \(Q\) exactly onto the convex hull of \(r\) and the same base section, which is contained in \(C\). Its absolute determinant is \((t_r-t_0)/t_0\). Applying \(A\) to (4), we find an affine image of \(K\) contained in \(C\) with volume ratio at least
\[\begin{aligned}
 \left(1-\frac{1}{4d}\right)^d\frac{t_r-t_0}{t_0}
 &\ge\frac34\left(d-1-\frac{\varepsilon_d}{d+1}\right)\\
 &>1.
\end{aligned}\]
Here we used Bernoulli's inequality, \(t_0\le1\), \(d\ge3\), and \(\varepsilon_d<1\). This contradicts maximality. Thus \(m<d^2-\varepsilon_d\) for all normalized functionals \(\ell\), proving the claimed inclusion about the original centroid.

## The low-dimensional endpoints
For \(d=2\) take \(C=[0,1]^2\) and \(K=\operatorname{conv}(0,e_1,e_2)\). The triangle \(K\) has maximum possible area among triangles in \(C\): absolute doubled area is separately convex in each vertex, so a maximum occurs with all three vertices among the square's vertices and is at most \(1\). Its centroid is \((1/3,1/3)\). Along the functional \(x_1+x_2\), the maximum over \(C\) exceeds the centroid value by \(4/3\), whereas the maximum over \(K\) exceeds it by \(1/3\). Thus any centroid enlargement containing \(C\) has factor at least \(4\). Lassak's upper bound proves equality. In dimension one, a maximal-length affine image of an interval in another interval is the whole containing interval.

## Related Work
The starting centroid bound and the volume-stretching principle are due to Lassak ([Lassak 1998](https://doi.org/10.1023/A:1005055415136)); the affine normalization is due to John (John 1948). Lassak's 1998 paper credits his 1992 announcement for its symmetric-inscribed-body theorem. The 1992 text could not be inspected, so we use the explicit arbitrary-body question on p. 67 of the 1998 article. The argument here strengthens its general maximal-volume-copy bound via the cone approximation in (3) and the reversal construction. Targeted searches did not locate an earlier exact improvement under these same hypotheses. We neither determine the optimal factor for \(d\ge3\) nor address the adjacent questions about independently optimized distances or pairs of symmetric bodies.

## AI Usage
OpenAI Dot developed the argument and prepared the exposition.
## AI Reviewers
An independent OpenAI Dot mathematical reviewer checked the source and proof, including the rank-one determinant, height distribution, cap-volume estimate, and affine cone reversal. No human peer review or Lean formalization is claimed.

## References

- Marek Lassak. *Approximation of Convex Bodies by Centrally Symmetric Bodies*. Geometriae Dedicata 72(1), 63–68 (1998). [DOI](https://doi.org/10.1023/A:1005055415136).
- Fritz John. *Extremum Problems with Inequalities as Subsidiary Conditions*. In Studies and Essays Presented to R. Courant on His 60th Birthday, Interscience, New York, 187–204 (1948).

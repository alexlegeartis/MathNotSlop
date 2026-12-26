# Complex projection equality is weaker than real projection equality (2016)

Status: Proof (refutation of the converse). ★★★★

[Original question: Dorrek–Schuster, Example 5.2(e), p.29 (2016)](https://arxiv.org/pdf/1608.03768v1#page=30), published JFA 2017 [DOI](https://doi.org/10.1016/j.jfa.2017.06.003).

Complex-line projection areas matching complementary complex hyperplane volumes need not match all real complementary projections of the same pair. In complex dimension at least 3 a Minkowski sum of a Euclidean ball and disk gives an exact all-parameter counterexample through an L² support function, with a strictly positive integral area discrepancy. Smooth positive-curvature near-ball counterexamples follow by thin-ellipsoid approximation. In complex dimension 2 the converse holds for every pair via the antiunitary complement.

Proof: [note.tex](note.tex) · [PDF](note.pdf). Explicitly no claim about a different real projection partner or the equality of closed classes.

AI usage and independent AI reviewer declared in the note. Literature and full official Left to Solve (90,934 rows) checked 26 December 2026, no exact match found; no absolute priority claim.

Part of [SLOP](https://mathnotslop.github.io/overview/).

## Proof of the counterexample

Write $N=2n$, $m=N-2$. Choose a complex line $A$, its unit disk $D$, and $\varepsilon>0$. Set $L=B^N+\varepsilon D$. For unit $u$, put $q(u)=|P_{A^\perp}u|$. Projection of $D$ to $H_u=(\mathbb C u)^\perp$ is a complex disk of radius $q(u)$, so integration over planar fibers gives

$$
V_m(L|H_u)=\pi\int_{B^{m-2}}(\sqrt{1-|y|^2}+\varepsilon q(u))^2dy.
$$

Extend the square root of the integral homogeneously as a support function $h_K(x)$ by replacing its first summand by $\sqrt{1-|y|^2}|x|$ and $q(u)$ by $q(x)$. The $L^2$ triangle inequality proves sublinearity; positivity and complex phase invariance give a full-dimensional complex convex body $K$. Its complex line projection is a disk of radius $h_K(u)$, proving the complex relation.

Let $a=\kappa_m/\pi$, $b=\kappa_{m-1}$, $c=\kappa_{m-2}$, so $4ac>b^2$ by strict Cauchy–Schwarz on the nonconstant function $\sqrt{1-|y|^2}$ in dimension $m-2>0$. For $E=\operatorname{span}_{\mathbb R}(e,f)$ with unit $e\in A,f\in A^\perp$, $L|E^\perp=B^m+\varepsilon[-ie,ie]$ has volume $\pi a+2\varepsilon b$, whereas the projected support of $K$ on $E$ is $H(\theta)=\sqrt{a+b\varepsilon|\sin\theta|+c\varepsilon^2\sin^2\theta}$. The standard planar area formula (valid by smooth approximation for this Lipschitz support function) gives exactly

$$
V_2(K|E)-V_m(L|E^\perp)
=\frac{\varepsilon^2(4ac-b^2)}8\int_0^{2\pi}\frac{\cos^2\theta}{a+b\varepsilon|\sin\theta|+c\varepsilon^2\sin^2\theta}d\theta>0.
$$

The full note also proves the converse in complex dimension two via the antiunitary map $J(z_1,z_2)=(-\overline z_2,\overline z_1)$, and obtains smooth near-ball refutations by thin-ellipsoid approximation and analyticity in the Minkowski parameter. See note.tex for the complete details.


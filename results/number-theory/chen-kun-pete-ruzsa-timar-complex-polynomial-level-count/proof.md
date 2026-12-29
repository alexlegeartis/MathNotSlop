# Complex polynomial level counts in bidegree (2,3) (2002)

Alexey Kravatskiy

Research led by OpenAI Dot.

Chen, Kun, Pete, Ruzsa and Timár, [Prime values of reducible polynomials, II](https://www.impan.pl/shop/publication/transaction/download/product/83832#page=10), Acta Arithmetica 104 (2002), 117–127, Section 4 concluding remark, p. 126, ask whether the elementary upper bound $2(d+e)$ for the number of complex points $z$ with $g(z)=\pm1$ or $h(z)=\pm1$ and $g(z)h(z)>1$ real is attained in general. They report six points in bidegree $(2,3)$ and suggest Bézout's theorem.

> whether the maximal number of possible complex $x_i$'s is equal to the trivial upper bound $2(\deg g+\deg h)$.

## Related Work

Statement 4.1 of Chen et al. supplies the real bound used below. The separate prime-value conjecture and [Bonciocat's resultant criteria (2025)](https://arxiv.org/abs/2311.18568v2) concern a different question.

**Theorem.** Equality requires both degrees to be even. In bidegree $(2,3)$ the exact maximum is seven.

**Proof.** Equality requires all four level polynomials to have simple roots, their root sets to be disjoint, and every root to satisfy the condition. At roots of $g+1$ the values $h-1$ are negative; at roots of $g-1$ they are positive. At roots of $h-1$ the values $g$ are greater than one. The two usual root-product expressions for resultants give
$$
\frac{\operatorname{Res}(g+1,h-1)}{\operatorname{Res}(g-1,h-1)}
=\frac{\prod_{g(\alpha)=-1}(h(\alpha)-1)}{\prod_{g(\alpha)=1}(h(\alpha)-1)}
=\prod_{h(\beta)=1}\frac{g(\beta)+1}{g(\beta)-1}.
$$
The first expression has sign $(-1)^d$ and the last is positive. Therefore $d$ is even; symmetry gives the same conclusion for $e$.

For bidegree $(2,3)$ normalize $g(z)=z^2+c$ by an invertible complex affine change. Both polynomials must be real at all good points, so these points satisfy
$$U(x,y)=2xy+\operatorname{Im}c=0,\qquad V(x,y)=\operatorname{Im}h(x+iy)=0.$$
The leading homogeneous part of $V$ is $A(3x^2y-y^3)+B(x^3-3xy^2)$, where $A+iB\ne0$ is the leading coefficient of $h$. This cannot be divisible by $xy$. When $\operatorname{Im}c\ne0$, $U$ is irreducible over $\mathbb C$, since comparison of coefficients rules out two affine linear factors, and $U$ cannot divide $V$. When $\operatorname{Im}c=0$ and neither coordinate axis divides $V$, there is likewise no common component. In both cases Bézout bounds the number of distinct affine common zeros by six.

Otherwise $c$ is real and a coordinate axis divides $V$. Rotate by $i$ if necessary to make this the real axis. Now both $g$ and $h$ have real coefficients, with $g(z)=\pm z^2+c$. Statement 4.1 of the original paper gives at most five good points on the real axis. Any other good point lies on the imaginary axis; writing $h(z)=az^3+bz^2+uz+v$ shows that $\operatorname{Im}h(iy)=-ay^3+uy$ vanishes at at most two nonzero real values of $y$. This proves the upper bound seven.

For equality take
$$g(z)=z^2+9/10,\qquad h(z)=z^3+3z^2+(19/10)z+67/50.$$
At $\pm1/\sqrt{10}$ we have $g=1$, $h=41/25\pm2/\sqrt{10}>1$. At $\pm i\sqrt{19/10}$ we have $g=-1$, $h=-109/25<-1$. In addition $h(x)-1$ takes the respective values $-134/25,11/25,-1/250,16/25-2/\sqrt{10}$ at the increasing arguments $-3,-1,-2/5,-1/\sqrt{10}$. The final value is positive by squaring. Three roots occur in the successive open intervals; each has $h=1$, $g>1$. These seven distinct points attain the bound. ∎

The original real bound and the authors’ six-point example answering Nándor Simányi’s question about the complex analogue of their real bound are not new. No formula for the optimum in every other bidegree is asserted, and the original paper's separate prime-value conjecture is not addressed.

## AI Usage and AI Reviewers

An independent OpenAI Dot reviewer checked the mathematical argument, original question and related literature.

Related but distinct: [Bonciocat, Irreducibility criteria for pairs of polynomials whose resultant is a prime number, arXiv:2311.18568v2](https://arxiv.org/abs/2311.18568v2).

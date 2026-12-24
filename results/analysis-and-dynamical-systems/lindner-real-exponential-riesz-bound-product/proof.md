# The conjecture

For a real-frequency exponential Riesz sequence $\Phi=(e^{i\lambda_n t})_{n\in\mathbb Z}$ on $(-\sigma,\sigma)$, let $A_{\rm opt}(\Phi)$ and $B_{\rm opt}(\Phi)$ be the optimal lower and upper constants for $$A\sum_n|c_n|^2\le \int_{-\sigma}^{\sigma}
       \left|\sum_n c_ne^{i\lambda_n t}\right|^2dt\le B\sum_n|c_n|^2$$ for every finitely supported complex sequence $c$. In [@lindner2000 §4, question 2, p. 559], Lindner asks for the best product bound when frequencies have imaginary parts bounded by $\tau$, and explicitly conjectures $C_{\rm opt}(\pi,0)=4\pi^2$. We resolve the stated real-frequency conjecture for every $\sigma>0$, not the more general $\tau>0$ problem.

::: theorem
**Theorem 1**. *For real frequencies the sharp universal bound is $$C_{\rm opt}(\sigma,0)=8\sigma^2.$$ The supremum is not attained by any Riesz sequence.*
:::

::: proof
*Proof.* Normalize first to $\sigma=\pi$ and use the probability measure $dt/(2\pi)$; write $a,b$ for the normalized optimal constants. The functions have unit norm, so $a\le1\le b$. Their Gram entries are $$G_{jk}=\frac{\sin(\pi(\lambda_j-\lambda_k))}
                    {\pi(\lambda_j-\lambda_k)}\quad(j\ne k),
 \qquad G_{jj}=1.$$ The uniform gap $\delta=\inf_{j\ne k}|\lambda_j-\lambda_k|$ is strictly positive: otherwise the smallest eigenvalue of a two-frequency Gram submatrix tends to zero, contradicting $a>0$.

Montgomery and Vaughan's uniform-gap Hilbert inequality [@mv1974 Theorem 1(i)] bounds the absolute value of $\sum_{j\ne k}u_j\overline{u_k}/(\lambda_j-\lambda_k)$ by $\pi\delta^{-1}\sum_j|u_j|^2$. Apply it to the two coefficient vectors $u_j=c_j e^{\pm i\pi\lambda_j}$ and subtract the forms divided by $2\pi i$. This gives $$|c^*(G-I)c|\le\delta^{-1}\|c\|_2^2,
 \qquad b\le1+\delta^{-1}.$$ If $0<\delta<1$, two-frequency testing and continuity give $$a\le1-\frac{\sin(\pi\delta)}{\pi\delta}\le\delta.$$ For the last inequality put $x=\min(\delta,1-\delta)\le1/2$. Then $\sin(\pi x)\ge\pi x-(\pi x)^3/6\ge\pi x(1-x)$, since $\pi^2x\le\pi^2/2<6$. Thus $ab\le1+\delta<2$. For $\delta>1$, the upper bound and $a\le1$ give $ab<2$ as well. If $\delta=1$, $ab\le2$. Equality would require $a=1$ and $b=2$; but $a=1$ and unit diagonal force every off-diagonal entry to vanish by two-frequency testing, whence $b=1$. In every case $ab<2$.

For sharpness, take $\lambda_n=dn$ with $1<d<2$. For the trigonometric polynomial $Q(s)=\sum_n c_ne^{ins}$ the normalized integral after substitution is $$\frac{1}{2\pi d}\int_{-\pi d}^{\pi d}|Q(s)|^2ds
 =\frac{1}{2\pi d}\int_{-\pi}^{\pi}w_d(s)|Q(s)|^2ds,$$ where the folded multiplicity $w_d$ takes values $1$ and $2$ on sets of positive measure. Parseval gives $\sum_n|c_n|^2=(2\pi)^{-1}\int_{-\pi}^{\pi}|Q(s)|^2ds$. Density of trigonometric polynomials in $L^2(-\pi,\pi)$, approximating the indicators of the two multiplicity regions, proves that $a=1/d$ and $b=2/d$. Hence $ab=2/d^2\to2$ as $d\downarrow1$.

Restoring the unnormalized measure multiplies both bounds by $2\pi$, giving $C_{\rm opt}(\pi,0)=8\pi^2$. The change $t=\sigma s/\pi$ scales both bounds by $\sigma/\pi$ and maps real-frequency sequences bijectively, proving the general result. ◻
:::

The sharpness construction here increases the spacing of the lattice frequencies; their densities approach that of the orthogonal basis, but the associated folded integration interval retains a positive-measure double-covered region. This accounts for the discontinuity of the optimal upper bound as $d\downarrow1$. The proof uses the classical Montgomery--Vaughan estimate, rather than a new general Hilbert inequality.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the bound and the sharp lattice examples using the original conjecture and the classical uniform-separation inequality.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked the original Riesz-bound question, normalization, two-frequency test, and exact sharpness construction.

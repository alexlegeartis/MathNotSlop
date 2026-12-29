# Gautschi–Leopardi's largest-zero conjecture (2007)

Alexey Kravatskiy

Research led by OpenAI Dot

## The conjecture

For $\alpha>0$, let $\cos\Theta_n$ be the largest zero of $P_n^{(\alpha,\alpha-1)}$, where $0<\Theta_n<\pi$.

> Does $\Theta_1<2\Theta_2$ imply $n\Theta_n<(n+1)\Theta_{n+1}$ for all $n\ge1$? *Gautschi and Leopardi (2007), Conjecture 1 (Gautschi and Leopardi 2007).*

#### Theorem.

The implication holds. In particular, the comparisons hold in every degree if and only if $\alpha>\alpha_0$, where $\alpha_0$ is the unique positive solution of $$\alpha_0(2\alpha_0+3+2\sqrt{2\alpha_0+4})=1.$$ This is the threshold specified in the original paper.

## Proof

The first two largest zeros are $x_1=-1/(2\alpha+1)$ and $x_2=1/(1+\sqrt{2\alpha+4})$ (Gautschi and Leopardi 2007, Eq. (2.3)). Since $0<\Theta_2<\pi/2$, the first comparison is equivalent to $x_1>2x_2^2-1$, or $\alpha(2\alpha+3+2\sqrt{2\alpha+4})>1$. The left side increases strictly from zero to infinity. At $\alpha=0.134$ it is less than $0.134\cdot7.4<1$, since $\sqrt{4.268}<2.066$. In particular $\alpha_0>0.134$.

Write $t_n=n\Theta_n$ and put $$u_n(t)=\left(\sin\frac{t}{2n}\right)^{\alpha+1/2}
        \left(\cos\frac{t}{2n}\right)^{\alpha-1/2}
            P_n^{(\alpha,\alpha-1)}\left(\cos\frac{t}{n}\right).$$ Its first positive zero is $t_n$. The Jacobi equation in $\vartheta=t/n$ has first-derivative coefficient $\big((2\alpha+1)\cot(\vartheta/2)-(2\alpha-1)\tan(\vartheta/2)\big)/2$ and zeroth-order coefficient $n(n+2\alpha)$. Eliminating the first derivative and rescaling gives $u_n''+V_nu_n=0$, where, for the purpose of comparing coefficients, we extend to real $N\ge2$ by setting $$V_N(t)=(1+\alpha/N)^2+\frac{A\csc^2 z+B\sec^2 z}{4N^2},
 \qquad
 z=\frac{t}{2N},\quad A=\frac14-\alpha^2,\quad
 B=\frac14-(\alpha-1)^2 .$$ For $0<t\le t_n$ and $n\le N\le n+1$, we have $z\le\Theta_n/2\le\Theta_2/2<\pi/4$ by interlacing. Differentiation at fixed $t$ gives $$\begin{aligned}\partial_N V_N&=-\frac{2\alpha N+2\alpha^2+
              (A C(z)+B D(z))/2}{N^3},
 \\ C(z)&=\csc^2 z(1-z\cot z),,\qquad D(z)=\sec^2 z(1+z\tan z).\end{aligned}$$ The two functions are positive and increasing on $(0,\pi/4]$. For $D$ this follows factor by factor. The sign of $C'$ is the sign of $z(1+3\cot^2 z)-3\cot z$, which is positive since $$\frac{d}{du}\left(\arctan u-\frac{3u}{3+u^2}\right)
   =\frac{4u^4}{(1+u^2)(3+u^2)^2},
 \qquad u=\tan z.$$ In particular $C(z)+D(z)\le C(\pi/4)+D(\pi/4)=4$. If $\alpha\ge1/2$, both $A,B\ge-\alpha^2$, so the numerator of $-\partial_N V_N$ is at least $2\alpha N>0$. If $0.134\le\alpha<1/2$, then $A\ge0$, $B\ge-1/2$, and $x_2\ge x_2|_{\alpha=1/2}=\cos(2\pi/5)$, so $z\le\pi/5$. Using $\cos^2(\pi/5)>0.65$, $\tan(\pi/5)<0.73$, and $\pi<22/7$ gives $D(z)\le D(\pi/5)<9/4$. The numerator is therefore greater than $4(0.134)+2(0.134)^2-9/16>0$. Thus $V_n(t)>V_{n+1}(t)$ on $0<t\le t_n$ whenever $n\ge2$ and $\alpha\ge0.134$.

The regular solutions satisfy $u_j(t)=c_jt^{\alpha+1/2}(1+O(t^2))$ with $c_j>0$, with differentiable even factors after extracting the power. Hence $W=u_n'u_{n+1}-u_nu_{n+1}'$ tends to zero at $t=0$. Until the first zero of either solution, $$W'=(V_{n+1}-V_n)u_nu_{n+1}<0.$$ If $t_{n+1}\le t_n$, then at $t_{n+1}$ we would have $W=-u_nu_{n+1}'\ge0$, a contradiction. So $t_n<t_{n+1}$. This proves all comparisons for $n\ge2$ when the first one holds.

## Related Work

Gautschi (Gautschi 2008) gives counterexamples to the separate general-parameter conjecture, outside the parameter line treated here, and establishes the desired monotonicity on our line for sufficiently large degrees. His later chapter (Gautschi 2011, sec. 2.1) reports computational evidence on the largest-zero problem. We address only Conjecture 1 of the 2007 paper.

Castillo and Rafaeli (2026, Theorem 2.1) prove an increasing affine-scale ordering of all Jacobi zeros on a parameter strip; their unshifted result includes the adjacent-parameter range $1/2\le\alpha\le3/2$. More generally, Schubr (2026, Theorem 1.1 and Corollary 1.3), in a preprint published on 10 December 2026, proves that for Jacobi parameters $a,b>-1$, writing $T_n$ for the scaled first zero, the inequalities $T_1<T_2<T_3<\cdots$ hold if and only if $a+b+1\ge0$ and $T_1<T_2$. Taking $a=\alpha$, $b=\alpha-1$ gives $a+b+1=2\alpha>0$, so this result encompasses Conjecture 1 in its entirety. In particular, it predates the posting of this note on 22 December 2026. Schubr uses a more general differential-equation comparison with three parameter regimes; the argument above uses the adjacent-parameter restriction to estimate the rescaled potential directly. The present note is an alternative proof, not a first resolution of the conjecture.

## AI Usage

OpenAI Dot developed the rescaled Jacobi comparison, obtained uniform bounds on the two trigonometric terms, and proved the singular-endpoint Wronskian comparison. The proof does not rely on numerical root estimates.

## AI Reviewers

An independent OpenAI research agent checked the original question, the Jacobi normal form, the exact threshold and bounds, the Wronskian argument, and the distinction from the 2008 and 2011 papers.

A subsequent independent OpenAI Dot review verified the exact overlap with Schubr's earlier result and independently recomputed the three rational Bernstein certificates used in that paper.

Gautschi, Walter. 2008. “On a Conjectured Inequality for the Largest Zero of Jacobi Polynomials.” *Numerical Algorithms* 49: 195–98. <https://doi.org/10.1007/s11075-008-9207-6>.

———. 2011. “Experimental Mathematics Involving Orthogonal Polynomials.” In *Approximation and Computation*, edited by Walter Gautschi, Giuseppe Mastroianni, and Themistocles M. Rassias, 42:117–34. Springer Optimization and Its Applications. Springer. <https://doi.org/10.1007/978-1-4419-6594-3_9>.

Gautschi, Walter, and Paul Leopardi. 2007. “Conjectured Inequalities for Jacobi Polynomials and Their Largest Zeros.” *Numerical Algorithms* 45: 217–30. <https://doi.org/10.1007/s11075-007-9067-5>.

Castillo, K., and F. R. Rafaeli. 2026. “Affine Scaling of Jacobi Zeros: Sharp Orderings Beyond Gautschi's Conjectures.” [arXiv:2608.08258v1](https://arxiv.org/abs/2608.08258v1).

Schubr, Scott. 2026. “Scaled Jacobi Polynomials up to Their First Zero: The Gautschi–Leopardi Conjectures 4 and 5.” Luminary Research Archive, edition 1, 10 December 2026. [doi:10.5281/zenodo.25039557](https://research.luminaryoddities.org/LO-2026-0557/v/1).

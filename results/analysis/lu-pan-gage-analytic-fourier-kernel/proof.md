# A Fourier-kernel proof of the Gage inequality (2004)

## Original question and statement

[Lu and Pan, *A Short Note on Gage's Isoperimetric Inequality*, 2004, pp. 4–5](https://math.ecnu.edu.cn/preprint/2004-017.pdf#page=4), equations (3.3)–(3.4), ask for a mathematical analysis proof of this conjecture. For a $2\pi$-periodic real $C^2$ function $p$ with $p>0$ and $p+p''>0$,
$$
\left(\int_0^{2\pi}p(\theta)(p(\theta)+p''(\theta))\,d\theta\right)
\left(\int_0^{2\pi}\frac{d\theta}{p(\theta)+p''(\theta)}\right)
\ge 2\pi\int_0^{2\pi}p(\theta)\,d\theta,
$$
with equality if and only if $p+p''$ is constant. The following is an analytic proof, not a new inequality or equality characterization.

## Proof

Let $d\mu=d\theta/(2\pi)$ on the circle. Divide $p$ by its positive mean; the displayed inequality is homogeneous of degree one, so this does not change it. Write $\rho=p+p''$. Then $\rho$ is strictly positive and continuous, $\int\rho\,d\mu=\int p\,d\mu=1$, and $\widehat\rho(1)=\widehat\rho(-1)=0$, where $\widehat h(n)=\int h(\theta)e^{-in\theta}\,d\mu$. Indeed, two integrations by parts give $\widehat\rho(n)=(1-n^2)\widehat p(n)$, with vanishing boundary terms because $p$ is $C^2$ and periodic.

Parseval's identity therefore gives
$
 \int p\rho\,d\mu=1-E,\qquad
 E=\sum_{|n|\ge2}\frac{|\widehat\rho(n)|^2}{n^2-1}.
$
Define $H=\big(\int\rho^{-1}\,d\mu\big)^{-1}$, which is finite and positive by strict positivity and compactness. Weighted Cauchy–Schwarz gives $H\le1$, with equality only if $\rho$ is constant. After normalization the desired inequality is precisely $(1-E)/H\ge1$, or $E\le1-H$.

We prove this last inequality, with strictness if $\rho$ is nonconstant, by an explicit Fourier kernel. For $0\le t\le2\pi$, set
$
 K(t)=1+\frac12\cos t-(\pi-t)\sin t
$
and extend periodically. It is continuous, satisfies $K(-t)=K(t)$ on the circle, and has Fourier coefficients $\widehat K(n)=1/(n^2-1)$ for $|n|\ge2$ and zero for $n=0,\pm1$.

For completeness, on $0<t<2\pi$ differentiation gives $K''+K=1+2\cos t$; the one-sided derivatives at the periodic seam are $K'(0^+)=-\pi$ and $K'(2\pi^-)=\pi$. Thus in the sense of distributions $K''+K=1+2\cos t-2\pi\delta_0$, with $\delta_0$ the unit point mass relative to ordinary Lebesgue measure. Its normalized Fourier coefficient is $1/(2\pi)$, so for $n=0$ the right-hand coefficient is $1-1=0$, for $|n|=1$ it is $1-1=0$, and for $|n|\ge2$ it is $-1$. This proves the claimed coefficients except $n=\pm1$. By reflection symmetry its sine coefficient vanishes, and
$
 \int K(t)\cos t\,d\mu(t)
 =\tfrac14-\frac1{4\pi}\int_0^{2\pi}(\pi-t)\sin(2t)\,dt
 =\tfrac14-\tfrac14=0
$
by integration by parts. The Fourier series converges absolutely because its coefficients decay quadratically; hence represents the continuous kernel.

The decisive pointwise estimate is
$
 |K(t)|\le 1+\tfrac12\cos t,
$
strict except $t=0,\pi$ modulo $2\pi$. To see the upper inequality, note $(\pi-t)\sin t\ge0$, strictly between those points on each half-circle. To see the lower inequality, put $q(t)=(\pi-t)\sin t-\cos t$. On $[0,\pi]$, $q'(t)=(\pi-t)\cos t$, so its maximum is $q(\pi/2)=\pi/2<2$. The function $q$ is symmetric under $t\mapsto2\pi-t$; consequently $(\pi-t)\sin t<2+\cos t$ on the entire circle, which is exactly $K(t)>-1-\tfrac12\cos t$.

For each $\theta$, define
$
 J(\theta)=\int |K(\theta-\phi)|\rho(\phi)\,d\mu(\phi).
$
Since the first Fourier modes of $\rho$ vanish,
$
 \int(1+\tfrac12\cos(\theta-\phi))\rho(\phi)\,d\mu(\phi)=1.
$
The strictly positive continuous density and the strict kernel bound away from two points imply $J(\theta)<1$ for each $\theta$. Also $J$ is continuous on the compact circle (use uniform continuity of $K$), so $M=\max_\theta J(\theta)<1$.

Set $u=1-H/\rho$. Its weighted square integral is
$
 \int u^2\rho\,d\mu=1-2H+H^2\int\rho^{-1}\,d\mu=1-H.
$
Since $u\rho=\rho-H$, its nonzero Fourier coefficients equal those of $\rho$. The zero-mode coefficient does not matter because $\widehat K(0)=0$. Thus the absolutely convergent kernel Fourier series gives
$
 E=\iint K(\theta-\phi)u(\theta)u(\phi)\rho(\theta)\rho(\phi)\,d\mu(\theta)d\mu(\phi).
$
The elementary inequality $2|ab|\le a^2+b^2$, symmetry of $K$, and the row-sum bound show
$
 E\le \iint |K(\theta-\phi)|\frac{u(\theta)^2+u(\phi)^2}{2}\rho(\theta)\rho(\phi)\,d\mu(\theta)d\mu(\phi)
 =\int J(\theta)u(\theta)^2\rho(\theta)\,d\mu(\theta)
 \le M(1-H).
$
If $\rho$ is nonconstant then $1-H>0$, so $E<1-H$. If $\rho$ is constant its normalized value is 1, so $H=1$ and $E=0$, giving equality. Undoing normalization completes the original strictly positive $C^2$ scope.

No geometric inequality was used: only integration by parts, Fourier analysis, the explicit trigonometric kernel and a weighted quadratic inequality.

## Related work

[Gage (1983)](https://doi.org/10.1215/S0012-7094-83-05052-4) proved the geometric inequality. [Green–Osher (1999)](https://doi.org/10.4310/AJM.1999.v3.n3.a5) established a geometric generalization; [Gao–Pan–Yang (2015)](https://doi.org/10.7153/jmi-09-31), Theorems 2.1–2.2, Theorem 3.1 and Remark 1, established the equality characterization and the Gage specialization. A [2018 report of Pan's lecture](https://www.gx211.cn/news/20180615/n15290270186299.html) records the mathematical-analysis proof question again. The published abstract of [Ma, *Analytic Form of the Wulff–Gage Isoperimetric Inequality* (2025)](https://cjournal.hep.com.cn/2095-2562/CN/1189602941897072856), expressly treats a purely analytic proof in the origin-symmetric case. The present Fourier-kernel method applies to the full 2004 class without central symmetry.

## AI Usage
OpenAI Dot developed the Fourier-kernel argument and prepared the manuscript.

## AI Reviewers
A separate OpenAI Dot research agent independently checked the historical question, proof and relevant literature. No human peer review or formal verification is claimed.

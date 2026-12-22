# Original questions

Kwaśnicki states:

> For $\alpha\in(1,2)$ the function $\sqrt{r}K_{\alpha/2}(r^{1/\alpha})$ is completely monotone in $r\in(0,\infty)$ *Kwaśnicki (2015). (Kwaśnicki 2017, Conjecture 3.1)*

The preceding paragraph asks whether, for $0<\alpha<1$, the Fourier transform of the stable semigroup kernel is instead a positive mixture of those of the extension kernel. The problems are also in the 2015 preprint (Kwaśnicki 2015). We prove both kernel assertions. We do not claim new unconditional interchanges for arbitrary functions in pointwise operator domains.

# An elementary proof of complete monotonicity

Let $\sigma=\alpha/2\in(0,1)$, $z=r^{1/(2\sigma)}$, $\Phi_\sigma(r)=z^\sigma K_\sigma(z)$. The Bessel derivative identity (“NIST Digital Library of Mathematical Functions,” n.d., sec. 10.29) and $K_{-\nu}=K_\nu$ give $$-\Phi_\sigma'(r)=\frac{1}{2\sigma}z^{1-\sigma}K_{1-\sigma}(z).$$ For $0\le \nu<1/2$, the standard integral (“NIST Digital Library of Mathematical Functions,” n.d., sec. 10.32) for $K_{-\nu}$ gives $$z^\nu K_\nu(z)=\frac{2^\nu\sqrt\pi}{\Gamma(1/2-\nu)}
   \int_1^\infty e^{-zt}(t^2-1)^{-\nu-1/2}\,dt .$$ At $\nu=1/2$ it equals $\sqrt{\pi/2}e^{-z}$. For $\sigma\ge1/2$, use $\nu=1-\sigma$; $r\mapsto r^{1/(2\sigma)}$ is a Bernstein function, so the RHS composed with it is completely monotone (mix $e^{-t r^{1/(2\sigma)}}$, the positive stable Laplace transforms). Positivity of $\Phi_\sigma$ gives its complete monotonicity. For $\sigma<1/2$, the Bessel asymptotic (“NIST Digital Library of Mathematical Functions,” n.d., sec. 10.40) $K_\sigma(z)\sim\sqrt{\pi/(2z)}e^{-z}$ gives faster-than-exponential decay in $r$. No nonzero positive Laplace transform decays faster than every exponential, since its representing measure has positive mass on some bounded interval. At $\sigma=1/2$ the normalized profile is exactly $e^{-r}$.

# Stable and extension-kernel mixtures

Write $F_\sigma=\Phi_\sigma/(2^{\sigma-1}\Gamma(\sigma))$. Schläfli’s formula (“NIST Digital Library of Mathematical Functions,” n.d., sec. 10.32) gives $$F_\sigma(r)=\mathbb E\exp[-r^{1/\sigma}/(4G_\sigma)],$$ where $G_\sigma$ has Gamma shape $\sigma$, rate one. Let $S_\sigma>0$ have Laplace transform $e^{-t^\sigma}$. For $s$ imaginary its Mellin identity is $\mathbb E S_\sigma^{\sigma s}=\Gamma(1-s)/\Gamma(1-\sigma s)$. To justify without assuming positive moments, first integrate the Laplace transform against $t^{p-1}/\Gamma(p)$ for $\operatorname{Re}p>0$, obtaining $\mathbb E S_\sigma^{-p}=\Gamma(1+p/\sigma)/\Gamma(1+p)$, then take $\operatorname{Re}p\downarrow0$ by domination by $1+S_\sigma^{-\eta}$ for any $\eta>0$. Also $\mathbb E G_\sigma^{-\sigma s}=\Gamma(\sigma(1-s))/\Gamma(\sigma)$. Their characteristic-function ratio for logs (scaled by $\sigma$) is $$M(s)=\frac{\Gamma(\sigma(1-s))\Gamma(1-\sigma s)}
                 {\Gamma(\sigma)\Gamma(1-s)} .$$ The standard compensated log-gamma identity $$\log\Gamma(q+v)-\log\Gamma(q)
  =v\psi(q)+\int_0^\infty
        (e^{-vt}-1+vt)\frac{e^{-qt}}{t(1-e^{-t})}\,dt$$ for $q>0,\ \mathrm{Re}(q+v)>0$ follows as well by integrating the trigamma Laplace formula twice and matching value and derivative at zero. Substitute $x=\sigma t$ in the two scaled Gamma terms, and use $x=t$ in the denominator term; this gives $$\log M(s)=s[-\sigma\psi(\sigma)-\sigma\psi(1)+\psi(1)]
 +\int_0^\infty (e^{sx}-1-sx)
 \frac{e^{-x/\sigma}-e^{-2x}}{x(1-e^{-x/\sigma})(1-e^{-x})}\,dx .$$ The kernel is $O(x^{-2})$ at zero and decays exponentially at infinity, so its absolute value satisfies the Lévy integrability condition and also makes compensation by $sx$ valid at infinity. Its sign is nonnegative for $\sigma\ge1/2$ and nonpositive for $\sigma\le1/2$. Hence for $\sigma\ge1/2$, $M(iu)$ is the characteristic function of $\log T$ for some $T>0$, by Lévy–Khintchine; for $\sigma\le1/2$ use $1/M(iu)$. Comparing characteristic functions yields $$\begin{cases}
 G_\sigma^{-1}\ \stackrel d=\ S_\sigma T^{1/\sigma},
       & \sigma\ge1/2,\quad T\text{ independent of }S_\sigma,\\
 S_\sigma\ \stackrel d=\ G_\sigma^{-1}T^{1/\sigma},
       & \sigma\le1/2,\quad T\text{ independent of }G_\sigma .
 \end{cases}$$ Therefore the exact two positive mixture identities are $F_\sigma(r)=\mathbb E e^{-4^{-\sigma}rT}$ for $\sigma\ge1/2$, and $e^{-r}=\mathbb E F_\sigma(4^\sigma rT)$ for $\sigma\le1/2$. The second direction is impossible for $\sigma>1/2$: positive $T$ has positive mass on a bounded interval $(0,B]$, and $F_\sigma$ is decreasing, so the mixture dominates a positive constant times $F_\sigma(4^\sigma r B)$, which decays only stretched exponentially and eventually exceeds $e^{-r}$. At equality $\sigma=1/2$, $T=4^\sigma$ in the first factorization and $T=4^{-\sigma}$ in the reverse (from the digamma drift or the exact stable/inverse-Gamma scale). In the source Fourier argument $r=(y/c_\alpha)|\xi|^\alpha$, so changing $T$’s scale translates exactly into randomizing kernel time/height; probability-mixture identity of the kernels follows by Fourier uniqueness (or Tonelli for their nonnegative densities).

# Related Work

The derivative proof uses classical modified-Bessel identities. Karp and Prilepkina developed the general positivity and infinite-divisibility framework for differently scaled Gamma ratios (Karp and Prilepkina 2015); the new calculation identifies the exact stable/inverse-Gamma ratio for these two kernels and the sign reversal that provides the mixer in the opposite direction.

# AI Usage

OpenAI Dot derived the scaled Bessel derivative and constructed a log-infinitely-divisible mixer from the sign of a compensated Gamma ratio. No computer-assisted proof or proof assistant was used.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the original questions, complete-monotonicity proof, Mellin identity, mixing directions and normalization.





Karp, Dmitrii, and Elena Prilepkina. 2015. “Completely Monotonic Gamma Ratio and Infinitely Divisible H-Function of Fox.” <https://arxiv.org/abs/1501.05388>.





Kwaśnicki, Mateusz. 2015. “Ten Equivalent Definitions of the Fractional Laplace Operator.” <https://arxiv.org/abs/1507.07356>.





———. 2017. “Ten Equivalent Definitions of the Fractional Laplace Operator.” *Fractional Calculus and Applied Analysis* 20 (1): 7–51. <https://doi.org/10.1515/fca-2017-0002>.





“NIST Digital Library of Mathematical Functions.” n.d. Sections 10.29, 10.32 and 10.40. <https://dlmf.nist.gov/10>.





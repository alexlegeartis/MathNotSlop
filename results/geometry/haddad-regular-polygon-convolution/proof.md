For a planar convex body $K$, write $g_K(x)=|K\cap(K+x)|$ for its covariogram and $C_\delta K=\{x:g_K(x)\ge\delta|K|\}$. Haddad (Haddad 2025) proved that at each $0<\delta<1$, smooth centrally symmetric bodies can have larger convolution area than equal-area disks. In the paragraph after Theorem 1.9 of his [2024 preprint](https://arxiv.org/pdf/2405.00212v1#page=4), repeated in the 2025 journal article, he asks whether regular polygons can also give counterexamples.



**Theorem 1**. *Let $P_N$ be a regular even $N$-gon of area $\pi$, and let $B$ be the unit disk. Fix $0<\delta<1$. Define $a\in(0,\pi/2)$ by $g_B(2\cos a\,e_1)=\delta\pi$ and put $x_N=\{Na/\pi\}$. Then $$N^4\bigl(|C_\delta P_N|-|C_\delta B|\bigr)=
 \frac{2\pi^5}{45\sin^2a}
 \bigl(2\cos^2a-30x_N^2(1-x_N)^2\bigr)+O_\delta(N^{-1}).$$ In particular, for every fixed $\delta$, there are arbitrarily large even $N$ with $|C_\delta P_N|>|C_\delta B|$.*



# Covariogram of a radial shell

Put $R_N=1+h$ for the polygon’s radial function. With $z$ the angle to the nearest side normal, $R_N=b_N\sec z$, where $|z|\le\pi/N$ and $b_N=(\pi/(N\tan(\pi/N)))^{1/2}$. Thus $M=\|h\|_\infty=O(N^{-2})$ and $\lambda=\operatorname{Lip}(h)=O(N^{-1})$. The function is both $2\pi/N$- and $\pi$-periodic, and equal area gives $\int_0^{2\pi}(h+h^2/2)=0$.

For a displacement $tv_\theta$, where $v_\theta=(\cos\theta,\sin\theta)$, let $a_t=\arccos(t/2)$ and $h_\pm=h(\theta\pm a_t)$. The estimates below are uniform in $\theta$ and in $t$ in a fixed compact interval in $(0,2)$ around $s=2\cos a$. With $\Delta=1_{P_N}-1_B$, central symmetry gives $$\begin{gathered}E(t,\theta)=g_{P_N}(tv_\theta)-g_B(tv_\theta)=2T+D,\\
 T=\int\Delta(x)1_B(x-tv_\theta)\,dx,\quad
 D=\int\Delta(x)\Delta(x-tv_\theta)\,dx .\end{gathered}$$ The disk cutoff in polar coordinates is $|\phi-\theta|\le A(r,t)$, where $$A(r,t)=\arccos\frac{r^2+t^2-1}{2rt},\qquad
 A(1,t)=a_t,\qquad A_r(1,t)=\frac{t^2-2}{2t\sin a_t}.$$ Initially freezing the cutoff at $r=1$ gives the arc integral of $h+h^2/2$. The correction is supported within angular width $O(M)$ of its endpoints. There one may freeze the upper shell radius increment at $h_\pm$, at area cost $O(\lambda M^2)$. The signed correction at either endpoint is then $\int_0^{h_\pm}(1+u)(A(1+u,t)-a_t)\,du$. Hence $$T=\int_{\theta-a_t}^{\theta+a_t}(h+h^2/2)\,d\phi
   +\frac{A_r(1,t)}2(h_+^2+h_-^2)+O(M^3+\lambda M^2).$$ This calculation uses signed limits, so it applies also where the polygon radius is below one.

In the product term both radii $r_1=|x|$, $r_2=|x-tv_\theta|$ lie within $M$ of one. They give smooth coordinates near each of the two crossings: $x_\parallel=(r_1^2-r_2^2+t^2)/(2t)$ and $x_\perp=\pm\sqrt{r_1^2-x_\parallel^2}$. The area Jacobian is $1/(t\sin a_t)+O(M)$. Replacing each signed shell by its value frozen at the crossing changes one coordinate interval by length at most $O(\lambda M)$ within a rectangle of width $O(M)$ in the other. The crossing angles are $\theta\pm a_t$ and $\theta+\pi\mp a_t$, so $$D=\frac{2h_+h_-}{t\sin a_t}+O(M^3+\lambda M^2).$$ Both remainders are $O_\delta(N^{-5})$; no smoothness at polygon vertices is used.

# Area and angular phase

An arc integral of $h+h^2/2$ is $O(N^{-3})$, since each full radial period has integral zero and the omitted lengths are $O(N^{-1})$. Thus $E=O_\delta(N^{-3})$ uniformly. The disk profile $L(t)=g_B(te_1)=2a_t-t\sin a_t$ has $L'(t)=-2\sin a_t$. For the level radius $\rho=\rho_{C_\delta P_N}(\theta)$, the equation $L(\rho)+E(\rho,\theta)=L(s)$ gives $\rho-s=O_\delta(N^{-3})$. Here each positive-level ray has a unique root, since the covariogram along it is the integral of $(\ell-t)_+$ over parallel chords of lengths $\ell$.

Moving the arc endpoints from $t=s$ to $t=\rho$ costs $O(M|\rho-s|)$, and the quadratic terms cost $O((M^2+M\lambda)|\rho-s|)$. The remainders are already $O_\delta(N^{-5})$. It follows that $\rho-s=E(s,\theta)/(2\sin a)+O_\delta(N^{-5})$. Integrating $(\rho^2-s^2)/2$ over angles, the arc term vanishes by area normalization. The remaining expression is $$|C_\delta P_N|-|C_\delta B|
 =\frac{\cos(2a)\int_0^{2\pi}h(\theta)^2\,d\theta+
            \int_0^{2\pi}h(\theta+a)h(\theta-a)\,d\theta}
       {\sin^2 a}+O_\delta(N^{-5}).$$ Orient a side normal at angle zero. Uniformly in $\theta$, $N^2h(\theta)=b(N\theta)+O(N^{-2})$, with $b$ the $2\pi$-periodic version of $u^2/2-\pi^2/6$ on $[-\pi,\pi]$. Its squared integral is $2\pi^5/45$ and its Fourier series is $2\sum_{k\ge1}(-1)^k\cos(ku)/k^2$. Its shifted correlation is therefore $$\int_{-\pi}^{\pi} b(u+Na)b(u-Na)\,du
   =4\pi\sum_{k\ge1}\frac{\cos(2kNa)}{k^4}
   =\frac{2\pi^5}{45}\bigl(1-30x_N^2(1-x_N)^2\bigr).$$ The last equality is the Fourier series of $x^2(1-x)^2$, obtained by four integrations by parts on $[0,1]$. This proves the expansion. There are arbitrarily large even $N$ with $\operatorname{dist}(Na,\pi\mathbb Z)\to0$, by rational repetition or Dirichlet approximation of $2a/\pi$. Along such a subsequence the leading coefficient tends to $4\pi^5\cot^2 a/45>0$.

The argument fixes $\delta$ before taking $N$ large. It does not give a single polygon that works for all levels, or classify the maximizing bodies in Haddad’s Question 1.10.

# AI Usage

OpenAI Dot developed the signed-shell expansion uniform in the polygon side count, solved the radial level equation to second order and derived the explicit angular-phase profile.

# AI Reviewers

A separate OpenAI review checked the exact original scope, both shell estimates, the uniform remainder in the level radius, the Fourier coefficient and the strict resonant subsequences.





Haddad, Julián. 2025. “On the Volume of Convolution Bodies in the Plane.” *The Journal of Geometric Analysis* 35 (10): 314. <https://doi.org/10.1007/s12220-025-02143-9>.





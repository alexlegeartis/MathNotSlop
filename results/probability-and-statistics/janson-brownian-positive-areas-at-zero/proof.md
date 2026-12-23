# The conjectures

For standard Brownian motion $W$ and a standard Brownian bridge $B$ on $[0,1]$, put $$A_{\mathrm{m}}=\int_0^1 (W_t)_+\,dt,\qquad
 A_{\mathrm{b}}=\int_0^1 (B_t)_+\,dt,\qquad y_+=\max(y,0).$$ Write $F_i,f_i,\psi_i$ for the distribution function, continuous density on $(0,\infty)$, and Laplace transform of $A_i$. These are positive-part areas, not absolute areas or excursion areas. Janson (Janson 2007, Eqs. (261), (284)) conjectured the following exact leading terms:

> $$f_{\mathrm{b}}(x)\ \stackrel{?}{\sim}\ 
>   \frac{2^{1/3}3^{5/6}\Gamma(1/3)^5}{(2\pi)^3}\,x^{-1/3},
> \qquad
>  f_{\mathrm{m}}(x)\ \stackrel{?}{\sim}\ 
>   \frac{2^{-5/6}3^{1/6}\Gamma(1/3)}{\pi^{3/2}}\,x^{-2/3}
>  \quad(x\downarrow0).$$



**Theorem 1**. *Both equivalents hold.*



# From Airy transforms to distribution functions

Set $a=\operatorname{Ai}(0)/(-\operatorname{Ai}'(0))$. The double Laplace transforms of Perman and Wellner (Perman and Wellner 1996), in the normalization of (Janson 2007, Eqs. (239), (265)), are $$\begin{aligned}
 K_{\mathrm{b}}(s)&=\int_0^\infty e^{-st}\psi_{\mathrm{b}}(\sqrt2\,t^{3/2})\frac{dt}{\sqrt{\pi t}}
    =\frac{2\operatorname{Ai}(s)}{\sqrt{s}\operatorname{Ai}(s)-\operatorname{Ai}'(s)},\\
 K_{\mathrm{m}}(s)&=\int_0^\infty e^{-st}\psi_{\mathrm{m}}(\sqrt2\,t^{3/2})\,dt
    =\frac{s^{-1/2}\operatorname{Ai}(s)+\int_s^\infty\operatorname{Ai}(z)\,dz}{\sqrt{s}\operatorname{Ai}(s)-\operatorname{Ai}'(s)} .
\end{aligned}$$ At $s\downarrow0$ these yield $$K_{\mathrm{b}}(s)=2a-2a^2\sqrt{s}+O(s),
  \qquad K_{\mathrm{m}}(s)\sim a\,s^{-1/2}.$$ We use the following standard consequence of Karamata’s Laplace–Stieltjes theorem and the monotone density theorem (Bingham, Goldie, and Teugels 1987, sec. 1.7): if a nonnegative decreasing function $h$ has Laplace transform $\sim d s^{-\rho}$ at zero, $\rho>0$, then $$h(t)\sim\frac{d}{\Gamma(\rho)}t^{\rho-1}
                 \qquad(t\to\infty).$$ Indeed, Karamata gives the equivalent for $\int_0^t h$ and monotonicity bounds $h(t)$ between the slopes on $[t,ct]$ and $[t/c,t]$; one lets $c\downarrow1$.

For motion apply this directly to $h(t)=\psi_{\mathrm{m}}(\sqrt2\,t^{3/2})$: $$\psi_{\mathrm{m}}(\sqrt2\,t^{3/2})\sim a\,t^{-1/2}/\sqrt\pi .$$ For the bridge put $h(t)=\psi_{\mathrm{b}}(\sqrt2\,t^{3/2})/\sqrt{\pi t}$ and $H(t)=\int_t^\infty h(v)\,dv$. Here $\int_0^\infty h=K_{\mathrm{b}}(0)=2a$. By Tonelli’s theorem, $$\int_0^\infty e^{-st}H(t)\,dt
 =\frac{K_{\mathrm{b}}(0)-K_{\mathrm{b}}(s)}s\sim 2a^2 s^{-1/2}.$$ Hence $H(t)\sim 2a^2 t^{-1/2}/\sqrt\pi$. Applying the slope bounds to its decreasing density $h=-H'$ gives $h(t)\sim a^2t^{-3/2}/\sqrt\pi$, i.e., $$\psi_{\mathrm{b}}(\sqrt2\,t^{3/2})\sim a^2/t .$$ It follows that $\psi_i(q)\sim D_i q^{-p_i}$ as $q\to\infty$, with $$(p_{\mathrm{m}},D_{\mathrm{m}})=(1/3,\,2^{1/6}a/\sqrt\pi),\qquad
 (p_{\mathrm{b}},D_{\mathrm{b}})=(2/3,\,2^{1/3}a^2).$$ Karamata’s Laplace–Stieltjes theorem at zero now gives $$F_i(x)\sim \frac{D_i}{\Gamma(1+p_i)}x^{p_i}\qquad(x\downarrow0).$$ A distribution function equivalent alone would not justify differentiating it.

# Recovering the densities



**Lemma 1**. *If a positive distribution function $F$ has a continuous density $f$ on $(0,\epsilon)$, is log-concave there, and satisfies $F(cx)/F(x)\to c^p$ as $x\downarrow0$ for every $c>0$, then $xf(x)/F(x)\to p$.*





*Proof.* Write $L=\log F$. For $c>1$ and $cx<\epsilon$, concavity bounds $xL'(x)$ between $$\frac{L(cx)-L(x)}{c-1}
 \quad\text{and}\quad
 \frac{L(x)-L(x/c)}{1-1/c}.$$ Both numerators tend to $p\log c$; let $c\downarrow1$. ◻



Here each $F_i$ is log-concave. To see this, approximate the area by Riemann sums at interior points with positive weights. The function $z\mapsto \sum_j w_j(z_j)_+$ is convex, so the indicator of its epigraph is log-concave in $(z,x)$. Its product with the joint Gaussian density of the sample is log-concave. By Prékopa’s marginal theorem (Prékopa 1973), the distribution function of this sum is log-concave in $x$. Path continuity gives almost-sure convergence of the sums, and continuity of $F_i$ on $(0,\infty)$ gives pointwise convergence of their distribution functions there. The log-concavity inequalities pass to the limit.

Thus $f_i(x)\sim D_i x^{p_i-1}/\Gamma(p_i)$. The Airy initial values give $$a=3^{-1/3}\Gamma(1/3)/\Gamma(2/3).$$ Using $\Gamma(1/3)\Gamma(2/3)=2\pi/\sqrt3$ recovers precisely the two displayed constants.

# Related Work

Perman and Wellner (Perman and Wellner 1996) obtained the transforms used above. Janson (Janson 2007, Eqs. (317), (319)) inferred the candidate constants from Mellin residues. The continuous positive-axis densities and opposite-tail expansions are addressed in (Janson and Louchard 2007) and the earlier sources cited there. The new point is a density-level deduction at zero: the monotonicity needed for the final differentiation comes from $\log F$, not from any assumed monotonicity of $f$ itself.

# AI Usage

OpenAI Dot derived the real-variable Tauberian argument and the Gaussian log-concavity step, checked both normalizations against the original questions, and prepared the exposition.

# AI Reviewers

An independent OpenAI Dot review verified the two transform expansions, monotone Tauberian transfers, log-concavity and secant bounds, and the final Airy and gamma constants.





Bingham, N. H., C. M. Goldie, and J. L. Teugels. 1987. *Regular Variation*. Cambridge University Press.





Janson, Svante. 2007. “Brownian Excursion Area, Wright’s Constants in Graph Enumeration, and Other Brownian Areas.” *Probability Surveys* 4: 80–145. <https://doi.org/10.1214/07-PS104>.





Janson, Svante, and Guy Louchard. 2007. “Tail Estimates for the Brownian Excursion Area and Other Brownian Areas.” *Electronic Journal of Probability* 12: 1600–1632. <https://doi.org/10.1214/EJP.v12-471>.





Perman, Mihael, and Jon A. Wellner. 1996. “On the Distribution of Brownian Areas.” *Annals of Applied Probability* 6: 1091–111.





Prékopa, András. 1973. “On Logarithmic Concave Measures and Functions.” *Acta Scientiarum Mathematicarum* 34: 335–43.





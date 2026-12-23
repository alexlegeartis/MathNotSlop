# Original questions

Hasebe and Sakuma consider the eventual shape of free powers of a law on $\mathbb R$. They conjecture eventual unimodality for compact support, then ask if finitely many connected components suffice.

> Does there exist $T (>1)$ such that $\mu^{\boxplus s}$ is unimodal for $s\ge T$? *Hasebe and Sakuma, [*Unimodality for free Lévy processes*](https://eprints.lib.hokudai.ac.jp/repo/huscap/all/66291/AIHP53-2%20916-936.pdf#page=21), Problem 5.5, p. 935 (2017).*

These are [Conjecture 5.3 and Problem 5.4](https://arxiv.org/pdf/1508.01285v1#page=18) in the 2015 preprint and [Conjecture 5.4 and Problem 5.5](https://eprints.lib.hokudai.ac.jp/repo/huscap/all/66291/AIHP53-2%20916-936.pdf#page=21) on p. 935 of the published paper (Hasebe and Sakuma 2017). The answers are yes and no, respectively. Real powers are available for $s\ge1$ for arbitrary laws and for $s>0$ for freely infinitely divisible laws.



**Theorem 1**. *If $\mu$ is a compactly supported probability law that is not a point mass, then for all sufficiently large real $s$ the law $\mu^{\boxplus s}$ has a density supported on one compact interval, positive in its interior and zero at its endpoints. The square of the density is strictly concave in the interior. In particular, the law is unimodal. Point masses are unimodal at every time.*





**Theorem 2**. *There is a freely infinitely divisible law $\mu$ with finite absolute moments of all positive orders such that $\mu^{\boxplus t}$ has a positive real-analytic density on $\mathbb R$ and is not unimodal for any $t>0$.*



# Inverse transforms

For a probability law $\eta$ write $G_\eta(z)=\int(z-x)^{-1}\eta(dx)$ and $F_\eta=1/G_\eta$. We use the usual inverse-transform identity near imaginary infinity, where the Voiculescu transform is $F_\eta^{-1}-\mathrm{id}$ (Hasebe and Sakuma 2017, sec. 2 and 5). If $H(w)=w+\varphi(w)$ with $\Im\varphi\le0$ on the upper half-plane, then $H(w)=z$ has at most one upper-half-plane solution for $\Im z>0$. Indeed, $w\mapsto z-\varphi(w)$ is a holomorphic self-map with image in $\{\Im w\ge\Im z\}$, so cannot be an automorphism and has at most one interior fixed point. If a real $z$ has a solution in the open upper half-plane with $H'(w)\ne0$, its local inverse is therefore the relevant boundary branch. The same is true at a real solution where $H$ is real analytic and $H'(w)>0$: the local inverse is real on the real axis with positive real derivative, so sends nearby upper points to the upper half-plane. These observations will justify Stieltjes inversion.

# Compact support

Center $\mu$ and scale it to variance one. Its free powers transform by translation and positive dilation, preserving the stated shape. In $L^2(\mu)$, multiplication by $x$ on the constants and their orthogonal complement has the block form $$\begin{pmatrix}0&b^*\\ b&A\end{pmatrix},\qquad \|b\|=1.$$ Let $\sigma$ be the compactly supported spectral probability measure of $A$ at $b$. The Schur complement gives $F_\mu(w)=w-G_\sigma(w)$. For $\nu_s=\mu^{\boxplus s}$, set $\omega_s(z)=[z+(s-1)F_{\nu_s}(z)]/s$; this is in the upper half-plane for $\Im z>0$. The inverse-transform identity and the identity theorem give $$F_{\nu_s}=F_\mu\circ\omega_s,\qquad
 H_s(\omega_s(z))=z,\qquad
 H_s(w)=s w+(1-s)F_\mu(w)=w+(s-1)G_\sigma(w).$$ Put $a=\sqrt{s-1}$, $\varepsilon=a^{-1}$ and normalize $$h_\varepsilon(z)=H_s(az)/a
       =z+\int\frac{d\sigma(x)}{z-\varepsilon x}.$$ For $|u|\le2$, let $D_\varepsilon(u)$ be the solution near one to $$\int\frac{d\sigma(x)}
       {D_\varepsilon(u)-2u\varepsilon x+\varepsilon^2x^2}=1.$$ At $\varepsilon=0$ the equation is $1/D=1$ with nonzero $D$-derivative. Compact support gives uniformly positive denominators near $D=1$ for small $\varepsilon$, so the implicit function theorem gives $D_\varepsilon\to1$ in $C^2([-2,2])$. Write $q(u)=D_\varepsilon(u)-u^2$. For small $\varepsilon$, it is strictly concave, positive at zero, and negative at $\pm2$. Its two simple zeros are $u_\pm\to\pm1$.

On $u_-<u<u_+$ set $v=\sqrt{q(u)}$ and $$M(u)=\int \frac{\varepsilon x\,d\sigma(x)}
       {D_\varepsilon(u)-2u\varepsilon x+\varepsilon^2x^2}.$$ Then $h_\varepsilon(u+iv)=X(u)=2u-M(u)$ is real. Since $M\to0$ in $C^2([-2,2])$, $X$ is strictly increasing. Differentiating $h_\varepsilon(u+i\sqrt q)=X(u)$ on the interior shows that $h_\varepsilon'$ does not vanish there, so this is the correct inverse curve.

On the real axis outside $[u_-,u_+]$, $u$ lies outside both scaled compact supports for small $\varepsilon$. For $|u|\le2$ there, $u^2>D_\varepsilon(u)$ makes $\int(u-\varepsilon x)^{-2}\sigma(dx)<1$ by the defining equation; for $|u|>2$ the same follows from the distance to the support. Thus $h_\varepsilon'>0$ on the exterior branches. They map onto the two complementary intervals of $[X(u_-),X(u_+)]$, by continuity, strict increase, and $h_\varepsilon(u)\sim u$. The inverse on each exterior branch continues the Cauchy transform through its corresponding real interval, where it is real. Hence the law has no mass outside $[aX(u_-),aX(u_+)]$. Its transform also stays bounded as an endpoint is approached from the exterior because $F_\mu(a u_\pm)/a\to\pm1$. An endpoint atom would force divergence there, as all mass lies on one side.

To read the interior density, put $$B(u)=\bigl[(1-\varepsilon^2)u+\varepsilon^2 M(u)\bigr]^2
          +(1+\varepsilon^2)^2 q(u).$$ The real and imaginary parts of $F_\mu(a(u+iv))/a$ are $(1-\varepsilon^2)u+\varepsilon^2 M(u)$ and $(1+\varepsilon^2)v$, respectively. Stieltjes inversion now gives $$f_{\nu_s}(aX(u))=\frac{(1+\varepsilon^2)\sqrt{q(u)}}{\pi a B(u)}.$$ Here $B\to1$ in $C^2([-2,2])$, including across the two support endpoints. Let $Q=q/B^2$. The second derivative of $Q$ as a function of $X$ is $Q''/(X')^2-Q'X''/(X')^3$, which converges uniformly to $-1/2$. Consequently $f_{\nu_s}^2$ is strictly concave in the interior for all sufficiently large $s$. Since it is positive there and zero at the endpoints, it has one mode.

# Connected support

Set $a_n=2^n$, $q_n=e^{-a_n}$, and $$\sigma(dx)=\pi^{-1/2}e^{-x^2}\,dx+
                  \sum_{n\ge1}q_n\delta_{a_n}(dx).$$ Take the freely infinitely divisible law with Voiculescu transform $G_\sigma$. The standard free Lévy–Khintchine representation has finite generating measure $\sigma(dx)/(1+x^2)$ and drift $-\int x\,\sigma(dx)/(1+x^2)$, since $(1+xz)/(z-x)=x+(1+x^2)/(z-x)$. The free Lévy measure off zero is $\sigma(dx)/x^2$; it has finite absolute moments of every even order at least two. The even-moment criterion of Benaych-Georges (Benaych-Georges 2006, Proposition 2.3 in the preprint) gives all absolute moments for the law and each positive power.

Fix $t>0$. The analytic identity $H_t(F_{\mu^{\boxplus t}}(z))=z$ holds for $H_t(w)=w+tG_\sigma(w)$ by addition of transforms and the identity theorem. For each real $u$, choose $v=v_t(u)>0$ by $$I(u,v):=\int\frac{\sigma(dx)}{(u-x)^2+v^2}=\frac1t .$$ This solution is unique: $I$ strictly decreases from infinity to zero, with divergence at zero supplied by the positive Gaussian density at $u$. Its dependence on $u$ is smooth. At $w=u+iv_t(u)$, $H_t$ is real and $$\Re H_t'(w)=1-tI(u,v)
   +2tv^2\int\frac{\sigma(dx)}{[(u-x)^2+v^2]^2}>0 .$$ Differentiating the zero imaginary part gives $X_t'(u)=|H_t'(w)|^2/\Re H_t'(w)>0$, where $X_t(u)=H_t(u+iv_t(u))$. By Cauchy–Schwarz, $|X_t(u)-u|\le\sqrt{t\sigma(\mathbb R)}$, so $X_t$ maps onto the whole line. The inverse argument and Stieltjes inversion give the positive analytic density $$f_t(X_t(u))=\frac{v_t(u)}{\pi(u^2+v_t(u)^2)} .$$

At $u=a_n$ the corresponding atom gives $v_t(a_n)\ge
\sqrt{tq_n}$, and always $v_t(u)\le\sqrt{t\sigma(\mathbb R)}$. However, at $u=a_n-1$, the nearby atom contributes at most $q_n$ to $I$, and all the other atoms contribute $O(a_n^{-2})$. The Gaussian integral on $|x-u|>1$ is $o(1)$ uniformly in $v$: on $|x|\le u/2$ use distance $u/2$, and on $|x|>u/2$ use the Gaussian tail. On $|x-u|\le1$ it is at most $\sqrt{\pi}\,e^{-(u-1)^2}/v$, by integrating the Cauchy denominator over the whole line. Thus the defining equation implies $v_t(a_n-1)\le C_t e^{-(a_n-2)^2}$ for large $n$. The denominators $u^2+v_t(u)^2$ at these two points are asymptotic to $a_n^2$, so $$\frac{f_t(X_t(a_n))}{f_t(X_t(a_n-1))}\longrightarrow\infty .$$ Because $X_t$ is increasing and these locations go to positive infinity, no finite mode can make the density nonincreasing to its right. This holds for each $t>0$ with the same initial law, whose support at $t=1$ is the whole line.

# Related Work

Hasebe and Sakuma’s Theorem 5.1 and Remark 5.2 already give the compact-support assertion for freely infinitely divisible laws; their Example 5.3 gives an all-moments nonunimodal example at every time whose support is disconnected. The compact proof here covers non-infinitely-divisible laws and controls the shape all the way to the moving support endpoints, rather than only giving convergence to a semicircle. The counterexample uses their sparse-atom idea but adds a positive bridge and verifies that the remote bumps survive at every time. Smoothing a varying initial law by a prescribed stable law, as in Hasebe–Ueda (Hasebe and Ueda 2018), asks a different question.

# AI Usage

OpenAI Dot developed the resolvent compression and the uniform boundary-curvature argument, and built the full-support counterexample by comparing the inverse boundary heights near and at sparse atoms. It checked the source numbering, distinguished the known infinitely divisible case, and drafted the note.

# AI Reviewers

An independent OpenAI review checked the two original formulations, inverse-branch uniqueness and endpoint exclusion, the moment criterion, and the Gaussian-tail comparison giving a surviving bump at every positive time.





Benaych-Georges, Florent. 2006. “Taylor Expansions of $R$-Transforms, Application to Supports and Moments.” *Indiana University Mathematics Journal* 55 (2): 465–82. <https://doi.org/10.1512/IUMJ.2006.55.2691>.





Hasebe, Takahiro, and Noriyoshi Sakuma. 2017. “Unimodality for Free Lévy Processes.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 53 (2): 916–36. <https://doi.org/10.1214/16-AIHP742>.





Hasebe, Takahiro, and Yuki Ueda. 2018. “Large Time Unimodality for Classical and Free Brownian Motions with Initial Distributions.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 15: 353–74. <https://arxiv.org/abs/1710.08240>.





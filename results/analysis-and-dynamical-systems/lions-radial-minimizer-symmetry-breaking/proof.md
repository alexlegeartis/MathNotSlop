# Lions 1984: strict subadditivity need not imply spherical symmetry

Alexey Kravatskiy

Research led by OpenAI Dot


[Lions (1984), Eq. (9), Theorem II.1, Remark II.2, pp. 118–119](https://www.numdam.org/item/AIHPC_1984__1_2_109_0.pdf#page=12) asks about symmetry of minimizers of
$$I_\lambda=\inf_{u\in K_\lambda}\left(\int_{\mathbb R^d}j(u)-\frac12\iint f(x-y)u(x)u(y)\,dx\,dy\right),$$
where $u\geq0$, $\int u=\lambda>0$, $u\in L^1\cap L^q$, $q=(p+1)/p$, $p>1$. The hypotheses (10)–(11) are $f\geq0$ in weak $L^p$ and a strictly convex nonnegative $j$ satisfying $j(t)/t\to0$ at zero and $j(t)/t^q\to\infty$ at infinity. Lions asks whether strict subadditivity $I_\lambda<I_\alpha+I_{\lambda-\alpha}$ for all $0<\alpha<\lambda$ implies spherical symmetry up to translation:

> if (S.2) holds, does any minimum of (9) has (up to a translation) spherical symmetry?

The negative answer follows from [Shu (2024), §§3–4](https://arxiv.org/html/2412.20248v1), together with Lions' Corollary II.1 (p. 121). Shu's Eq. (3.1), Lemmas 3.1–3.2 and Theorem 3.3 give the strict interaction-energy gap between radial measures and simplex clusters for a thin shell; Eqs. (4.1)–(4.2) already smooth the simplex atoms into uniform balls. We record the specialization below, including the sharp limiting gap. This is not a new solution of the historical question.

## Shell comparison

Fix $d\geq2$, $p>1$, $q<s<2$, $j(t)=t^s$ and $\lambda>0$. For $0<\varepsilon<1/2$, choose a smooth radial shell profile $F_\varepsilon(|x|)\in[0,1]$ equal to one for $||x|-1|\leq\varepsilon/2$, zero for $||x|-1|>\varepsilon$. Set $f_R(x)=F_\varepsilon(|x|/R)$. All the original hypotheses hold.

For a rotation-invariant probability distribution centered at zero, represent independent draws after scaling by $R$ as $rU$ and $tV$, with independent radii $r,t$ and independent uniform directions $U,V$. For $d\geq2$, $C=U\cdot V$ is atomless; its uniform interval concentration modulus $\eta_d(a)=\sup_{|J|\leq a}\Pr(C\in J)$ tends to zero as $a\downarrow0$. If both radii are smaller than $1/4$, their separation is smaller than $1/2$ and outside the shell. If both are at least $1/4$, the shell condition forces $C$ into an interval of length $2\varepsilon/(rt)\leq32\varepsilon$. The mixed cases have total probability $2b(1-b)\leq1/2$, with $b$ the mass of radii less than $1/4$. Thus every radial density of mass $\lambda$, around any center, has interaction at most $\lambda^2(1/2+\eta_d(32\varepsilon))$, and energy at least $-\lambda^2(1/2+\eta_d(32\varepsilon))/2$.

Put equal masses $\lambda/(d+1)$ uniformly on disjoint balls of radius $\varepsilon R/8$ centered at the vertices of a regular simplex of side $R$. All interball distances lie in the plateau and all intraball distances outside the support. The interaction equals $\lambda^2d/(d+1)$ and the local cost
$$\lambda^s[(d+1)|B_{\varepsilon R/8}|]^{1-s}\longrightarrow0$$
as $R\to\infty$. Since $d/(d+1)>1/2$, first choose $\varepsilon$ small and then $R$ large; the energy is negative and strictly below every radial energy.

## Strict subadditivity and existence

This step is already Lions' Corollary II.1, Eq. (16), p. 121. For $0<a<1$, rescale any density of mass $a\lambda$ by $1/a$. Since $s<2$, its energy is at most $a^{-2}$ times that of the original density. Taking infima gives $I_{a\lambda}\geq a^2 I_\lambda$. Therefore
$$I_{a\lambda}+I_{(1-a)\lambda}\geq[a^2+(1-a)^2]I_\lambda>I_\lambda,$$
since $I_\lambda<0$. Theorem II.1 supplies minimizers; the strict gap excludes radial symmetry for all of them.

## Sharp limiting gap

For $\varepsilon<1/[16(d+1)]$, the shell graph of any points in $\mathbb R^d$ (edges when pairwise distance is in $[1-\varepsilon,1+\varepsilon]$) has clique number at most $d+1$. If $d+2$ points formed a clique, translate one to zero. The Gram matrix of the other $d+1$ points differs entrywise from $(I+\mathbf1\mathbf1^\top)/2$ by at most $3\varepsilon+1.5\varepsilon^2$ by polarization. The corresponding operator norm bound $(d+1)(3\varepsilon+1.5\varepsilon^2)<1/2$ forces positive definiteness despite rank at most $d$.

For $n$ iid samples from any probability distribution, Turán's inequality bounds the edge count by $n^2d/[2(d+1)]$ (the equal-weight instance of [Motzkin–Straus 1965, Theorem 1](https://doi.org/10.4153/CJM-1965-053-6)). Taking expectations, dividing by $\binom n2$ and letting $n\to\infty$ bounds the shell probability by $d/(d+1)$. Simplex balls attain exactly that value even for the smooth profile. Therefore, for fixed small $\varepsilon$, as $R\to\infty$,
$$I_\lambda(R,\varepsilon)\longrightarrow-\frac{\lambda^2d}{2(d+1)}.$$

Let $S_\varepsilon$ be the supremum of the normalized shell interaction over radial probability densities. Our radial bound gives $S_\varepsilon\leq1/2+\eta_d(32\varepsilon)$. Giving half the mass to a tiny central ball and half to a thin spherical annulus at unit radius puts every cross distance in the plateau, so $S_\varepsilon\geq1/2$. Radial truncation, normalization and convolution with a smooth radial approximate identity approximate any radial probability density in $L^1$ by bounded compactly supported radial densities. The shell interaction is continuous under this approximation; for any bounded compactly supported radial density $\rho$, the dilation $u_R(x)=\lambda R^{-d}\rho(x/R)$ has local cost $\lambda^s R^{-d(s-1)}\int\rho^s\to0$. Consequently, $I_{\mathrm{rad}}(R,\varepsilon)\to-\lambda^2 S_\varepsilon/2$, and the iterated limiting gap is
$$\lim_{\varepsilon\downarrow0}\lim_{R\to\infty}\frac{I_{\mathrm{rad}}(R,\varepsilon)-I_\lambda(R,\varepsilon)}{\lambda^2}=\frac{d-1}{4(d+1)}.$$

## Related work and scope

The historical negative answer is prior-implied: Shu (2024) supplies the critical thin-shell and simplex comparison, while Lions (1984), Corollary II.1, supplies strict subadditivity from negativity. The calculation of the limiting gap specializes these ingredients and the classical clique bound; no new historical count is claimed. [Yousefi et al. (2023), §5.1, Theorem 2](https://doi.org/10.1007/s00362-023-01436-x) already use Motzkin–Straus for the exact-distance simplex optimization with value $d/(d+1)$; our finite-width version uses the elementary Gram perturbation. The monotone-attraction results of [Carrillo et al. (2019)](https://doi.org/10.1007/s00222-019-00898-x) have different assumptions. [Lim and Seo (2026), Theorem 1.1](https://arxiv.org/abs/2611.02890v1) prove nonradial simplex-cluster ground states for small porous-medium diffusion and a different unbounded attractive–repulsive power-law interaction, outside Lions' weak-$L^p$ nonnegative-kernel hypotheses in (10).

## AI Usage

OpenAI Dot independently reproduced the shell comparison, mass scaling and limiting gap in the original note. The revised attribution identifies their earlier sources.

## AI Reviewers

Separate OpenAI Dot reviews checked the source, proof and sharp gap. A postpublication review on 30 December 2026 verified the earlier implication and corrected the attribution. No human or formal verification is claimed.

# Proof

# Statement

Let $\gamma=(\gamma_{m,n})_{m,n\ge0}$ be a complex moment sequence, represented by a finite positive Borel measure $\mu$ on $\mathbb C$ with $\gamma_{m,n}=\int z^m\bar z^n d\mu$. Write $\operatorname{PDE}(\gamma)$ for its positive definite extensions on $\mathbb N_+=\{(m,n)\in\mathbb Z^2:m+n\ge0\}$, using the involution $(m,n)^*=(n,m)$ as in [@css]. The original question [@css Section 6, p. 19 of the preprint] asks:

> Assume that $\gamma:\mathbb N\to\mathbb C$ is a complex moment sequence such that $\operatorname{PDE}(\gamma)=\{\Gamma\}$. Does it follow that $\gamma$ is determinate?

::: theorem
If every representing measure of $\gamma$ vanishes at zero, the map $$\mu\longmapsto\left(\int_{\mathbb C\setminus\{0\}} z^m\bar z^n\,d\mu\right)_{(m,n)\in\mathbb N_+}$$ is an affine bijection onto $\operatorname{PDE}(\gamma)$. Consequently, a complex moment sequence has a unique positive definite extension if and only if it is determinate and its unique representing measure vanishes at zero.
:::

The reverse implication is already [@css Theorem 6]. Their Proposition 5 states that if any representing measure has a positive atom at zero, there are infinitely many extensions. Their Eq. (2) and Lemma 2 state that an extension has a representing pair $(\mu,\nu)$, with $\mu$ on $\mathbb C\setminus\{0\}$ and $\nu$ on the unit circle, and $\mu+\nu(\mathbb T)\delta_0$ represents $\gamma$. Our proof establishes injectivity under the hypothesis that all representing measures vanish at zero.

# Proof

Suppose two representing measures $\mu_1,\mu_2$ with no atom at zero give the same extension. The zero-mass case is immediate. Write signed polar coordinates $z=r e^{i\theta}$ with $0\le\theta<\pi$ and $r\in\mathbb R\setminus\{0\}$. This is a Borel bijective change of coordinates. For every $k\in\mathbb Z_{\ge0}$ and every $j\in\mathbb Z$ of the same parity, $(m,n)=((k+j)/2,(k-j)/2)$ belongs to $\mathbb N_+$, so $$\int r^k e^{ij\theta}\,d\mu_1=\int r^k e^{ij\theta}\,d\mu_2.$$ The integrals are absolutely convergent since all even moments of $|r|$ are finite. For $k=0$, Fourier uniqueness on the circle, applied to the coordinate $e^{2i\theta}$, gives a common angular marginal $\lambda$. Disintegrate $\mu_i$ into probability kernels $\rho_{i,\theta}$ for the signed radial coordinate, with base $\lambda$. All conditional moments are finite on a common full-measure set.

For even $k$, the finite signed measure $$\left(\int r^k\,d\rho_{1,\theta}-\int r^k\,d\rho_{2,\theta}\right)d\lambda(\theta)$$ has all Fourier coefficients zero in the angular coordinate $e^{2i\theta}$. For odd $k$ the same holds after multiplication by $e^{i\theta}$. Thus the conditional moments agree almost everywhere for all $k$ simultaneously. If $\mu_1\ne\mu_2$, a positive-$\lambda$-measure set of conditional laws must differ. On this set the corresponding real Hamburger moment sequence is indeterminate.

Define the measurable function $$a(\theta)=\inf_{p\in\mathbb Q[r],\ p(0)=1}\int p(r)^2\,d\rho_{1,\theta}(r).$$ It lies in $[0,1]$; the infimum is unchanged if real polynomial coefficients are allowed, by approximation in each finite degree. For every indeterminate conditional sequence there is a representing measure with positive mass at zero, by the classical Hamburger moment theorem [@shohat Theorem 2.13], also cited in [@css Section 3]. Its mass at zero bounds $a(\theta)$ below, since the squared-polynomial integrals agree for all representing measures. Therefore $A=\int a(\theta)\,d\lambda(\theta)>0$.

Let $P(x,y)$ be any real polynomial nonnegative on $\mathbb R^2$. For each $\theta$, the radial restriction of $P$ is nonnegative on $\mathbb R$, hence is a sum of two real polynomial squares by factorization into real roots of even multiplicity and positive quadratic factors. By the definition of $a(\theta)$, every real polynomial $q$ satisfies the bound $$\int q^2\,d\rho_{1,\theta}\ge a(\theta)q(0)^2.$$ Applying this to the two squares gives $$\int P(x,y)\,d\mu_1(x+iy)\ge A P(0,0).$$ The real polynomial moment functional $L$ of $\gamma$ minus $A$ times evaluation at zero is therefore nonnegative on all globally nonnegative polynomials. By the Riesz--Haviland theorem [@haviland], it has a representing positive Borel measure $\eta$ on $\mathbb R^2$. Hence $\eta+A\delta_0$ represents $\gamma$, contrary to the hypothesis. This proves injectivity without requiring measurable selection of the alternative radial measures.

For surjectivity, a representing pair $(\mu,\nu)$ of an extension gives the representing measure $\mu+\nu(\mathbb T)\delta_0$. By the hypothesis $\nu(\mathbb T)=0$, so $\nu=0$. The extension is exactly that induced by $\mu$. Affineness follows from linearity of the integrals. Finally, if $\operatorname{PDE}(\gamma)$ is a singleton, Proposition 5 cited above ensures that every representing measure vanishes at zero. Injectivity gives determinacy, completing the proof.

# Related Work

The existence and representing-pair theory is classical; see [@css; @schmudgen]. The original authors established the implication under some algebraic support hypotheses and used equality of the angular projections. The all-degree signed radial conditional moment argument and the positive-functional step remove that restriction. Zhao's preprint dated 7 December 2026 ([Zhao, 2026](https://doi.org/10.5281/zenodo.24914714)) states in its publicly registered abstract the same equivalence between uniqueness of the positive definite extension and determinacy with no atom at the origin. We have not been able to inspect Zhao's full proof or establish whether it also contains the affine-bijection statement above. We retain the argument given here as independently obtained; no priority claim for the equivalence is made.

#### AI Usage.

OpenAI Dot developed the signed polar and conditional-moment proof and prepared this note.

#### AI Reviewers.

An independent mathematical review checked Fourier uniqueness, measurability, Hamburger indeterminacy, the Haviland argument and the original source.

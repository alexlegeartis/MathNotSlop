# Original question

Katsnelson asks whether:

> equalities (37), (38) hold under the assumption $\int_0^\infty|\phi(\tau)|\,d\tau<\infty$. *Katsnelson (2012), Remark 6; 2013 journal, p. 487. (Katsnelson 2012, 2013)*

The question already appears in the 2012 preprint (Katsnelson 2012). It concerns ordinary improper integrals at each $t>0$, not equality only as $L^2$ functions. The sine-minus packet is $\mathcal T_s^-\phi$ by (27), (31b) and (38b); the cosine subscript in the second part of (36) is a typo.

# Uniform truncation and the sharp exponent

For fixed $\sigma>0$, the integrals $$J_\sigma^\pm(R,\tau)=\int_0^R x^{\sigma-1}e^{i(\pm x+\tau\log x)}\,dx$$ are bounded uniformly in $0<R<\infty,\ \tau\in\mathbb R$ if and only if $\sigma\le1/2$. The choice of $\pm$ is immaterial by conjugation and $\tau\mapsto-\tau$.

For sufficiency let $0<\sigma\le1/2$, use phase $P(x)=x+\tau\log x$, and set $A=|\tau|$. When $A\le4$, estimate up to $8$ absolutely. On $x\ge8$, integration by parts introduces $h(x)=x^{\sigma-1}/P'(x)=x^\sigma/(x+\tau)$, which is bounded uniformly in $A\le4$ and monotone or has at most one turning point. Indeed its derivative is $x^{\sigma-1}((\sigma-1)x+\sigma\tau)/(x+\tau)^2$; absolute boundary terms plus total variation of $h$ bound the integral uniformly.

When $\tau=A\ge4$, the same $h$ on $x>0$ vanishes at both ends, has at most one turning point, and satisfies $\sup|h|=O_\sigma(A^{\sigma-1})$ by scaling $x=Au$. Integration by parts from zero is legitimate since $h(x)\to0$ there. When $\tau=-A\le-4$, the central interval $[A-\sqrt A,A+\sqrt A]$ costs $O_\sigma(A^{\sigma-1/2})$ absolutely (its lower end is at least $A/2$). On each outer side $h=x^\sigma/(x-A)$ is monotone, tends to zero at the outer endpoint, and at its inner endpoint has modulus at most $O_\sigma(A^{\sigma-1/2})$. Integration by parts therefore gives the same bound on both outer sides. Intersect every subinterval with $[0,R]$ throughout; no constant depends on this cutoff. Since $\sigma\le1/2$, the uniform estimate follows.

Conversely, suppose $\sigma>1/2$ and take $\tau=-A$ and $P(x)=x-A\log x$. On $[A,A+\sqrt A]$, $P'(A)=0$, $0<P''(x)\le1/A$, and the excursion from $P(A)$ is at most $1/2$. The real part after rotation by $e^{-iP(A)}$ gives $$|J_\sigma^+(A+\sqrt A,-A)-J_\sigma^+(A,-A)|
 \ge\cos(1/2)\int_A^{A+\sqrt A} x^{\sigma-1}\,dx
 \asymp_\sigma A^{\sigma-1/2}.$$ Thus at least one of the two truncations becomes unbounded. This is sharp for the exponential kernel estimate, not a necessity statement for $\phi\in L^1$.

# The four pointwise identities

Take the author’s normalized packets $e_\kappa^\pm(u,\tau)$, for $\kappa=c,s$, defined by (27). Writing $q_c=1/4,\ q_s=3/4$ and $d_\kappa(\tau)=2^{i\tau/2}\Gamma(q_\kappa+i\tau/2)/|\Gamma(q_\kappa+i\tau/2)|$, equations (28)–(30) give $e_\kappa^+(u,\tau)=(d_\kappa(\tau)u^{-1/2-i\tau}+d_\kappa(-\tau)u^{-1/2+i\tau})/(2\sqrt\pi)$, and $e_\kappa^-$ is the corresponding difference divided by $2i\sqrt\pi$. In particular (33) gives $|e_\kappa^\pm(u,\tau)|\le u^{-1/2}/\sqrt\pi$. His Theorem 1 already gives each individual packet’s improper transform equal to $\pm e_\kappa^\pm(t,\tau)$. Define $x_\kappa^\pm(u)=\int_0^\infty e_\kappa^\pm(u,\tau)\phi(\tau)\,d\tau$, which is absolutely convergent at each $u>0$. For any finite cutoff $R$, Fubini follows from the same absolute packet bound, since $\int_0^R2u^{-1/2}du<\infty$. Under $x=tu$, the power integrals against either sine or cosine are bounded by $C t^{-1/2}$ uniformly in $R,\tau$, via the uniform endpoint bound applied to the two exponentials. Thus the inner truncated packet transform is bounded by $C' t^{-1/2}$ uniformly in $R,\tau$, and dominated convergence against $|\phi|$ permits $R\to\infty$. By the existing individual identities, $$\lim_{R\to\infty}\sqrt{2/\pi}\int_0^R k_\kappa(tu)x_\kappa^\pm(u)\,du
 =\pm x_\kappa^\pm(t).$$ Here $k_c=\cos$ and $k_s=\sin$. This is the exact full pointwise open question.

# Related Work

Katsnelson’s Theorem 1 supplies the individual packet identities; his Theorem 2 passes to superpositions with an exponential moment. The packet method continues earlier work of Hardy and Titchmarsh (Hardy and Titchmarsh 1930). The new uniform cutoff estimate removes that moment and gives the sharp cutoff threshold for the underlying power amplitude. It does not claim that $L^1$ is necessary for every individual superposition.

# AI Usage

OpenAI Dot separated the stationary interval from the outer integrals, derived the sharp cutoff estimate, and applied it to all four pointwise identities. No computational proof or proof assistant was used.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the original endpoint, packet normalization, and upper and lower bounds for the cutoff estimate.





Hardy, G. H., and E. C. Titchmarsh. 1930. “Self-Reciprocal Functions.” *Quarterly Journal of Mathematics* 1: 196–231.





Katsnelson, Victor. 2012. “Eigenfunctions of the Cosine and Sine Transforms.” <https://arxiv.org/abs/1203.2427v1>.





———. 2013. “Eigenfunctions of the Cosine and Sine Transforms.” *Journal of Mathematical Physics, Analysis, Geometry* 9 (4): 476–95. <https://www.mathnet.ru/eng/jmag577>.





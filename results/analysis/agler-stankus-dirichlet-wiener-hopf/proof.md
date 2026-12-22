# The question

In [Part III, Section 10](https://doi.org/10.1007/BF01191619) (Agler and Stankus 1996), Agler and Stankus write: “Also observe that Proposition 6.18 implies that if (d) holds, then $T$ is similar to the Dirichlet shift. Is the converse true?” In the scalar cyclic case, Part II, equations (6.1) and (6.3) (Agler and Stankus 1995), say that (d) means the existence of a cyclic vector $g$ and an essentially bounded intercept $v$ with $$\|p(T)g\|^2=\sum_{j\ge0}j|p_j|^2+\int_{\mathbb T}v|p|^2\,dm
 \quad\text{for every }p(z)=\sum p_jz^j.$$ Here $m$ is normalized arc length, and the coefficient of the first-order term is normalized to $m$. We refute the converse already in this scalar case. The broader classification questions (a)–(d) are not addressed.

# Counterexample

On the classical Dirichlet space $\mathcal D$, give $f(z)=\sum a_jz^j$ the norm $$\|f\|_w^2=\sum_{j\ge0}j|a_j|^2+\int_{\mathbb T}w|f|^2\,dm,
 \qquad w(e^{i\theta})=1+|\theta|^{-1/4}\quad(0<|\theta|\le\pi).$$ Since $w\ge1$ and $w\in L^2(m)$, this is an equivalent Hilbert norm. For completeness, if $c_n$ is the $n$-th coefficient of $f^2$, Cauchy–Schwarz gives $$|c_n|^2\le
 \left(\sum_{j=0}^n\frac1{(j+1)(n-j+1)}\right)
 \sum_{j=0}^n (j+1)(n-j+1)|a_j a_{n-j}|^2.$$ The first factor is $2H_{n+1}/(n+2)\le1$, where $H_k=\sum_{r=1}^k1/r$. Summing proves $\|f\|_{H^4}^4\le(\sum(j+1)|a_j|^2)^2$ for polynomials and then by completion. Hölder now bounds the added integral.

The operator $T=M_z$ is similar to the ordinary Dirichlet shift by the identity. It is cyclic because the polynomials are dense, and $$\|T^n f\|_w^2=\|f\|_w^2+n\|f\|_{H^2}^2 .$$ Thus $T$ is a $2$-isometry. If $g$ gave the claimed normalized form, subtract its norm identity for $p$ from that for $zp$. The result is $\int |g|^2|p|^2\,dm=\int |p|^2\,dm$ for every polynomial $p$. Hence multiplication by $g$ on polynomials extends to an $H^2$ isometry. Because $g$ is cyclic for $T$ and $\mathcal D$ is continuously and densely included in $H^2$, this isometry is onto. It commutes with the Hardy shift and therefore preserves the orthogonal complement of $zH^2$. Thus $g$ is a unimodular constant.

The original norm identity now gives $\int(w-v)|p|^2\,dm=0$ for every polynomial $p$. By polarization, all Fourier coefficients of $w-v$ vanish; hence $v=w$ almost everywhere. This contradicts $w\notin L^\infty(m)$.

# AI Usage

An OpenAI research agent found the intercept counterexample and worked out the norm and cyclic-vector arguments.

# AI Reviewers

A separate OpenAI research agent checked the source and normalization, the norm equivalence, and the Hardy-space isometry obstruction.





Agler, Jim, and Mark Stankus. 1995. “M-Isometric Transformations of Hilbert Space, II.” *Integral Equations and Operator Theory* 23: 1–48.





———. 1996. “M-Isometric Transformations of Hilbert Space, III.” *Integral Equations and Operator Theory* 24: 379–421. <https://doi.org/10.1007/BF01191619>.





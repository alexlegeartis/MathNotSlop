# Proof

Let the block lengths at the chosen eigenvalue be $k_1\ge\cdots\ge k_r>0$ and $\sigma_h=\sum_{i=1}^{\min(h,r)}k_i$. The leading and all positive-coefficient fractional exponents defined by Konstantinov, Mehrmann and Petkov in their April 2000 preprint, p. 6, and the 2003 journal article, p. 122, are exactly
$$\{p/q:1\le p<q,\ \gcd(p,q)=1,\ q\le\sigma_p\}.$$

## Necessity
Shift the chosen eigenvalue to zero and put $F(z,t)=\det(zI-A_0-tE)$, $k=\sigma_r$. The coefficient of $t^h$ in $F$ vanishes at zero to order at least $k-\sigma_h$: factor off $\det(zI-A_0)$, use the local Smith form of the inverse resolvent with pole factors $z^{-k_i}$, and apply Cauchy--Binet to the sum of $h$-principal minors of $(zI-A_0)^{-1}E$. Thus the lower Newton hull (horizontal coordinate $k-j$ for monomial $z^j t^h$) lies above the convex polygonal function $G$ through $(\sigma_h,h)$; this is the standard Newton envelope.

A nonzero branch $z(t)=\sum_{m\ge a}c_m t^{m/e}$, $c_a\ne0$, of minimal ramification $e$ produces $e$ distinct root-of-unity conjugate branches, all of valuation $a/e$. The sum of the first $e$ local root valuations is at least $G(e)$ by the Newton polygon rule, but at most $a$. Hence $e\le\sigma_a$. The modulus has an expansion with exponents in $\frac1e\mathbb N$, since for $u=t^{1/e}>0$, $z=u^a v(u)$ and $|z|=u^a\sqrt{v(u)\overline{v(\bar u)}}$. Any nonzero coefficient at reduced $p/q<1$ has $e=q\ell$, $a\le p\ell$, so $q\ell\le\sigma_{p\ell}\le\ell\sigma_p$ by nonincreasing block sizes. This proves necessity even for signed or complex coefficients.

## Construction
Given reduced $p/q$ satisfying $q\le\sigma_p$, it suffices to realize the polynomial $z^q-t^p$ by an affine real pencil $C+tD$ with $C$ of any prescribed nilpotent Jordan type partitioning $q$ into at most $p$ parts.

Choose cyclic heights $h_i\ge0$ summing to $p$, positive exactly at the desired partition breaks. Set $b_{i+1}=b_i+p-qh_i$, shifting all $b_i$ nonnegative. The $q$ residues mod $q$ are distinct. For $T=w^q$ the module $M=\bigoplus_{i=0}^{q-1}w^{b_i}\mathbb R[T]$ has finite monomial codimension $g$ in $\mathbb R[w]$; multiplication by $w^p$ sends generator $i$ to $T^{h_i}$ times generator $i+1$. Its action on $M/TM$ has the required Jordan type.

Choose $N$ large enough to contain all missing monomials and let $\ell=qN+1-g>0$. Choose $\ell$ distinct nonzero evaluation points $a_j$ with independent evaluations on polynomials of $M$ of degree at most $qN$ (successively avoid the zeros of a nonzero polynomial in the remaining kernel, or use positive distinct points by Descartes' rule). Put
$$V_m=\{f\in M:\deg f\le q(N+m),\ f(a_j)=0\ \forall j\}.$$
Then $\dim V_m=qm$, $V_0=0$, and $V_m=V_1\oplus TV_{m-1}$, since a polynomial in the intersection has quotient by $T$ in $V_0$. Thus $M'=\bigcup_mV_m$ is free over $\mathbb R[T]$ with a basis of $V_1$ as its $q$ generators. Multiplication by $w^p$ maps $V_1$ into $V_2=V_1\oplus TV_1$, so its matrix is $C+TD$.

Inclusion gives an isomorphism $M'/TM'\simeq M/TM$: if $Tf\in M'$ with $f\in M$, then $f(a_j)=0$ for all $j$; and to represent $f\in M$ modulo $TM$, subtract $T f_1$ with $f_1(a_j)=a_j^{-q}f(a_j)$, possible by evaluation surjectivity. This proves the Jordan assertion for $C$. Over $\mathbb R(T)$ both modules span $\mathbb R(w)$ of degree $q$ (multiply by $\prod_j(T-a_j^q)$ to map $M$ into $M'$). By coprimality $w^p$ generates that extension and its multiplication has characteristic polynomial $z^q-T^p$.

Finally take invariant initial segments of at most $p$ Jordan blocks, totaling $q$ dimensions, and transfer the pencil by similarity. Extend the perturbation by zero on the remaining coordinates. The selected invariant subspace contributes roots $(z-\lambda)^q=t^p$ and each displacement modulus is $t^{p/q}$. For a real matrix with nonreal $\lambda$, pair the perturbation with its conjugate on the matching conjugate blocks. Positive rescaling of the perturbation imposes its prescribed nonzero norm without changing exponents.

Every allowable fraction is realized as leading, proving the stated equality. The source's 2003 example $J_3\oplus J_2$ has precisely its seven listed fractions; in particular $1/4$ is impossible.

## Attribution
- [Original 2000 preprint, p. 6](https://www.tu-chemnitz.de/sfb393/Files/PDF/sfb00-17.pdf#page=8), revised [2003 publication](https://doi.org/10.1155/S1110757X0320512X).
- [Moro, Burke and Overton (1997)](https://doi.org/10.1137/S0895479895294666), Newton envelope and generic exponents.
- Polynomial interpolation construction and the full exact exponent classification developed by OpenAI Dot and independently reviewed by another OpenAI Dot agent.

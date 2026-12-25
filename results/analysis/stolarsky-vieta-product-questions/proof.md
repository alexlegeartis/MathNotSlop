## Four questions

Let $\mathcal A$ be the strictly decreasing positive sequences $\alpha=(\alpha_n)$ with $\sum_n\alpha_n=1$. Stolarsky (Stolarsky 1980, (1.3)--(1.4)) defines on the slit plane $$C_\alpha(z)=(z-1)\prod_{n\ge1}\frac{2}{1+z^{\alpha_n}},$$ using principal powers. After log-concavity he asks about

> *"actual concavity"* *[p. 218](https://msp.org/pjm/1980/89-1/pjm-v89-n1-p23-s.pdf#page=11)*

and, following his univalence theorem, which inverses $E_\alpha$

> *"can be extended to an entire function."* *[p. 219](https://msp.org/pjm/1980/89-1/pjm-v89-n1-p23-s.pdf#page=12)*

The last page of his proof of uniqueness leaves open

> *"linear independence of three or more Vieta products"* *"the inhomogeneous problem for two products."* *[p. 226](https://msp.org/pjm/1980/89-1/pjm-v89-n1-p23-s.pdf#page=19)*

Here the coefficient field comprises functions meromorphic on a neighborhood of the entire unit circle. We address the general finite-family assertion, not the possible separate triple case.

## Strict concavity

Put $f(x)=\prod_n2/(1+x^{\alpha_n})$ and $s(x)=\sum_n\alpha_n x^{\alpha_n}/(1+x^{\alpha_n})$. Normal convergence of logarithms and their first two derivatives on compact positive intervals follows from $\sum_n\alpha_n=1$ (each first derivative in absolute value is at most $\alpha_n/x$, and each second derivative is bounded by a constant times $\alpha_n$ on the compact interval). Then $0<s<1$, $0<xs'\le s$, and $$f'/f=-s/x,\qquad f''/f=(s^2+s-xs')/x^2>0.$$ Thus for $x>1$, $$x^2 C_\alpha''/f=-2sx+(x-1)(s^2+s-xs')<-2s<0.$$ For $x\le1$, use $C_\alpha''=2f'+(x-1)f''<0$. In fact $C_\alpha$ is a Pick function for every $\alpha$. For $\operatorname{Im}z>0$ put $\theta=\arg z\in(0,\pi)$. We have $\theta<\arg(z-1)<\pi$, whereas $0<\arg(1+z^{\alpha_n})<\alpha_n\theta$. The convergent sum of the denominator arguments is at most $\theta$. The product therefore has argument in $(0,\pi)$. The classical Löwner characterization implies operator monotonicity, and operator concavity follows by applying the nonnegative operator monotone theorem to $C_\alpha(x+\epsilon)-C_\alpha(\epsilon)$ and letting $\epsilon\downarrow0$. The scalar proof needs no such input.

## Entire inverse only in the dyadic case

The local inverse exists at $z=1$ since $C_\alpha(1)=0$ and $C_\alpha'(1)=1$. Writing $z=e^w$ gives its meromorphic lift $$F_\alpha(w)=\frac{2\sinh(w/2)}{D_\alpha(w)},\qquad
 D_\alpha(w)=\prod_n\cosh(\alpha_n w/2).$$ The denominator is entire by compact convergence from $\sum_n\alpha_n^2<\infty$; its zeros come precisely from factors, with summed multiplicities (the tail converges to a nonzero product off these zeros). If an entire $E$ extends the local inverse, then $E(F_\alpha(w))=e^w$ near zero and hence on the connected complement of the discrete poles. At a genuine pole $w_0$, $F_\alpha$ maps a small punctured neighborhood onto a set containing the exterior of a sufficiently large disk, by the open mapping theorem for $1/F_\alpha$. Therefore $E$ is bounded outside a disk, hence constant by Liouville, contradicting $E'(0)=1$. So every denominator zero must cancel a simple numerator zero at $2\pi i k$. From the first positive imaginary zero of each factor we obtain $\alpha_n=1/(2m_n)$ for an integer $m_n\ge1$. Its zeros at positive imaginary height correspond to the odd multiples of $m_n$. These sets for two integers intersect if and only if their $2$-adic valuations agree, by taking the product of their odd parts. Since numerator zeros are simple the valuations are pairwise distinct. Thus $$1=\sum_n\frac1{2m_n}\le\sum_n2^{-v_2(m_n)-1}
        \le\sum_{k\ge0}2^{-k-1}=1.$$ Equality forces every valuation to occur and every odd part to equal one. Strict decrease yields $\alpha_n=2^{-n}$. Conversely the classical Vieta--Carlson identity (Carlson 1972) gives $C_\alpha(z)=\log z$ for these exponents, so $E(w)=e^w$ is entire. This proof covers all local inverses, even without global univalence.

## A four-product homogeneous relation

Let $t=z^{1/20}$, $J=\{1,2,\dots,7\}$, and $$B_1=\{2,7\},\ B_2=\{4,5\},\
 B_3=\{1,2,6\},\ B_4=\{1,3,5\}.$$ All $B_i$ sum to nine, so $A_i=J\setminus B_i$ sum to nineteen. Define distinct admissible sequences by decreasing heads $\{a/20:a\in A_i\}$ and common tail $\{2^{-n}/20:n\ge1\}$. Let $P_B(t)=\prod_{b\in B}(1+t^b)$. The functions $C_i$ are a common analytic factor times $2^{|A_i|}P_{B_i}(t)$, since the common factor includes the tail product and the denominator $P_J(t)$. Direct expansion gives $$P_{B_1}+P_{B_4}=P_{B_2}+P_{B_3}
     =2+\sum_{j=1}^8t^j+2t^9 .$$ As $|A_1|=|A_2|=5$ and $|A_3|=|A_4|=4$, this yields $C_1+2C_4=C_2+2C_3$, refuting universal finite-family homogeneous independence even with constant coefficients. There is no assertion here about exact triples.

## Inhomogeneous independence of a pair

For distinct $\alpha,\beta$ suppose $r_1C_\alpha+r_2 C_\beta=r_0$ on the slit part of a neighborhood $U$ of the circle, with $r_j$ meromorphic there. Let $P_\alpha(w)=\prod_n(1+e^{\alpha_n w})/2$, the entire moment-generating function of the law $\mu_\alpha$ of $\sum_n\alpha_n\xi_n$, with independent fair Bernoulli $\xi_n\in\{0,1\}$. This law on $[0,1]$ is symmetric under $x\mapsto1-x$, and atomless: conditional on the tail after $n$, subsets giving the same sum form an antichain since every coefficient is positive. Sperner's theorem (Sperner 1928) bounds its probability by $2^{-n}\binom n{\lfloor n/2\rfloor}\to0$, uniformly in the tail. The same holds for $\mu_\beta$.

Use $C_\alpha(e^w)=(e^w-1)/P_\alpha(w)$ and clear poles of the coefficients $r_1,r_2,r_0/(z-1)$ by a common polynomial on a smaller annulus containing the circle. We obtain holomorphic $a,b,c$ on that annulus with $$a(e^w)P_\beta(w)+b(e^w)P_\alpha(w)
        =c(e^w)P_\alpha(w)P_\beta(w).$$ The identity extends to its vertical logarithmic strip, and the Laurent coefficient sequences $a_n,b_n,c_n$ are absolutely summable by Cauchy estimates. At $w=it$, uniqueness of Fourier transforms of finite complex measures yields $$\sum_n a_n\tau_n\mu_\beta+\sum_n b_n\tau_n\mu_\alpha
        =\sum_n c_n\tau_n\nu,\qquad \nu=\mu_\alpha*\mu_\beta ,$$ where $\tau_n$ translates by $n$. Let $\nu_0=\nu|_{(0,1)}$ and $\nu_1=\tau_{-1}\nu|_{(1,2)}$. All measures are atomless, so restricting the identity to $(n,n+1)$ and translating back gives $$a_n\mu_\beta+b_n\mu_\alpha=c_n\nu_0+c_{n-1}\nu_1.$$ If $c$ is nonzero then $(c_n)$ and $(c_{n-1})$ are linearly independent, as no nonzero bilateral geometric sequence is in $\ell^1(\mathbb Z)$. Two rows therefore have invertible coefficient matrix on the right; both $\nu_0,\nu_1$ are linear combinations of the symmetric measures $\mu_\alpha,\mu_\beta$. But the symmetry of $\nu$ around one makes $\nu_1$ the reflection of $\nu_0$ around $1/2$. Consequently $\nu_1=\nu_0$, implying $$P_\alpha(w)P_\beta(w)=(1+e^w)
                         \int_{(0,1)}e^{wx}\,d\nu_0(x).$$ At $w=i\pi$ this vanishes, whereas $P_\alpha(i\pi)=e^{i\pi/2}\prod_n\cos(\pi\alpha_n/2)\ne0$ (all factors positive and the squared exponents summable), and similarly for $\beta$. Contradiction. Thus $c=0$, and $a_n\mu_\beta+b_n\mu_\alpha=0$ for all $n$. The laws are distinct: equality of their moment-generating functions would give $D_\alpha=D_\beta$; the first positive imaginary zero identifies the largest exponent, and canceling this common factor and repeating identifies all exponents, contrary to distinctness. Therefore $a=b=0$ and all original coefficients vanish, as required.

## Related Work

Stolarsky (Stolarsky 1980, Theorem 3) already proved homogeneous pairwise independence and uniqueness. The dyadic sufficiency is Carlson's classical formula (Carlson 1972). The methods above use classical entire-function theory, the Löwner characterization (Löwner 1934), and Sperner's theorem (Sperner 1928). Related studies of other infinite products and Bernoulli convolutions do not directly address the four clauses in this normalization and coefficient field. Literature and recent AI-assisted searches found no exact matching answers; no assertion of absolute firstness is made.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the proof and its scope, including infinite-product convergence, pole cancellation, dyadic valuations, the four polynomial products, and the Fourier cell-reflection contradiction. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-carlson .csl-entry}
Carlson, B. C. 1972. "[The logarithmic mean]{.nocase}." *American Mathematical Monthly* 79: 615--18.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-loewner .csl-entry}
Löwner, Karl. 1934. "[Über monotone Matrixfunktionen]{.nocase}." *Mathematische Zeitschrift* 38: 177--216.
:::

::: {#ref-sperner .csl-entry}
Sperner, Emanuel. 1928. "[Ein Satz [ü]{.nocase}ber Untermengen einer endlichen Menge]{.nocase}." *Mathematische Zeitschrift* 27: 544--48.
:::

::: {#ref-stol .csl-entry}
Stolarsky, Kenneth B. 1980. "[Mapping properties, growth, and uniqueness of Vieta (infinite cosine) products]{.nocase}." *Pacific Journal of Mathematics* 89: 209--27. <https://doi.org/10.2140/pjm.1980.89.209>.
:::
:::

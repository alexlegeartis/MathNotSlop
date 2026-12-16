# Sofi's Hilbert-space question for ranges of vector measures (2012)

Alexey Kravatskiy  
Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original Question

Let $\ell_p\{X\}$ denote the absolutely $p$-summable sequences in $X$. Let $R^v_{bv}(X)$ denote those sequences in $X$ contained in the range of a countably additive vector measure of bounded variation whose values lie in a Banach space containing $X$ isometrically. [Sofi (2007), Theorem 3.4](https://matematicas.unex.es/~extracta/Vol-22-3/22J3Sofi.pdf#page=11), characterizes Hilbert spaces up to isomorphism by requiring this for every norm-null sequence. [Sofi (2012), Problem 2.9, p. 1041](https://doi.org/10.2298/FIL1205037S), asks:

> Given $p>2$ such that $\ell_p\{X\}\subset R^v_{bv}(X)$, does it follow that $X$ is Hilbertian?

## Theorem

For $2<p<\infty$ and $2\le r<\infty$, over either field,

$$
\ell_p\{\ell_r\}\subset R^v_{bv}(\ell_r)
\quad\Longleftrightarrow\quad
\frac1p\ge \frac12-\frac1r.
$$

In particular, $\ell_{2p/(p-2)}$ answers the question in the negative for each $p>2$.

## Proof

For a bounded sequence $(x_i)$ in $X$ let $T_x:\ell_1\to X$ send $e_i$ to $x_i$. By [Sofi (2007), Proposition 2.1(iii)](https://matematicas.unex.es/~extracta/Vol-22-3/22J3Sofi.pdf#page=5), $(x_i)\in R^v_{bv}(X)$ if and only if $T_x$ is absolutely $1$-summing. Its norm $\pi_1(T_x)$ is the least $C$ in $\sum_k\|T_xv_k\|\le C\sup_{\|b\|_\infty\le1}\sum_k|b(v_k)|$ for all finite test families.

**Upper bound.** First take the endpoint $r=2p/(p-2)$ and put $\theta=2/p=1-2/r$. Work with a finite matrix over $\mathbb C$ and write $a_i=\|x_i\|_r$ for each nonzero column. Use the strip family

$$
x_i(z)_j=a_i^{z/\theta}\frac{x_{ij}}{|x_{ij}|}
  \left(\frac{|x_{ij}|}{a_i}\right)^{r(1-z)/2},
\qquad 0\le\operatorname{Re}z\le1,
$$

with every zero entry identically zero. The matrix $T_z$ with these columns equals $T_x$ at $\theta$. On the left boundary its columns have $\ell_2$ norms at most one, so $\pi_1(T_{it}:\ell_1^n\to\ell_2^d)\le K$ by Grothendieck's theorem. On the right boundary the moduli of the entries in column $i$ are at most $a_i^{1/\theta}$. Factor through the inclusion $\ell_1^n\to\ell_2^n$, whose $1$-summing norm is at most $K$. The remaining matrix from $\ell_2^n$ to $\ell_\infty^d$ has norm at most $(\sum_i a_i^{2/\theta})^{1/2}$ by rowwise Cauchy–Schwarz.

To apply the three-lines theorem, fix the input family $v_k$ and let $B=\sup_{\|b\|_\infty\le1}\sum_k|b(v_k)|$. Choose $u_k$ in the $\ell_{r'}^d$ unit ball with bilinear pairing $\langle u_k,T_\theta v_k\rangle=\|T_\theta v_k\|_r$. Replace each nonzero dual entry by

$$
u_{kj}(z)=\frac{u_{kj}}{|u_{kj}|}|u_{kj}|^{r'(1+z)/2}.
$$

Keep its zero entries zero. Since $r'(1+\theta)/2=1$, these give the original tests at $\theta$, and the tests have norm at most one in $\ell_2$ and $\ell_1$ on the two boundary lines, respectively. Applying three lines to $\sum_k\langle u_k(z),T_zv_k\rangle$ gives

$$
\sum_k\|T_xv_k\|_r
 \le KB\left(\sum_i a_i^{2/\theta}\right)^{\theta/2}
 =KB\left(\sum_i a_i^p\right)^{1/p}.
$$

For real inputs the complex weak-$\ell_1$ denominator is at most twice the real denominator, by taking real and imaginary parts. The estimate passes to infinite lists by finite input and output coordinate truncations on each finite summing test. For $r>2$ and $p\le 2r/(r-2)$ use the endpoint and inclusion of scalar $\ell_p$ into $\ell_{2r/(r-2)}$; for $r=2$ use Grothendieck directly.

**Lower bound.** If the range inclusion holds, $x\mapsto T_x$ from $\ell_p(\ell_r)$ into the $1$-summing ideal has closed graph: $\pi_1$ dominates the operator norm and $\|T_x-T_y\|=\sup_i\|x_i-y_i\|$. Thus $\pi_1(T_x)\le C\|x\|_{\ell_p(\ell_r)}$ for a uniform $C$.

For a Sylvester Hadamard matrix $H_N$ of order $N=2^k$, let $T=N^{-1/r}H_N$ on the first $N$ coordinates. Its column norms are one. Use the input vectors $v_j=H_N^{\mathsf T}e_j$. The summing numerator is $N^{2-1/r}$, and its denominator is at most $\sqrt N\sup_{\|b\|_\infty\le1}\|H_N b\|_2\le N^{3/2}$ because $H_NH_N^{\mathsf T}=NI$. Therefore $N^{1/2-1/r}\le \pi_1(T)\le C N^{1/p}$ for every such $N$, proving the necessary inequality.

Finally, $\ell_r$ is not isomorphic to Hilbert for $r>2$. The mean squared norm of signed sums of $m$ basis images under any such isomorphism grows at least linearly in $m$ by the Hilbert identity, but boundedness gives $O(m^{2/r})$.

## Related Work

[Sofi (2007), Theorem 3.4](https://matematicas.unex.es/~extracta/Vol-22-3/22J3Sofi.pdf#page=11), proves that requiring the same superspace range property for all norm-null sequences characterizes Hilbert spaces. Requiring an $X^{**}$-valued witness instead is a different condition; see his Theorem 3.5(iii). [Kwapień (1968)](https://doi.org/10.4064/sm-29-3-327-337) extends Grothendieck's theorem for general bounded $\ell_1\to\ell_r$ maps with a different summing exponent; here that exponent remains $1$ and the hypothesis concerns the column norms. No priority claim is made.

## AI Usage

OpenAI Dot, using GPT-6.3 Astra with Max reasoning, developed the argument and prepared the manuscript.

## AI Reviewers

A separate OpenAI Dot run checked the two endpoint estimates, the interpolation tests, the limiting and real-scalar arguments, the Hilbert-space obstruction, and the Hadamard lower bound.

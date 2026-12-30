# Failure of weak extrapolation at the L log L endpoint (2007)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

A positive linear operator can satisfy the weak-type estimates $\|Tf\|_{p,\infty}\le C/(p-1)\|f\|_p$ uniformly for $1<p\le p_0$ and still fail to map $L\log L$ to weak $L^1$. The construction uses disjoint finite-rank blocks with truncated weak-$L^1$ outputs and lacunary logarithmic input sizes. It is also atomically approximable in the sense of Carro, Colzani and Sinnamon, answering their abstract extrapolation question in the negative.

## Original question and theorem

Carro, Colzani and Sinnamon [1, p. 1] ask whether the restricted estimate
$$
\|T1_E\|_{p,\infty}\le \frac{|E|^{1/p}}{p-1}\qquad(1<p\le p_0)
$$
implies boundedness from the Orlicz space $L\log L$ to $L^{1,\infty}$. The question is motivated by Fourier convergence, but is posed for an abstract operator. Their Definition 2.2 also formulates an atomic approximation framework.

**Theorem.** For every finite $p_0>1$ there is a positive linear operator $T:L^1+L^\infty\to L^0$ on $\mathbb R$, supported in the unit interval in both variables and continuous in measure, such that
$$
\|Tf\|_{p,\infty}\le\frac{C_{p_0}}{p-1}\|f\|_p,\qquad 1<p\le p_0,
$$
but $Tf\notin L^{1,\infty}$ for some nonnegative $f\in L\log L$. Moreover, $T$ is $(\varepsilon,\delta)$-atomic approximable in the sense of [1, Definition 2.2]. Here $\|h\|_{p,\infty}=\sup_{\lambda>0}\lambda|\{|h|>\lambda\}|^{1/p}$. Scaling $T$ by $C_{p_0}^{-1}$ gives the exact constant in the question. The same example works on the unit probability interval.

The lacunary-input and weak-$L^1$-spike construction is due to Konyagin, as reported by Hagelstein [2]. The following truncation and choice of logarithmic input sizes additionally control the varying weak-$L^p$ norms simultaneously.

## Construction

For $m\ge1$ let $b_m=2^{-m-2}$. Choose pairwise disjoint intervals $J_m\subset(0,1)$ with length $b_m$. Choose an integer $N_m\ge \exp(4^m+4)$ and a finite real number
$$
 \ell_m\ge\max(4\log N_m,\log(1/b_m),2).
$$
For $1\le j\le N_m$, set $L_{mj}=2^{j-1}\ell_m$ and $a_{mj}=b_m e^{-L_{mj}}$. Since $2^{j-1}\ge j$ and $\ell_m\ge2$, the sum of the $a_{mj}$ over $j$ is less than $b_m$. Thus all input intervals $I_{mj}$ can be chosen pairwise disjoint in $(0,1)$, with lengths $a_{mj}$. Choose $k_{mj}\in C_c^\infty(I_{mj})$ with $0\le k_{mj}\le1$ and $k_{mj}=1$ on the central subinterval $H_{mj}$ of length $a_{mj}/2$.

Equip $J_m$ with normalized Lebesgue probability measure. Let $U_{m1},\ldots,U_{mN_m}$ be independent uniform $(0,1)$ random variables on it. This is possible explicitly: transfer the interval affinely to $(0,1)$, take its binary digits away from the countable dyadic ambiguities, and use the $N_m$ disjoint interleaved subsequences as binary expansions of the $N_m$ variables. Uniformity and independence on dyadic rectangles follow from cylinder lengths, and extend to Borel sets. Put
$$
 g_{mj}=\min(N_m,U_{mj}^{-1}).
$$
They obey, for $\lambda>0$,
$$
 1\le g_{mj}\le N_m,\quad
 \Pr(g_{mj}>\lambda)\le \lambda^{-1},\quad
 \mathbb E g_{mj}=1+\log N_m,\quad
 \mathbb E g_{mj}^2=2N_m-1.
$$
The last identities follow by integrating the tail $1/\lambda$ on $1\le\lambda<N_m$ and the constant tail 1 below 1, with the second-moment formula $2\int_0^\infty\lambda\Pr(g>\lambda)\,d\lambda$. Values at the endpoint $N_m$ are immaterial.

Define
$$
 Tf(x)=\frac1{b_m}\sum_{j=1}^{N_m}
    L_{mj}g_{mj}(x)\int_{\mathbb R}f(y)k_{mj}(y)\,dy,\quad x\in J_m,
$$
and $Tf(x)=0$ otherwise. Every displayed sum is finite, however large. Every integral is finite for $f\in L^1+L^\infty$, because $k_{mj}$ is bounded and integrable. The operator is therefore well-defined, linear, positive, and $|Tf|\le T|f|$.

## A block weak-norm lemma

Suppress $m$. Let $c_j\ge0$ and $S=\sum_j c_jg_j$ on the normalized probability block. If all $c_j=0$, the bound below is immediate. Otherwise put $B=\sum_j\sqrt{c_j}>0$ and $A=B^2$. For positive coefficients let $w_j=\sqrt{c_j}/B$. The $w_j$ sum to 1, so
$$
 \Pr(S>\lambda)\le
 \sum_{c_j>0}\Pr(c_jg_j>\lambda w_j)
 \le\frac1\lambda\sum_{c_j>0}\frac{c_j}{w_j}
 =\frac{A}{\lambda}.
$$
Also $S\le N\sum c_j\le NA$. Consequently, for $p>1$ and $\alpha=1-1/p$, the weak norm on the normalized block satisfies
$$
 \|S\|_{p,\infty}\le A^{1/p}(NA)^\alpha=N^\alpha A
 =N^\alpha\left(\sum_j\sqrt{c_j}\right)^2.
$$
Indeed if $\lambda>NA$ the distribution is zero, and otherwise $\lambda\Pr(S>\lambda)^{1/p}\le A^{1/p}\lambda^\alpha$. No independence is needed for this lemma.

## Arbitrary input weak (p,p) estimate

Let $f\in L^p$, $1<p\le p_0$, $\alpha=1-1/p$. Within block $m$, suppress $m$ again, and let $t_j=\|f1_{I_j}\|_p$, $c_j=L_j\int|f|k_j$. Hölder's inequality gives $c_j\le L_ja_j^\alpha t_j$. Passing from normalized probability to actual Lebesgue measure on the block, and dividing the output by $b$, multiplies the weak norm by $b^{1/p-1}=b^{-\alpha}$. Using the block lemma,
$$
 \|Tf\,1_{J_m}\|_{p,\infty}
 \le b^{-\alpha}N^\alpha\left(\sum_j
 \sqrt{L_ja_j^\alpha t_j}\right)^2
 =\left(\sum_j\sqrt{M_jt_j}\right)^2,
 \qquad M_j=L_je^{-\alpha(L_j-\log N)}.
$$
Our choice $L_j\ge4\log N$ yields $M_j\le L_je^{-3\alpha L_j/4}$.

With $\beta=p/(2p-1)\in(1/2,1)$, apply Hölder to $\sum_j\sqrt{M_j}\sqrt{t_j}$ with conjugate exponents $2p/(2p-1)=2\beta$ and $2p$, then square:
$$
 \left(\sum_j\sqrt{M_jt_j}\right)^2
 \le\left(\sum_j M_j^\beta\right)^{1/\beta}
       \left(\sum_j t_j^p\right)^{1/p}.
$$
The prefactor is at most $C/\alpha$ with a single numerical $C$. To see this, put $z_j=\alpha L_j$, so successive $z_j$'s double. Uniformly for all $\beta\in[1/2,1]$,
$$
 \sum_j z_j^\beta e^{-3\beta z_j/4}\le
 \frac1{1-2^{-1/2}}+
    \sum_{r=0}^\infty 2^{r+1}e^{-(3/8)2^r}
 =C_*<\infty .
$$
For $z_j\le1$, sum the backward geometric progression from its largest term; for $z_j>1$, each half-open dyadic annulus $[2^r,2^{r+1})$ contains at most one term, bounded as displayed. Thus
$$
 \left(\sum_j M_j^\beta\right)^{1/\beta}
 \le\alpha^{-1} C_*^{1/\beta}\le \alpha^{-1}C_*^2.
$$
Since $\alpha^{-1}=p/(p-1)\le p_0/(p-1)$, we have proved
$$
 \|Tf1_{J_m}\|_{p,\infty}
 \le \frac{C_*^2p_0}{p-1}
    \left(\sum_{j=1}^{N_m}\|f1_{I_{mj}}\|_p^p\right)^{1/p}.
$$
This handles the entire interval $1<p\le p_0$, including the limit $p\downarrow1$, with no constant depending on the block, $N_m$, or its tiny input lengths.

Finally, the output blocks are disjoint. For any $\lambda>0$, their distribution functions add, and the preceding inequality gives
$$
 |\{|Tf|>\lambda\}| \le
 \left(\frac{C_*^2p_0}{(p-1)\lambda}\right)^p
 \sum_{m,j}\|f1_{I_{mj}}\|_p^p
 \le
 \left(\frac{C_*^2p_0\|f\|_p}{(p-1)\lambda}\right)^p
$$
because the input intervals are disjoint. Taking the supremum proves the claimed full weak $(p,p)$ estimate, and hence the exact restricted estimate after scaling. It also implies the restricted Lorentz-domain formulation $L^{p,1}\to L^{p,\infty}$: by the layer-cake representation and Minkowski $\|f\|_p\le\int_0^\infty|\{|f|>t\}|^{1/p}\,dt$, with the usual normalization of the Lorentz norm.

## A single L log L input failing weak L1

Within block $m$, choose
$$
 f^{(m)}=\sum_{j=1}^{N_m}\frac{2}{N_m a_{mj}L_{mj}}1_{H_{mj}}.
$$
Its $j$-th input moment is $1/(N_mL_{mj})$. Consequently
$$
 Tf^{(m)}=b_m^{-1}\overline g_m\quad\text{on }J_m,\qquad
 \overline g_m=N_m^{-1}\sum_{j=1}^{N_m}g_{mj},
$$
and is zero off that output block.

Let $\Phi(t)=t\log(e+t)$, a convex Young function equivalent to the standard $L\log L$ growth, and zero at zero. Since $a_{mj}<1$, $N_m,L_{mj}\ge1$, and $\log(1/a_{mj})=L_{mj}+\log(1/b_m)\le2L_{mj}$,
$$
 \log\left(e+\frac{2}{N_ma_{mj}L_{mj}}\right)
 \le\log(e+2)+\log(1/a_{mj})\le3L_{mj}.
$$
Using $|H_{mj}|=a_{mj}/2$, this shows
$$
 \int\Phi(f^{(m)}) \le \sum_{j=1}^{N_m}\frac{3}{N_m}=3.
$$
Thus these inputs have uniformly bounded Orlicz modular (and Luxemburg norm at most 3 by convexity).

Independence gives $\mathbb E\overline g_m=1+\log N_m=:d_m$ and
$$
 \operatorname{Var}(\overline g_m)
 =N_m^{-2}\sum_j\operatorname{Var}(g_{mj})\le2.
$$
Chebyshev therefore gives
$$
 \Pr(\overline g_m\ge d_m/2)\ge1-8/d_m^2\ge 1/2
$$
by the choice of $N_m$. Hence in actual Lebesgue measure,
$\big|\{Tf^{(m)}>d_m/(4b_m)\}\big|\ge b_m/2$, so
$$
 \|Tf^{(m)}\|_{1,\infty}\ge d_m/8.
$$
The strict threshold in this line avoids any issue with atoms of the truncated distribution.

Define the single input $f=\sum_{m=1}^\infty 2^{-m}f^{(m)}$. Since the block inputs have disjoint supports, convexity and $\Phi(0)=0$ imply
$$
 \int_{\mathbb R}\Phi(f)
 =\sum_m\int\Phi(2^{-m}f^{(m)})
 \le3\sum_m2^{-m}<\infty .
$$
In particular $f\in L\log L\subset L^1$. On $J_m$ its output equals $2^{-m}Tf^{(m)}$. As weak norms dominate those of restrictions,
$$
 \|Tf\|_{1,\infty}\ge \frac{2^{-m}d_m}{8}
 \ge \frac{2^{-m}4^m}{8}
 \quad\text{for every }m.
$$
Therefore $Tf\notin L^{1,\infty}$, even after scaling $T$ to the precise constant required by the original question.

## Exact atomic approximability and continuity

Definition 2.2 of [1] requires a sublinear $T:L^1+L^\infty\to L^0$, with approximants $T_M$ satisfying: for every $\varepsilon>0$, each $T_M$ maps mean-zero $L^1$ atoms supported in cubes of sufficiently small volume $\delta$ to $L^1+L^\infty$ with norm at most $\varepsilon$ times the atom's $L^1$ norm; $|T_M\chi_E|\le |T\chi_E|$; and $(Tf)^*(t)\le\liminf_M(T_M f)^*(t)$ for $|f|\le1$, $f\in L^1$, $t>0$.

Set $T_M=1_{\cup_{m\le M}J_m}T$. This is finite rank with bounded output factors $b_m^{-1}L_{mj}g_{mj}$ and bounded input functionals with smooth compactly supported $k_{mj}$. For any mean-zero $a\in L^1$ supported in an interval $Q$ of length at most $\delta$, choose any $y_0\in Q$. Then
$$
 \left|\int ak_{mj}\right|
 =\left|\int_Q a(y)\big(k_{mj}(y)-k_{mj}(y_0)\big)\,dy\right|
 \le \omega_{k_{mj}}(\delta)\|a\|_1,
$$
where the moduli of continuity tend to zero because the kernels are smooth with compact support. There are finitely many terms in $T_M$, so $\|T_Ma\|_\infty\le\varepsilon\|a\|_1$ for small enough $\delta$. The $L^1+L^\infty$ norm is no greater than the $L^\infty$ norm. This gives the atom estimate. Characteristic functions meet the pointwise inequality by output truncation. In fact for every input $f$, $|T_Mf|\uparrow|Tf|$ pointwise, and distribution functions increase to the full distribution. Thus the decreasing rearrangements increase to $(Tf)^*(t)$: for any $0\le s<(Tf)^*(t)$ the full distribution at $s$ exceeds $t$, so eventually the truncated distribution at $s$ exceeds $t$. This proves the required rearrangement inequality, including the case of infinite value by taking arbitrary finite $s$.

For continuity, $\int fk_{mj}$ is bounded as a functional on $L^1+L^\infty$, because for a decomposition $f=u+v$,
$$
 |\int fk_{mj}|\le\|k_{mj}\|_\infty\|u\|_1+\|k_{mj}\|_1\|v\|_\infty.
$$
Thus each $T_M$ is continuous into $L^\infty$. For a sequence of inputs converging in $L^1+L^\infty$, truncate the common output to the first $M$ blocks: its complement in the support has measure $\sum_{m>M}b_m\to0$, irrespective of the inputs. This proves convergence in measure of the full outputs. The same reasoning gives continuity for $L^0$ with its local convergence-in-measure topology. Scaling preserves all properties. The counterexample satisfies the paper's abstract assumptions and the additional approximation conditions. 


## Related work and scope

Konyagin's example, reported by Hagelstein [2, Example 1], uses lacunary input masses and shifted, untruncated weak-$L^1$ output spikes. Its output spikes have infinite weak-$L^p$ norm for $p>1$. Lykov [3, Theorem 11 and Remarks 6–7] develops the fixed-target quasi-Banach-space version and discusses finite-dimensional linear blocks. These are antecedents of the construction. The new ingredient here is the bounded dyadic-scale construction and the uniform weak-$L^p$ estimate for every $1<p\le p_0$, including arbitrary $L^p$ inputs.

Hencl, Malý, Pick and Vybíral [4] give counterexamples to extrapolating strong $L^p$ estimates to the weak $(1,1)$ endpoint, with domain $L^1$, rather than the $L\log L$ endpoint here. Edmunds and Krbec [5, Lemma 3.3] prove a positive estimate into $L^1$ with an extra logarithmic power. Carro and Martín [6] study sufficient rearrangement-based endpoint conditions. Carro and Tradacete [7] study positive weak extrapolation estimates with larger logarithmically bumped domains and, in Theorem 3.5, stronger weak-$L^p$ input assumptions. Astashkin and Milman [8, Problem 19] ask about a larger triple-logarithmic domain. The 2012 paper of Carro, Mastyło and Rodríguez-Piazza [9] studies the space QA and Fourier convergence, including its Banach envelope and Lorentz subspaces. No assertion concerning the larger endpoint questions, translation-invariant operators, or the Carleson maximal operator is made here.

## References

1. M. J. Carro, L. Colzani and G. Sinnamon, *From restricted type to strong type estimates on quasi-Banach rearrangement invariant spaces*, Studia Math. 182 (2007), 1–27. [DOI](https://doi.org/10.4064/sm182-1-1) · [Full article](https://www.impan.pl/shop/en/publication/transaction/download/product/89834#page=1).
2. P. A. Hagelstein, *Problems in interpolation theory related to the almost everywhere convergence of Fourier series*, Contemp. Math. 444 (2007), 175–183. [DOI](https://doi.org/10.1090/conm/444/08580) · [Author PDF](https://bpb-us-w2.wpmucdn.com/sites.baylor.edu/dist/f/83/files/2019/08/p10.pdf).
3. K. V. Lykov, *Extrapolation of operators acting into quasi-Banach spaces*, Sb. Math. 207 (2016), 85–112. [DOI](https://doi.org/10.1070/SM8441) · [Math-Net](https://www.mathnet.ru/eng/sm8441).
4. S. Hencl, J. Malý, L. Pick and J. Vybíral, *Weak estimates cannot be obtained by extrapolation*, Expo. Math. 28 (2010), 375–377. [DOI](https://doi.org/10.1016/j.exmath.2010.03.005) · [Preprint](https://www.karlin.mff.cuni.cz/kma-preprints/2010-pap/2010-323.pdf).
5. D. E. Edmunds and M. Krbec, *Variations on Yano's extrapolation theorem*, Rev. Mat. Complut. 18 (2005), 111–118. [Article](https://dialnet.unirioja.es/servlet/articulo?codigo=1160882).
6. M. J. Carro and J. Martín, *Endpoint estimates from restricted rearrangement inequalities*, Rev. Mat. Iberoam. 20 (2004), 131–150. [DOI](https://doi.org/10.4171/RMI/383) · [Full article](https://ems.press/content/serial-article-files/38082).
7. M. J. Carro and P. Tradacete, *Extrapolation on Lp,∞(μ)*, J. Funct. Anal. 265 (2013), 1840–1869. [DOI](https://doi.org/10.1016/j.jfa.2013.03.007) · [Author PDF](https://www.icmat.es/miembros/ptradacete/assets/images/portfolio/2013jfa.pdf).
8. S. V. Astashkin and M. Milman, *Extrapolation: Stories and Problems*, Pure Appl. Funct. Anal. 6 (2021), 651–707. [arXiv:2004.03655](https://arxiv.org/abs/2004.03655).
9. M. J. Carro, M. Mastyło and L. Rodríguez-Piazza, *Almost Everywhere Convergent Fourier Series*, J. Fourier Anal. Appl. 18 (2012), 266–286. [DOI](https://doi.org/10.1007/s00041-011-9199-9).

## AI Usage

OpenAI Dot developed the construction, proof, and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof, and related literature.

# Original question

Let $H_t=e^{t\Delta}$ denote the heat operator on $\mathbb R^d$, with kernel $$(4\pi t)^{-d/2}\exp(-|x|^2/(4t)),\qquad t>0.$$ For heat $\mathrm{BMO}^1$ data $g$, including the smaller class of bounded data, Bauer, Coburn and Isralowitz asked:

> Does $\widetilde{g}^{(t_0)}\in L^p(\mathbb C^n,dv)$ for some $t_0>0$ imply that $\widetilde{g}^{(t)}\in L^p(\mathbb C^n,dv)$ for all $t>0$? *Bauer, Coburn and Isralowitz (2010), Question 2, p. 76. (Bauer, Coburn, and Isralowitz 2010)*

The notation $\widetilde{g}^{(t)}$ denotes $H_tg$. The authors also asked about all real dimensions (Bauer, Coburn, and Isralowitz 2010, sec. 6, Question 2, p. 76).

# Related Work

Their example immediately after the question is an unbounded chirp outside $\mathrm{BMO}^1$; it does not settle the bounded-data question. Looi (Looi 2026) and Virtanen (Virtanen 2026) resolve distinct endpoint questions concerning Toeplitz operators and Schatten classes. Those results do not assert backward $L^p$-integrability for bounded initial data. A targeted search through December 2026 found no exact antecedent for these thresholds. In contrast, the earlier preservation of $C_0$ under backward heat flow in their paper remains consistent with our examples.



**Theorem 1**. *For every integer $d\geq1$ and every $\beta>0$, there exist real functions $g_0,g_1$ on $\mathbb R^d$, smooth with every derivative in $C_0(\mathbb R^d)$, such that for every $1\leq p<\infty$ and $t>0$, $$H_tg_0\in L^p(\mathbb R^d)\iff pt\geq\beta,\qquad
H_tg_1\in L^p(\mathbb R^d)\iff pt>\beta .$$*





*Proof.* Fix $b\in\{0,1\}$. For $k\geq1$ define $A_k=e^{-\sqrt{k}}$ and $R_k^d=e^{\beta k^2+bk}$, and use centers $c_k\in\mathbb R^d$ chosen below. Set $$f_k(x)=A_k e^{-|x-c_k|^2/R_k^2}
       \cos\bigl(k(x_1-c_{k,1})\bigr),\qquad
g_b(x)=\sum_{k\geq1}f_k(x).$$ Since $R_k\geq1$, the supremum of a derivative of order $m$ of $f_k$ is at most $C_m A_k(1+k)^m$, uniformly in $c_k$. These bounds are summable and every derivative of each individual $f_k$ vanishes at infinity. Uniform convergence therefore proves the asserted smoothness and decay. It also lets us sum the heat transforms by boundedness of $H_t$ on $L^\infty$.

Write $q_{k,t}=1+4t/R_k^2$. Completing the square for the Gaussian with a complex exponential and taking its real part gives $$H_t f_k(x)=
 A_k q_{k,t}^{-d/2}
 \exp\!\left(-\frac{tk^2}{q_{k,t}}-\frac{|x-c_k|^2}{R_k^2q_{k,t}}\right)
 \cos\!\left(\frac{k(x_1-c_{k,1})}{q_{k,t}}\right).$$ From the Gaussian envelope, using $0\leq tk^2-tk^2/q_{k,t}\leq4t^2k^2/R_k^2$, we obtain, for fixed $p,t$, $$\|H_t f_k\|_p\leq
 C_{p,t,d,\beta}\exp\!\left((\beta/p-t)k^2+(b/p)k-\sqrt{k}\right).$$ The right side is summable when $pt>\beta$, and also when $pt=\beta$ and $b=0$. The triangle inequality and Fatou’s lemma give integrability in these cases.

For the converse, put $B_j=B(c_j,R_j)$ and $c_*=e^{-1}(1+4\beta)^{-d/2}$. Choose the centers on the first coordinate axis recursively to make the balls disjoint and to have, for every $j\ne k$ and $x\in B_j$, $$A_k \exp\!\left(-\frac{|x-c_k|^2}{R_k^2+4\beta}\right)
 \leq \frac{c_*}{4}2^{-j-k}A_j e^{-\beta j^2}.$$ At each step these are finitely many requirements in both directions between the new center and the old centers. All are satisfied by moving the new center sufficiently far, since the Gaussian suprema over balls of fixed radii then tend to zero. The choice controls all $0\leq t\leq\beta$: on $B_j$, the absolute sum of the heat transforms of the other packets is at most $(c_*/4) A_j e^{-\beta j^2}$.

On $B_j$ the Gaussian envelope of $H_t f_j$ is at least $c_* A_j e^{-t j^2}$ for $0\leq t\leq\beta$. In the cube centered at $c_j$ of half-side $R_j/\sqrt d$, the subset on which its cosine has modulus at least $1/2$ has volume at least $c_d R_j^d$ for all large $j$, uniformly for these $t$. Indeed, its first-coordinate frequency is at least $j/(1+4\beta)$, and a fixed fraction of each full cosine period satisfies the modulus condition. On that subset, subtracting the bound for all other packets gives $$|H_tg_b|\geq \frac{c_*}{4} A_j e^{-t j^2}.$$ Integrating over the disjoint cubes now yields $$\int_{\mathbb R^d}|H_tg_b(x)|^p\,dx
 \geq C_{p,d,\beta}'\sum_{j\ {\mathrm{large}}}
       \exp\!\left((\beta-pt)j^2+bj-p\sqrt j\right).$$ This diverges whenever $pt<\beta$, or $pt=\beta$ and $b=1$. These times satisfy $t\leq\beta$, as required for the lower bound. ◻



# AI Usage

OpenAI Dot developed the separated modulated-Gaussian construction and proved the exact time thresholds, including the two endpoint behaviors. No computational proof was used.

# AI Reviewers

An independent AI reviewer checked the source question, the Gaussian heat formula, and the bounds uniform over the range of earlier times.





Bauer, Wolfram, L. A. Coburn, and Joshua Isralowitz. 2010. “Heat Flow, BMO, and the Compactness of Toeplitz Operators.” *Journal of Functional Analysis* 259 (1): 57–78. <https://doi.org/10.1016/j.jfa.2010.03.016>.





Looi, Sam. 2026. “Counterexamples to the Berger–Coburn Conjecture.” <https://arxiv.org/abs/2601.20859v3>.





Virtanen, Jani A. 2026. “Critical Schatten Exponents for the Berger–Coburn Endpoint Problem.” <https://arxiv.org/abs/2609.11853v3>.





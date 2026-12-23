# The conjecture

Let $\mathcal G$ be a nonempty $d$-regular hypergraph on $[M]$, and put $C_p^2=p^{1/p}/(p')^{1/p'}$ with $p'=p/(p-1)$. Bobkov, Madiman and Wang (Bobkov, Madiman, and Wang 2011), Conjecture 1.1, posit for probability densities $f_j$ on $\mathbb R^n$ the direct inequality $$C_r^n\left\|\mathop{*}_{j\in[M]} f_j\right\|_r
 \le\prod_{s\in\mathcal G}
 \left(C_{p_s}^n\left\|\mathop{*}_{j\in s} f_j\right\|_{p_s}\right)^{1/d}$$ whenever $r,p_s>1$ and $\sum_{s}1/p_s'=d/r'$. Their Theorem 2.6 proves this when $r\ge2$ and all $p_s\le2$.



**Theorem 1**. *Suppose $\mathcal G$ is $k$-uniform and $d$-regular, $1\le k<M$, and all $p_s=p$. Fix finite $r\ge2$, so that $1/p'=k/(Mr')$. The conjectured inequality holds for all probability densities if and only if $p\le2$. If $p>2$, it fails already for smooth, strictly positive densities on the real line.*



# Proof

Sufficiency is precisely Theorem 2.6 of (Bobkov, Madiman, and Wang 2011). For the converse, choose an edge containing $i$ and not $j$, possible since $k<M$. Let $q$ be the number of edges containing both $i,j$, divided by $d$. Then $0\le q<1$. For $z>0$, give these two vertices the discrete laws $$a=(1,z)/(1+z),\qquad b=(z,1)/(1+z)$$ on $\{0,1\}$; give the remaining vertices unit mass at zero. Their convolution $w=a*b$ has weights $(z,1+z^2,z)/(1+z)^2$. Exactly $qd$ edges contain both distinguished vertices and $2d(1-q)$ contain exactly one.

To embed in the continuous problem, let $\varphi_v$ denote the $N(0,v)$ density. For each discrete law $\mu_j$ define $$f_j(x)=\sum_m\mu_j(m)\varphi_1(x-mH).$$ These are positive smooth densities for any finite $H$. Each $k$-vertex convolution has the weights of its discrete convolution and base density $\varphi_k$; the full convolution uses $\varphi_M$. For finite probability weights $(c_m)$ and finite $p\ge1$, $$\left\|\sum_m c_m\varphi_v(\cdot-mH)\right\|_p
 \longrightarrow \|(c_m)\|_{\ell^p}\|\varphi_v\|_p
 \quad (H\to\infty).$$ Approximate the Gaussian by a compact truncation in $L^p$. Its translates are disjoint for large $H$, while the mixture error is bounded by the truncation error times $\sum_m c_m=1$ independently of $H$.

Since $C_t\|\varphi_v\|_t=(2\pi vt')^{-1/(2t')}$, the Gaussian factors cancel in the limit: $kp'=Mr'$ and $|\mathcal G|/(dp')=1/r'$ by regularity. The remaining inequality would be $$\|w\|_{\ell^r}\le
 \|w\|_{\ell^p}^q\|a\|_{\ell^p}^{2(1-q)}.$$ Cancel probability normalizers. The logarithm of the left-to-right ratio equals $$\begin{aligned}
 &(1-q)\log(1+z^2)
 +r^{-1}\log(1+2(z/(1+z^2))^r)\\
 &\quad-q p^{-1}\log(1+2(z/(1+z^2))^p)
       -2(1-q)p^{-1}\log(1+z^p).
\end{aligned}$$ Since $p>2$ implies $r>2$, this is $(1-q)z^2+o(z^2)>0$ for sufficiently small fixed $z>0$. The strict limiting failure holds for all sufficiently large finite $H$. $\square$

For $k>M/2$ the invalid output range is exactly $r>2k/(2k-M)$ among finite $r\ge2$. For $k\le M/2$, $p\le2$ automatically.

# An explicit arithmetic witness

Use $M=3$, all three pairs, $d=2$, $r=10$, $p=5/2$. Give the first two vertices the equal Bernoulli law $a=(1/2,1/2)$ and the third unit mass at zero. Then $w=(1/4,1/2,1/4)$ and the limiting inequality would imply $\|w\|_{10}\le\|w\|_{5/2}^{1/2}\|a\|_{5/2}$. Raising to the tenth power and multiplying by $2^{20}$ gives the false inequality $$1026\le 16(2+4\sqrt2)^2=576+256\sqrt2 ,$$ as $450^2>2\cdot256^2$. Gaussian separation as above gives finite smooth counterexamples.

# Prior work and exact scope

The original Fourier proof covers $r\ge2$, $p_s\le2$, and is credited. The reverse branch of Conjecture 1.1 implies the fractional Brunn–Minkowski conjecture by Proposition 3.2 of (Bobkov, Madiman, and Wang 2011). Earlier failures of identical-set volume-deficit monotonicity in (Fradelizi et al. 2016) already contradict consequences of that reverse branch. We do not claim the first refutation of the combined direct/reverse conjecture. The new result addresses the separate direct branch and determines its exact equal-exponent threshold in the stated range. Targeted literature, the collection and Left to Solve did not reveal a matching prior direct counterexample; priority remains provisional. We do not address unequal exponents, $1<r<2$, or optimal replacement constants.

# AI Usage

An OpenAI research agent found the discrete obstruction, Gaussian separation and exact threshold. OpenAI Dot prepared the note.

# AI Reviewers

An independent coordinating OpenAI Dot review checked the proof, arithmetic and original conjecture. No formal proof-assistant verification is claimed.





Bobkov, Sergey G., Mokshay Madiman, and Liyao Wang. 2011. “Fractional Generalizations of Young and Brunn–Minkowski Inequalities.” In *Concentration, Functional Inequalities and Isoperimetry*, 545:35–53. Contemporary Mathematics. <https://doi.org/10.1090/conm/545/10763>.





Fradelizi, Matthieu, Mokshay Madiman, Arnaud Marsiglietti, and Artem Zvavitch. 2016. “Do Minkowski Averages Get Progressively More Convex?” *Comptes Rendus Mathématique* 354 (2): 185–89. <https://doi.org/10.1016/j.crma.2015.12.005>.





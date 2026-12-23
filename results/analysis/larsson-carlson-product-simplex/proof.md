# Questions and related work

Let $0<\theta<1$, $p,p_0,p_1\in(0,\infty]$ and $1/q=1/p-\theta/p_0-(1-\theta)/p_1\ge0$. With finite measurable weights $w\ge0$, $w_0,w_1>0$, consider $$\label{C}
 \|wf\|_p\le A\|w_0f\|_{p_0}^\theta\|w_1f\|_{p_1}^{1-\theta}.$$ Larsson (Larsson 2003, 78, Remark 8) conjectured that his product simplex is

> *the largest possible parameter region in which we can prove the Carlson type inequality (18).*

His Remark 9 asks for necessary and sufficient conditions on general fixed weights. His Theorem 5 gives product sufficiency; Remark 7 treats part of necessity when two endpoint powers coincide. The abstract interpolation formulation and further sufficient conditions are discussed in (Larsson and Persson 2006). Our weight tests use classical change-of-measure and rearrangement estimates.

# The universal product region

Write $Z=\prod_i Z_i$ with product measure, $w_j=\prod_i w_{ji}$, $w=\prod_i w_i$, and $B_i=w_i/(w_{0i}^\theta w_{1i}^{1-\theta})$. For $1\le i\le k$ assume $B_i\in L^{s_i}$ and that $\{2^m\le w_{0i}/w_{1i}<2^{m+1}\}$ have uniformly bounded measures as $m$ varies. Require $B_i\in L^q$ on the other factors.



**Theorem 1**. *These hypotheses guarantee <a href="#C" data-reference-type="eqref" data-reference="C">[C]</a> for every admissible choice of spaces and weights exactly when $$s_i\ge q\quad(1\le i\le k),\qquad \sum_{i=1}^k1/s_i\ge (k-1)/q .$$*





*Proof.* Sufficiency is Larsson’s Theorem 5. Factors not needed for a counterexample are singletons of mass one, with weights one. If $s_i<q$, use $(0,1)$ with Lebesgue measure, $w_{0i}=w_{1i}=1$ and $w_i(x)=x^{-b}$ for $1/q<b<1/s_i$. The ratio in <a href="#C" data-reference-type="eqref" data-reference="C">[C]</a> on $f=\mathbf1_{[\varepsilon,2\varepsilon]}$ is comparable to $\varepsilon^{1/q-b}\to\infty$.

Otherwise failure of the sum condition requires $k\ge2$ and $q<\infty$. Give $k$ copies of $\mathbb Z$ counting measure and set $$w_{0i}(j)=2^{(1-\theta)j},\quad w_{1i}(j)=2^{-\theta j},\quad
 w_i(j)=(1+|j|)^{-a_i},$$ where $a_i>1/s_i$ and $\sum a_i<(k-1)/q$. All coordinate conditions hold, with shell mass one. On $H_N=\{\mathbf j\in[-N,N]^k\cap\mathbb Z^k:\ \sum j_i=0\}$ both endpoint weights are one. There are $\asymp N^{k-1}$ points: choose $k-1$ coordinates freely in a cube of radius $N/(k-1)$ for the lower bound. Testing $\mathbf1_{H_N}$ gives a ratio $\ge cN^{(k-1)/q-\sum a_i}\to\infty$ for these fixed weights. ◻



# Testing a fixed triple

Set $B=w/(w_0^\theta w_1^{1-\theta})$, now without a product assumption. First assume $(Z,\mu)$ is $\sigma$-finite.



**Theorem 2**. *If $p_0\ne p_1$, define $d_i=1/p_i$, $$D=(w_0/w_1)^{1/(d_0-d_1)},\qquad d\nu=D\,d\mu .$$ Then <a href="#C" data-reference-type="eqref" data-reference="C">[C]</a> holds if and only if $b=BD^{-1/q}\in L^{q,\infty}(\nu)$, interpreted as $L^\infty$ for $q=\infty$.*

*If $p_0=p_1=r$, set $R=w_0/w_1$, $E_m=\{2^m\le R<2^{m+1}\}$. Then <a href="#C" data-reference-type="eqref" data-reference="C">[C]</a> holds if and only if $\sup_m\|B\mathbf1_{E_m}\|_{L^q(\mu)}<\infty$.*





*Proof.* In the first case set $h=fw_0D^{-d_0}=fw_1D^{-d_1}$. The endpoint norms become unweighted norms of $h$ for $\nu$, and the target becomes $\|bh\|_{L^p(\nu)}$. Testing indicators of finite-measure subsets $E\subset\{b>\lambda\}$ shows $\lambda\nu(E)^{1/q}\le A$. Conversely for $q=\infty$ apply Hölder directly. Otherwise let $H_i=\|h\|_{p_i}$, $d_*=\theta d_0+(1-\theta)d_1$, and take $d_0>d_1$ by relabeling. Rearrangement and Chebyshev give $$\|bh\|_p^p\le \|b\|_{q,\infty}^p
 \int_0^\infty t^{-p/q}\min(H_0t^{-d_0},H_1t^{-d_1})^p\,dt.$$ Splitting at $(H_0/H_1)^{1/(d_0-d_1)}$ evaluates the integral as $H_0^{p\theta}H_1^{p(1-\theta)}
\bigl(1/[p(d_*-d_1)]+1/[p(d_0-d_*)]\bigr)$. This requires no triangle inequality for the endpoint powers.

For equal endpoints set $h=fw_0^\theta w_1^{1-\theta}$. On one shell the right-hand norm product is at most $2\|h\|_r$, so multiplication by $B$ maps $L^r(E_m)$ to $L^p(E_m)$ uniformly. Its norm is $\|B\|_{L^q(E_m)}$ by Hölder and testing truncated powers $|h|^r=B^q$; for $q=\infty$ use level sets, and for $r=\infty$ use $h=1$. Conversely let $M$ be the uniform shell norm and $H_0=\|hR^{1-\theta}\|_r$, $H_1=\|hR^{-\theta}\|_r$. Shellwise Hölder gives for $p<\infty$: $$\|Bh\|_p^p\le M^p\sum_{m\in\mathbb Z}
 \min(2^{-(1-\theta)m}H_0,2^{\theta(m+1)}H_1)^p.$$ Splitting near $\log_2(H_0/H_1)$ bounds the geometric tails by $C_{\theta,p}H_0^{p\theta}H_1^{p(1-\theta)}$. If $p=\infty$ then $r=q=\infty$ and a pointwise estimate suffices. ◻



For general measure spaces with at least one finite endpoint, impose the stated tests uniformly over $\sigma$-finite measurable restrictions. This is equivalent: every function with both endpoint norms finite is supported, modulo null sets, on such a restriction (use the sets $|fw_i|>1/j$ at a finite endpoint). Positive finite densities preserve $\sigma$-finiteness under restriction. With both endpoints infinite the original global shell test holds on any space, since whole shell indicators are admissible. These tests decide finiteness of $A$, not its optimal value.

# AI Usage

OpenAI Dot developed the lattice obstruction, derived the weight tests, checked endpoints, and drafted the note.

# AI Reviewers

An independent AI review verified the full simplex converse, change of measure, weak and shell tests, subunit powers and the arbitrary-measure qualification. No human or formal verification is asserted.





Larsson, Leo. 2003. “A New Carlson Type Inequality.” *Mathematical Inequalities & Applications* 6 (1): 55–79. <https://doi.org/10.7153/mia-06-06>.





Larsson, Leo, and Lars-Erik Persson. 2006. “Carlson’s Inequality and Interpolation.” *Proceedings of the Estonian Academy of Sciences. Physics. Mathematics* 55: 182–88. <https://www.kirj.ee/public/va_fm/phys-2006-3-9.pdf>.





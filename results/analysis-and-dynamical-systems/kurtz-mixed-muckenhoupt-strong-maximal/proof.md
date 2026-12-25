# The mixed Muckenhoupt condition for general weights (2007)

Written by Alexey Kravatskiy. Posted 25 December 2026.

Research led by OpenAI Dot.

## Abstract

Kurtz asked whether his mixed Muckenhoupt condition characterizes boundedness of the strong maximal operator on weighted mixed Lebesgue spaces beyond product weights. We show that the equivalence holds for all weights precisely when the two exponents coincide. For unequal exponents we construct a continuous positive weight satisfying the condition on every rectangle, although even a fixed average in the first variable is unbounded.

## The question

For $1<p,q<\infty$, write $p'=p/(p-1)$, $q'=q/(q-1)$ and 

$$
\|f\|_{X_w}=\left(\int_{\mathbb R^n}
\left(\int_{\mathbb R^m}|f(x,y)|^q w(x,y)\,dy\right)^{p/q}dx\right)^{1/p}.
$$

Let $M_S$ be the maximal operator over products $Q\times J$ of cubes in the two coordinate spaces. Kurtz’s condition ([1], Definition 2) is $K_{p,q}(w)<\infty$, where 

$$
\begin{aligned}
K_{p,q}(w)=\sup_{Q,J}&
\left[\frac{1}{|Q|}\int_{Q}\left(\frac{1}{|J|}\int_{J}w\,dy\right)^{p/q}dx\right] \\
&\cdot\left[\frac{1}{|Q|}\int_{Q}\left(\frac{1}{|J|}\int_{J}w^{-1/(q-1)}\,dy\right)^{p'/q'}dx\right]^{p-1}.
\end{aligned}
$$

Theorem 1 in [1] gives the equivalence with boundedness of $M_S$ for product weights. Necessity does not require the product assumption. Kurtz then asks:

> “Their equivalence, for general weights, is an open question.”
>
> Kurtz (2007), [p. 280, after Theorem 1](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-37/issue-1/Classical-Operators-on-Mixed-Normed-Spaces-with-Product-Weights/10.1216/rmjm/1181069331.pdf#page=12).

**Theorem 1**. *For every $n,m\ge1$ and $1<p,q<\infty$ with $p\ne q$, there exists a strictly positive continuous weight $w$ on $\mathbb R^{n+m}$ with $K_{p,q}(w)<\infty$ for which $M_S$ is unbounded on $X_w$. On the diagonal $p=q$ the equivalence holds for all weights.*

## A uniform scalar estimate

**Lemma 1**. If $r>1$ and $0<\gamma<r-1$, then 

$$
v_{s,c}(t)=\min\{1,(s+|t-c|)^\gamma\},\qquad s\ge0,
$$

have uniformly bounded $A_r$ characteristics.

*Proof.* For an interval $I$ of length $\ell$ and distance $d$ from $c$, the ratio of the maximum to minimum of $s+|t-c|$ on $I$ is at most three if $d\ge\ell$ or $s\ge\ell$. Otherwise $v\le\min\{1,(3\ell)^\gamma\}$, while 

$$
\frac{1}{|I|}\int_{I}v^{-1/(r-1)}\,dt\le 1+C_{r,\gamma}\ell^{-\gamma/(r-1)}.
$$

The latter inequality follows by integration of $|t-c|^{-\gamma/(r-1)}$ on $[c-2\ell,c+2\ell]$. Multiplication of the two defining $A_r$ factors proves the assertion, including $\ell\ge1$. ◻

## The counterexample for $p>q$

It suffices initially to work in $\mathbb R^2$. Fix 

$$
q-1<\beta<q-q/p,\qquad 0<a<q-1.
$$

Partition the positive integers into consecutive blocks $B_N$ of size $N$, for $N\ge1$. For the $k$th index $j\in B_N$, let $x_j=(k-1/2)/N$, $c_j=4j$ and $\delta_j=N^{-\beta}$. In the band $|y-c_j|<1$ set 

$$
w(x,y)=\min\{1,\delta_j+|x-x_j|^\beta+|y-c_j|^a\},
$$

and set $w=1$ elsewhere. The bands are locally finite and disjoint, and the formula equals one at the band edges. Thus $w$ is everywhere continuous and positive.

For any interval $J$ in the second coordinate, put 

$$
u_J(x)=\frac{1}{|J|}\int_{J}w(x,y)\,dy,\qquad
v_J(x)=\frac{1}{|J|}\int_{J}w(x,y)^{-1/(q-1)}\,dy.
$$

The $y$-slice weights are uniformly $A_q$: for $|J|<1$, at most one band is encountered and the lemma applies with exponent $a$, by comparability of $s^a+t^a$ and $(s+t)^a$. For $|J|\ge1$ each band contributes at most $\int_{-1}^1(1+|t|^{-a/(q-1)})\,dt$ to the integral defining $v_J$, and at most $|J|/4+2$ bands are encountered. Thus 

$$
v_J\le C u_J^{-1/(q-1)}.
$$

Next $W_J=u_J^{p/q}$ is uniformly $A_p$. For $|J|\ge1$, every full unit interval in $J$ has at least half its measure at distance at least $1/4$ from all $c_j$. Hence $4^{-a}/4\le u_J\le1$. For $\ell=|J|<1$ meeting band $j$, the full truncated formula for that band is valid throughout $J$. Set $h=\operatorname{dist}(J,c_j)+\ell$; at least half of $J$ has $|y-c_j|\ge h/8$ (when the distance is smaller than $\ell$, discard the interval of radius $\ell/4$ around $c_j$). Consequently 

$$
u_J(x)\asymp\min\{1,\delta_j+h^a+|x-x_j|^\beta\}.
$$

The lemma applies to $W_J$ with exponent $\beta p/q<p-1$. If there is no band on $J$, $W_J=1$. All constants are uniform. Finally, 

$$
v_J^{p'/q'}\le C W_J^{-1/(p-1)}
$$

because $p'/[q'(q-1)]=p/[q(p-1)]$. The product of the two factors in $K_{p,q}$ is therefore bounded by a constant times the $A_p$ characteristic of $W_J$. This proves $K_{p,q}(w)<\infty$.

## A single unbounded average

Let $Q_0=[0,3]$ and define the fixed horizontal averaging operator 

$$
Lf(x,y)=\frac{\mathbf{1}_{Q_0}(x)}{3}\int_{Q_0}f(t,y)\,dt .
$$

For $j\in B_N$ let $I_j$ be the interval of length $1/(2N)$ centered at $x_j$, and let $J_j$ be the interval of length $\eta_N=N^{-\beta/a}/2$ centered at $c_j$. Define 

$$
f_N(x,y)=\eta_N^{-1/q}N^{\beta/q}
\sum_{j\in B_N}\mathbf{1}_{I_j}(x)\mathbf{1}_{J_j}(y).
$$

The $I_j$ are disjoint and $w\le C N^{-\beta}$ on the support. Hence $\|f_N\|_{X_w}\le C$. For $x\in[2,3]$ and $y\in J_j$, however, $w(x,y)=1$ and 

$$
Lf_N(x,y)=\frac{\eta_N^{-1/q}N^{\beta/q}}{6N}.
$$

There are $N$ disjoint $y$-intervals, so 

$$
\|Lf_N\|_{X_w}\ge \frac16 N^{(\beta+1)/q-1}\longrightarrow\infty.
$$

The exponent is positive by the choice of $\beta$. Since $0\le Lf_N\le M_Sf_N$ almost everywhere, by shrinking the vertical interval, $M_S$ is unbounded.

## Other exponents and dimensions

The mixed-norm dual under Lebesgue pairing is $X_w^*=L_x^{p'}(L_y^{q'}(\sigma))$ with $\sigma=w^{-1/(q-1)}$. This follows by the isometry $f\mapsto w^{1/q}f$ to the unweighted mixed norm. Directly exchanging the two factors gives 

$$
K_{p',q'}(\sigma)=K_{p,q}(w)^{1/(p-1)}.
$$

The operator $L$ is self-adjoint by Fubini, and boundedness on the dual would imply boundedness on the original space. Thus $L$ also fails on the dual; its positive weight $\sigma$ is continuous. This covers $p'<q'$.

In higher dimensions use $w(x_1,y_1)$ independent of the other coordinates. Rectangle averages in the characteristic cancel the remaining coordinates. Multiply the test functions by indicators of $[0,1]$ in the other coordinates; averaging over the fixed cube $[0,3]^n$ gives the same divergent lower bound up to the factor $3^{-(n-1)}$. Duality remains valid. On $p=q$, the characteristic is the ordinary strong rectangular $A_p$ characteristic. Uniform $A_p$ bounds on coordinate slices follow by differentiation, and iteration of the corresponding coordinate maximal inequalities gives sufficiency; necessity is the usual test on a rectangle. This completes the proof.

## Related Work

Kurtz [1] established necessity for general weights, and Moen [2, p. 127] explicitly repeated the unrestricted question. The product-weight setting is different: its factorization cannot capture the moving horizontal wells in our construction. Recent multilinear compactness extrapolation [3] assumes boundedness on weighted product spaces; it does not give the asserted unrestricted sufficiency. The counterexample above works for each unequal pair even for a single averaging interval and does not address the separate product-weight quantitative question on p. 280. A targeted search of the exact formulation, including recent literature through December 2026 and Left to Solve, found no equivalent prior counterexample. Priority is provisional.

## AI Usage

OpenAI Dot selected and transcribed the source question, derived the counterexample, and compared the result with related literature.

## AI Reviewers

A separate OpenAI Dot review checked the scalar weight estimates, the exact mixed characteristic, the fixed-average test, and the duality and dimension arguments. No external peer review or Lean formalization is claimed.

## References

1. D. S. Kurtz, *Classical operators on mixed-normed spaces with product weights*. Rocky Mountain J. Math. 37 (2007), 269–283. [DOI](https://doi.org/10.1216/RMJM/1181069331).
2. K. Moen, *Linear and multilinear fractional operators: Weighted inequalities, sharp bounds, and other properties*. University of Kansas, 2009, p. 127. [Thesis](https://kuscholarworks.ku.edu/server/api/core/bitstreams/001c243a-26f4-4d0a-8aac-bc9f1834b560/content#page=127).
3. M. Cao, B. Du, H. Liu, Z. Si and K. Yabuta, *Multilinear extrapolation of compactness on mixed-norm spaces*. [arXiv:2606.01523v1](https://arxiv.org/abs/2606.01523v1), 2026.

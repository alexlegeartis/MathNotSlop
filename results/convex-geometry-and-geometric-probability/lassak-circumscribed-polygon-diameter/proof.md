# Original questions

After Corollary 1.10 of [@lassak p. 25] (Corollary 5 in the preprint), Lassak conjectures sharpness for the circle of his even-$n$ enclosing diameter bound $\sec(\pi/n)$, and separately that for odd $n$ the regular circumscribed polygon has smallest diameter. The printed parenthetical odd ratio $\sin(\pi/n)/\cos(\pi/(2n))$ is an error; the regular polygon's ratio to the disk diameter is $\cos(\pi/(2n))/\cos(\pi/n)$, as direct geometry shows.

::: theorem
**Theorem 1**. *Among convex polygons with at most $n$ sides containing the unit disk, the unique diameter minimizer up to rotation is the regular circumscribed polygon if $n$ is odd, or $n=4$. The minimum for odd $n$ is $$\frac{2\cos(\pi/(2n))}{\cos(\pi/n)},$$ and for $n=4$ it is $2\sqrt2$. For every even $n\ge6$ the regular tangent $n$-gon is not a local minimizer, even among tangent $n$-gons.*
:::

# Odd $n$ and the square

Given a convex polygon $P$ containing the unit disk, shift its supporting side lines parallel inwards to tangency, obtaining $Q\subseteq P$. It is bounded because the normals are unchanged; all its distinct tangent lines are active. Write their cyclic normal angles as $\theta_i$, with differences $2a_i\in(0,\pi)$, $i=0,\ldots,N-1$, and $\sum a_i=\pi$. Then $$v_i=\sec(a_i)(\cos(\theta_i+a_i),\sin(\theta_i+a_i)),
\quad
\operatorname{per}(Q)=2\sum_i\tan a_i
\ge2n\tan(\pi/n).$$ The last step uses $N\le n$, strict convexity of $\tan$, and strict decrease of $N\tan(\pi/N)$. Perimeter is monotone under inclusion by Cauchy's formula, strictly so for proper containment of different convex bodies. Equality forces $P=Q$, $N=n$, and all $a_i=\pi/n$.

Reinhardt's classical perimeter inequality [@reinhardt] states that an at-most-$n$-gon of diameter $L$ has perimeter at most $2nL\sin(\pi/(2n))$. To see this, $P-P$ has at most $2n$ vertices (merge the two cyclic lists of edge directions), is centrally symmetric in the disk of radius $L$, and has twice the perimeter of $P$. Radially pushing its vertices to that disk's boundary gives a containing polygon, since central symmetry includes the origin. Jensen's inequality for $\sin$ applied to its half-gaps bounds its perimeter by $4nL\sin(\pi/(2n))$.

Combining the perimeter bounds gives $$L\ge \frac{\tan(\pi/n)}{\sin(\pi/(2n))}
=\frac{2\cos(\pi/(2n))}{\cos(\pi/n)}.$$ For odd $n$, the regular tangent polygon attains this because its largest vertex angular separation is $\pi-\pi/n$. Equality forces the regular tangent polygon by the lower perimeter bound.

For $n=4$, the tangent polygon has area equal to half its perimeter, at least $4$, with equality only for the tangent square. Every quadrilateral of diameter $L$ has area at most $L^2/2$ by the diagonal formula (including the degenerate triangle case), so $L\ge2\sqrt2$. Equality forces the square.

# All even $n\ge6$: a decreasing perturbation

Let $n=2k$, $\alpha=\pi/n$, $r=\sec\alpha$, $t=\tan\alpha$, and $s=1+2t^2$. Index mod $n$. Put $$b_i=\cos(2i\alpha),\qquad
S_i=\sum_{j=1}^{k-1} b_{i+j}=-\cot\alpha\sin(2i\alpha).$$ The formula is the real part of the geometric sum $\sum_{j=1}^{k-1}e^{2\mathrm i j\alpha}=\mathrm i\cot\alpha$. In particular, $b_{i+k}=-b_i$ and $S_{i+k}=-S_i$. Define $$M=\frac{s-\cot^2\alpha}{2},\qquad
c_i=\frac{M-sb_i^2+S_i^2}{2t}.$$ Here $M<0$ because $\tan^2\alpha\le1/3$. The averages of $b_i^2$ and $S_i^2$ are respectively $1/2$ and $\cot^2\alpha/2$, so $\sum_i c_i=0$, while $c_{i+k}=c_i$. Also $\sum_i b_i=0$.

For small nonzero $\varepsilon$ set the normal half-gaps to $a_i=\alpha+\varepsilon b_i+\varepsilon^2c_i$. They sum exactly to $\pi$ and lie in $(0,\pi/2)$, defining a tangent polygon $Q_\varepsilon$ near the regular one by $\theta_0=0$, $\theta_{i+1}=\theta_i+2a_i$. At the regular polygon only opposite vertex pairs have the largest distance $2r$. For each opposite pair $(i,i+k)$ its angular difference is $$\Delta_i=a_i+a_{i+k}+2\sum_{j=1}^{k-1}a_{i+j}
=\pi+2\varepsilon S_i+O(\varepsilon^2).$$ Writing $R_i=\sec a_i$, Taylor expansion gives $$R_i+R_{i+k}=2r+r\varepsilon^2(2tc_i+sb_i^2)+O(\varepsilon^3),
\quad R_iR_{i+k}=r^2+O(\varepsilon^2).$$ The squared distance is $$\begin{aligned}
|v_i-v_{i+k}|^2
&=(R_i+R_{i+k})^2-2R_iR_{i+k}(1+\cos\Delta_i)\\
&=4r^2+4r^2\varepsilon^2(2tc_i+sb_i^2-S_i^2)+O(\varepsilon^3)\\
&=4r^2+4r^2M\varepsilon^2+O(\varepsilon^3).
\end{aligned}$$ Since $M<0$, all opposite pairs strictly decrease for sufficiently small nonzero $\varepsilon$. All other pairs retain their strict gap below $2r$ by continuity and finiteness. The diameter is attained by a vertex pair, proving $\operatorname{diam}Q_\varepsilon<2r$.

An exact hexagon example uses cyclic normals $$(1,0),\quad (57/185,176/185),\quad (-72/97,65/97),\quad (-1,0)$$ and the lower reflections of the middle two. Its upper vertices are $$(1,8/11),\quad (-49/159,61/53),\quad (-1,5/13),$$ with lower reflections. The maximal squared pair distance is $14884/2809<16/3$, so it improves upon the regular tangent hexagon without using a limit.

# Scope and priority {#scope-and-priority .unnumbered}

The complete disk regularity questions are answered, including the correction of the printed odd ratio. The even-$n$ diameter bound for general convex bodies is due to Lassak; we refute its conjectured sharpness on a disk. We do not find the actual minimizing even polygon for $n\ge6$, nor the sharp universal bound across all enclosing convex bodies. The odd argument directly uses the classical perimeter inequality, not a new proof claim for that inequality. Targeted literature searches and the 83,580-row Left to Solve export on 24 December 2026 found no exact earlier combined answer.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot (Astra 6.2 Ultra) derived the parity argument and perturbation, checked the primary statement and its numerical misprint, and screened priority sources.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review independently verified the original questions, perimeter and area reductions, and the simultaneous second-order decrease.

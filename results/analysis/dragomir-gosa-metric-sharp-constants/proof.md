# The two questions

In (Dragomir and Goşa 2005), Remarks 1 and 3 (author preprint pp. 4–5, equations (3.3) and (3.6)), the authors ask for sharpness of upper constants. Let $p_i>0$, $\sum_i p_i=1$, and define $$A=\sum_i p_i\|x_i-\bar x\|,\quad
 B=\sum_{i<j}p_ip_j\|x_i-x_j\|,\quad
 \bar x=\sum_i p_ix_i.$$ Remark 1 asks whether $B\le A$ has sharp constant $1$. Remark 3 asks about $B\le D/2$ in the Hilbert ball of radius $D/2$ around the midpoint of two endpoints at distance $D$.

# Barycentre inequality



**Theorem 1**. *For $m\ge2$ prescribed positive weights, let $p_{(1)},p_{(2)}$ be the smallest two weights. The exact upper constant in any nonzero normed space is $1-(p_{(1)}+p_{(2)})/2$. In particular the universal constant is $1$.*



Put $a_i=p_i\|x_i-\bar x\|$. Since $\sum_i p_i(x_i-\bar x)=0$, the triangle inequality gives $a_i\le A/2$. Also $$B\le\sum_i(1-p_i)a_i
 \le \left(1-\frac{p_{(1)}+p_{(2)}}2\right)A,$$ because the smallest possible weighted sum $\sum_i p_i a_i$ allocates $A/2$ to each of the two smallest weights. Equality is attained by taking $x_i=u/p_i$, $x_j=-u/p_j$ for those two indices and zero at all other indices, with $u\ne0$; then $\bar x=0$ and the triangle bounds are exact. Two arbitrarily small weights and a third remaining weight show universal sharpness.

# Hilbert ball inequality



**Theorem 2**. *If the $x_i$ lie in a Hilbert ball of radius $R=D/2$, the optimal universal coefficient in $B\le cD$ is $c=1/(2\sqrt2)$.*



Translate the ball to zero, and let $X,Y$ be independent samples from the weights. By Cauchy–Schwarz, $$B=\tfrac12\mathbb E\|X-Y\|
 \le\tfrac12\sqrt{2\mathbb E\|X\|^2-2\|\mathbb EX\|^2}
 \le R/\sqrt2.$$ For equal weights on the vertices of a regular unit-radius simplex with $m$ vertices, $B/R=\sqrt{(m-1)/(2m)}$, giving sharpness as $m\to\infty$.

# Exact prescribed-weight Hilbert bound

For $m\ge2$ choose numbers $\delta_i\in(0,1)$ and $K>0$ satisfying $$\sum_i\delta_i=1,\qquad \delta_i\sqrt{1-\delta_i}=Kp_i.$$ Such numbers exist. Indeed the function $h(t)=t\sqrt{1-t}$ increases from zero to its maximum at $2/3$ and then decreases to zero. Choose all lower inverse branches as $K$ grows from zero to $h(2/3)/p_{\max}$. If their sum reaches one, stop. Otherwise change one largest-weight root to the upper branch, which meets the lower branch at this largest $K$. As $K\downarrow0$ the sum of that upper root and all lower roots is $1+K(1-p_{\max})+O(K^2)>1$. Continuity gives a root with sum one. Let $c=\sqrt{2(1-\sum_i\delta_i^2)}$ and $b_i=(1-\delta_i)/c$. Define a symmetric Gram matrix $G$ with unit diagonal and off-diagonal $$G_{ij}=1-\frac1{2b_i b_j}.$$ Writing $D_b=\operatorname{diag}(b)$ and $\mathbf 1$ for the all-ones vector gives $$D_bGD_b=\tfrac12(I+2bb^\top-\mathbf1\mathbf1^\top).$$ For $A_0=I+2bb^\top$, the Sherman–Morrison identity gives $A_0^{-1}\mathbf1=\delta$, using $\sum b_i=(m-1)/c$ and $1+2\sum b_i^2=2(m-1)/c^2$. In particular $\mathbf1^\top A_0^{-1}\mathbf1=1$, so the displayed matrix is positive semidefinite of rank $m-1$. Moreover $G(b\odot\delta)=0$, where $\odot$ denotes coordinatewise product. Thus $G$ is realized by unit vectors in $\mathbb R^{m-1}$.

Their pair distances are $1/\sqrt{b_ib_j}$. From $p_i= \delta_i\sqrt{1-\delta_i}/K$, $$\sum_{i<j}\frac{p_ip_j}{\sqrt{b_i b_j}}
 =\frac c{K^2}\sum_{i<j}\delta_i\delta_j
 =\frac{c^3}{4K^2}.$$ For any competing unit-sphere Gram $G'$, use the tangent upper bound of the concave function $\sqrt{2-2t}$ at $G_{ij}$. The resulting difference in the weighted sum of pair distances is at most $$-\frac12 s^\top(G'-G)s=-\frac12s^\top G's\le0,
 \qquad s_i=p_i\sqrt{b_i}=\frac{\sqrt c}{K}b_i\delta_i.$$ Here the diagonal is fixed and $Gs=0$. Strict concavity on the off-diagonal interval yields uniqueness of the maximizing Gram. For any vectors in the unit ball, lift each by a distinct auxiliary orthogonal coordinate to have norm one; this can only increase pair distances. Hence for a ball of radius $R$ the optimal dimension-free bound is $$B\le R\,\frac{c^3}{4K^2}.$$ It is attained in all dimensions at least $m-1$; smaller fixed dimensions are not claimed to attain it. Zero weights may be omitted, and a single weight gives $B=0$.

# Scope and priority

The elementary triangle and variance bounds are classical. The two original sharp-constant questions refer to the inequalities above; no lower-constant question is asserted. Targeted modern literature, the current collection and the Left to Solve catalogue were checked for exact overlap. No matching prior resolution was found. The prescribed-weight optimization and its Gram certificate are included as a strengthening.

# AI Usage

An OpenAI research agent selected the questions and derived the sharp constants and Gram certificate. OpenAI Dot prepared the note.

# AI Reviewers

An independent coordinating OpenAI Dot review checked the proof. No formal proof-assistant verification is claimed.





Dragomir, Sever S., and Anca C. Goşa. 2005. “An Inequality in Metric Spaces.” *Journal of the Indonesian Mathematical Society* 11 (1): 33–38. <https://vuir.vu.edu.au/17079/1/IneqMetricSp.pdf>.





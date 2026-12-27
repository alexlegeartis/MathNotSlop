::: slopquestion
For rank-at-most-two probability tables with diagonal exponent $s$ and off-diagonal exponent $t$, prove the balanced two-block formula for $s>t$ and the two-index formula for $s\le t$.
:::

# Normalization and stationarity

Let $P\ge0$, $\sum P_{ij}=1$, $\operatorname{rank}P\le2$. We maximize $\prod_i P_{ii}^s\prod_{i\ne j}P_{ij}^t$ for $s,t>0$. Put $X=n^2P$, $J=\mathbf1\mathbf1^T$ and $\delta=s/t-1>-1$. Up to additive and positive multiplicative constants the log objective is $$F(X)=\sum_{ij}\log X_{ij}+\delta\sum_i\log X_{ii}.$$ A maximum exists by compactness, and every entry is positive since the likelihood vanishes at a zero entry. Rescaling each row to sum $n$, with old row sums $r_i$, increases $F$ by $(n+\delta)\sum_i\log(n/r_i)\ge0$, strictly unless all sums equal $n$. The same holds for columns. Thus $X-J$ annihilates constants on both sides and has rank at most one. For $\delta=0$ the unique maximum is $J$. For $\delta\ne0$, perturb $J$ to $J+wvv^T$, $v=(1,-1,0,\dots,0)$, and choose small $w$ matching the sign of $\delta$: the derivative at zero is $2\delta$. Hence a maximum has $X=J+ab^T$ with both factors nonzero and centered.

Vary individual $a_i$ while fixing $b$, or vice versa. Positivity, total mass and rank constraints persist. With $H_b(x)=\sum_j b_j^2/(1+xb_j)$, the stationary equations read $$a_iH_b(a_i)=\frac{\delta b_i}{1+a_ib_i},
 \quad b_iH_a(b_i)=\frac{\delta a_i}{1+a_ib_i}.$$ The two functions are positive at the arguments in use, so $a_i,b_i$ vanish simultaneously; otherwise $a_i b_i$ has sign $\sigma=\operatorname{sgn}\delta$.

# Symmetry and only two nonzero values

Write $a_i=\sigma R_i b_i$ for $b_i\ne0$ and select $i$ maximizing $R_i>0$. The stationary equations give $H_a(b_i)=R_i^2H_b(a_i)$. But for $c=\sigma b_i b_j$ the function $r^2/(1+cr)$ is strictly increasing on its positive-denominator domain, since its derivative is $r(2+cr)/(1+cr)^2$. Entrywise positivity ensures both $R_j,R_i$ lie in that domain. Therefore $$H_a(b_i)=\sum_j\frac{R_j^2b_j^2}{1+\sigma R_jb_i b_j}
 \le R_i^2\sum_j\frac{b_j^2}{1+a_ib_j}.$$ Equality forces every nonzero $R_j=R_i$. Hence $X=J+\sigma vv^T$, with centered $v\ne0$.

For each nonzero coordinate $x=v_i$, stationarity now is $$K_\sigma(x)=(1+\sigma x^2)\sum_j\frac{v_j^2}{1+\sigma xv_j}=|\delta|.$$ On the common open positivity interval the second derivative of the individual factor is $$\left(\frac{1+\sigma x^2}{1+\sigma xv_j}\right)''
 =\frac{2\sigma(1+\sigma v_j^2)}{(1+\sigma xv_j)^3}.$$ If $\sigma=-1$, diagonal positivity gives $|v_j|<1$. Thus $K_\sigma$ is strictly convex for positive sign and strictly concave for negative sign. Each level has at most two points. Centering forces both signs, so the nonzero coordinates are $k$ copies of $p>0$ and $l$ copies of $-q<0$, $kp=lq$; write $m=k+l\le n$.

# Optimize the block sizes

Let $w=\sigma pq$. Within-block entries of $X$ are $1+(l/k)w$ and $1+(k/l)w$, cross-block entries $1-w$, all other entries one. The reduced objective is $$\begin{aligned}
 F_{k,l}(w)={}&k(k+\delta)\log(1+(l/k)w)\\
 &+l(l+\delta)\log(1+(k/l)w)+2kl\log(1-w).
\end{aligned}$$ It is strictly concave on the positivity interval and has its unique critical point $w=\delta/(m+\delta)$: the two within factors become $m(k+\delta)/(k(m+\delta))$ and $m(l+\delta)/(l(m+\delta))$, the cross factor $m/(m+\delta)$. Substituting shows that the maximum is $$g(k)+g(l)-g(m),\quad g(x)=x(x+\delta)\log(1+\delta/x).$$ Every such size pair is feasible. Direct differentiation gives $g''(x)=H(\delta/x)$, where $$H(u)=2\log(1+u)-u(2+u)/(1+u),\qquad H'(u)=-u^2/(1+u)^2.$$ Since $H(0)=0$, $g$ is strictly concave for $\delta>0$ and strictly convex for $\delta<0$. In the former case the maximum increases strictly in either block size (differentiate $g(k)-g(k+l)$); hence $m=n$ and concavity forces the most balanced integer sizes. Dividing by $n^2$ gives $$P_{\rm cross}=\frac{t}{n(s+(n-1)t)},\quad
 P_{\rm within,k}=\frac{t+(s-t)/k}{n(s+(n-1)t)}.$$ In the latter case the maximum decreases strictly in each size, so $k=l=1$. Only a two-index principal block differs from the uniform table, with entries $2s/[n^2(s+t)]$ on the diagonal and $2t/[n^2(s+t)]$ off the diagonal. Equality $s=t$ gives the uniform table. Strictness classifies every maximum up to simultaneous permutation.

# Positive real critical points

The same reduction applies at all positive rank-two constrained critical points: differentiating row scaling in directions $u$ with $\sum u_i r_i=0$ gives $\sum u_i=0$, forcing constant row sums, and similarly columns. Thus the same factor equations apply, and $w=\delta/(m+\delta)$ is necessary. Conversely each such block matrix satisfies the factor equations, as $K_\sigma(p)=m|w|/(1-w)=|\delta|$, similarly at $-q$, and at zero both factor equations vanish. Let $G_{ij}=(1+\delta\mathbf1_{i=j})/X_{ij}$. The factor equations give $Gb=0,G^Ta=0$, and multiplying each equation by the corresponding factor shows every row and column of $G$ sums to $n+\delta$. Rank-two tangent matrices have the form $p_0\mathbf1^T+\mathbf1q_0^T+p_1b^T+aq_1^T$, by differentiating a local full-rank factorization. Therefore their objective derivative is $(n+\delta)(\sum p_0+\sum q_0)$, zero for mass-preserving tangents. This proves sufficiency. Each assignment of signs $+, -,0$ using both signs gives a critical matrix, with exactly two assignments per matrix (global sign exchange). The count for $\delta\ne0$ is $(3^n-2^{n+1}+1)/2$; at $\delta=0$ the factor equations preclude a rank-two critical point.

# Related work and scope {#related-work-and-scope .unnumbered}

The original CHF100 prize case [@gjz] was already solved and awarded; Theorem 4.4 of [@hrs] settles the positive $n=4$ regime. The original normalization and stationarity are credited; the new reductions settle both general conjectures. No complex critical-point or higher-rank claim.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the symmetry, curvature and block-size argument and critical point classification, and drafted the note. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source, earlier special case and full proof.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].

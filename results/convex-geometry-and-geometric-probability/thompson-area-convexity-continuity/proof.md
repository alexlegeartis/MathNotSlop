# The question

In Thompson’s axioms for Minkowski volume , a positive body function $\gamma$ is linearly invariant (a), continuous (b), Euclidean-normalized (c), and the induced homogeneous codimension-one density is convex on the dual (d). Problem 5.1.3 asks, in part:

> Is it possible that a convexity condition on $\sigma$ … implies that the corresponding $\gamma$ is continuous? [Thompson (1996), p. 308, Problem 5.1.3](https://doi.org/10.1017/CBO9781107325845.012).

<div class="theorem">

Fix $k\ge1$. Suppose $\gamma$ is any positive finite linearly invariant function on origin-symmetric $k$-dimensional convex bodies and that its codimension-one density in every $(k+1)$-dimensional normed space is convex. Then $\gamma$ is continuous and globally Lipschitz for logarithmic Banach–Mazur distance in fixed dimension $k$.

</div>

Thus axiom (d) alone together with linear invariance suffices; no stronger all-codimension minimality or Euclidean normalization is needed.

# Graph densities

In a fixed symmetric convex body $B\subset\mathbb R^{k+m}$, set $K_T=\{x:(x,Tx)\in B\}$ for each real $m\times k$ matrix $T$. The area density evaluated on the unnormalized graph wedge of the $k$ columns of $(I,T)^T$ is $$F(T)=\gamma(K_T)/\operatorname{vol}_k(K_T).$$ Indeed, the graph Jacobian appears in both wedge length and Euclidean section volume and cancels. Vary one scalar entry of $T$, keeping all others fixed. The resulting graphs lie in a fixed $(k+1)$-dimensional space, and the graph wedge is affine in the chosen scalar. Within that space the wedge-to-covector map is linear. Applying the assumed convexity to its section of $B$ proves that $F$ is separately convex in all entries. A positive finite separately convex function is locally Lipschitz: repeated one-dimensional Jensen bounds it above by its maximum at the corners of a larger cube; positivity bounds it below; one-dimensional convex slope estimates on an inner cube and telescoping along coordinate lines give the desired bound.

# Exact sections and continuity

Suppose $K_j\to K$ in Hausdorff distance, but $\gamma(K_j)$ does not converge to $\gamma(K)$. Pass to a subsequence bounded away from that value and satisfying $(1-e_j)K\subset K_j\subset(1+e_j)K$ with $e_j\le t_j^2/16$, $t_j=2^{-j}$. Set $K_0=K,t_0=e_0=0$. In $\mathbb R^{3k}$ let $$\phi_t(x)=(x,tx,t^2x),\qquad
 B=\operatorname{conv}\bigcup_{j\ge0}\phi_{t_j}(K_j).$$ The union is compact, and three distinct $t$ values span the whole ambient space by the Vandermonde determinant. Thus $B$ is a symmetric convex body. We claim that the section on each graph is exactly $\phi_{t_j}(K_j)$. For any linear functional $p$ on $\mathbb R^k$, consider $$\ell_j(x,y,z)=(1-t_j^2)p(x)+2t_jp(y)-p(z).$$ On graph $i$ this equals $(1-(t_i-t_j)^2)p(x)$. For $i\ne j$, the squared difference is at least $\max(t_i,t_j)^2/4\ge e_i+e_j$. All multipliers are nonnegative, so its support on the $i$th body is at most $(1-e_j)h_K(p)\le h_{K_j}(p)$. On graph $j$ equality holds. These inequalities for all $p$ prove the exact section claim. The graph matrices $(t_j I,t_j^2 I)^T$ converge to zero; hence $F(T_j)\to F(0)$ by Section 2. Euclidean volumes converge and remain positive. Multiplication by these volumes proves $\gamma(K_j)\to\gamma(K)$, a contradiction.

# Uniform Lipschitz estimate

By invariance, John’s ellipsoid theorem and compactness of the normalized bodies $B_2^k\subset K\subset\sqrt{k}B_2^k$, the continuous function $\gamma$ is bounded above by a finite $M_k$. Suppose $K$ is so normalized and $(1-e)K\subset L\subset(1+e)K$ for $0<e\le1/32$. Use graphs $\phi_{s,t}(x)=(x,sx,tx)$ at $$v_0=(0,0),\quad v_1=(4e,0),\quad v_\pm=(\pm1/2,-1/2).$$ Form $D$ by taking the convex hull of copies of $K$ at $v_0,v_+,v_-$ and $L$ at $v_1$. The three fixed graph axes span the ambient space, so their convex hull of Euclidean unit balls contains a fixed ambient ball; the outer bound is uniform as well. The graph multipliers $1-s/2+t$ and $1+(s-4e)/2+t$ expose the exact $K$ and $L$ sections respectively: the first is one at $v_0$, $1-2e$ at $v_1$, and $1/4$ or $3/4$ at the anchors. The second is one at $v_1$, $1-2e$ at $v_0$, and $1/4-2e$ or $3/4-2e$ at the anchors. The inclusions of $K$ and $L$ give the claimed support bounds for each $p$. On the matrix cube with entries in $[-1,1]$, graph sections of $D$ have a uniform positive Euclidean inradius. Thus $F_D=\gamma(K_T)/\operatorname{vol}(K_T)$ has a uniform upper bound depending on $k,M_k$. The separate-convexity argument gives a uniform Lipschitz bound in the half cube. In particular $|F_D(4eI,0)-F_D(0)|\le Ce$. Volumes differ by $O_k(e)$ and remain uniformly bounded, hence $|\gamma(L)-\gamma(K)|\le C'e$. An optimal or arbitrarily near-optimal Banach–Mazur isomorphism followed by scaling gives such inclusions with $e\le \exp(\delta+\varepsilon)-1$ when logarithmic distance is $\delta$. For small $\delta$ this is $O(\delta)$ by letting $\varepsilon\downarrow0$; for larger $\delta$ use the uniform bound $M_k$. This proves the theorem.

# Related Work

[Thompson (1996), pp. 137–139, Requirement 5.1.1 and p. 308, Problem 5.1.3](https://doi.org/10.1017/CBO9781107325845.012).

The exact axioms and question are Thompson . The graph-area formula is the usual Euclidean change of variables, and one-dimensional convexity and John’s theorem are classical. The constructed common host of exact sections transfers convexity of the area density to variation of the normalization itself; no continuity is assumed in this step. Modern definitions frequently impose continuity or stronger monotonicity. Searches of the exact problem and equivalent continuity implications through December 2026 did not identify this exact implication. No absolute priority claim is made.

# AI Usage

OpenAI Dot developed the section construction and Lipschitz proof, checked the source and prepared this note.

# AI Reviewers

An independent OpenAI Dot review verified the exact axioms, both section constructions and the uniform convexity estimates. No Lean or human peer review is claimed.

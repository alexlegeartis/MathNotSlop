# The questions

Let $E$ be a closed convex subset of a complete real tree, and let $T$ map $E$ to its nonempty closed convex subsets. Write $F=\{p:p\in T(p)\}$, assume $F\ne\varnothing$, and suppose $H(T(x),T(p))\le d(x,p)$ for $p\in F$, as in (Samanmit and Panyanak 2012, (2.4)). Fix $u\in E$ and let $S(x)=P_{T(x)}u$. Using the point at fraction $t$ along a geodesic, denoted $(1-t)x\oplus t y$, the authors’ scheme B is $$y_n=(1-\beta_n)x_n\oplus\beta_n S(x_n),\qquad
x_{n+1}=(1-\alpha_n)x_n\oplus\alpha_n S(y_n).$$ A key is an anchor for which $S(p)=p$ for every $p\in F$. In (Samanmit and Panyanak 2012, sec. 6, pp. 12–13), Questions 1 and 2 ask whether the iterates converge in distance to a point of $F$ without a key. Question 1 assumes both weights stay in a compact subinterval of $(0,1)$ and Condition (I): $d(x,T(x))\ge f(d(x,F))$ for some nondecreasing $f$ with $f(0)=0$ and $f(t)>0$ for $t>0$. Question 2 assumes Hausdorff continuity and hemicompactness (each sequence of vanishing residual $d(x_n,T(x_n))$ has a convergent subsequence), $0\le\alpha_n,\beta_n<1$, and $\sum_n\alpha_n\beta_n=\infty$. Its additional clause is literally $\beta_n<1$.

# A fixed point of the gate selection

The projection estimate of (Samanmit and Panyanak 2012, Lemma 2.4(iv)) gives $d(S(x),S(z))\le H(T(x),T(z))$. Also $F$ is closed: if $p_j\in F$ and $p_j\to p$, then $d(p,T(p))\le 2d(p,p_j)$.

Choose $p_0\in F$ and let $p$ be the nearest point to $u$ in the nonempty compact set $F\cap[u,p_0]$. If $S(p)\ne p$, its gate position lies on $[u,p]$, and we can choose $z\in(S(p),p)$ with $d(z,p)<d(z,S(p))$. Then $d(S(z),S(p))\le d(z,p)$ places $S(z)$ in the component of the tree minus $z$ containing $S(p)$. Meanwhile $d(p,T(z))\le d(p,z)$; thus the gate of $p$ in $T(z)$ is either $z$ or in the component containing $p$. In both cases convexity gives $z\in T(z)$, using the segment from that gate to $S(z)$ in the latter case. This contradicts the choice of $p$. Hence $S$ has a fixed point for every anchor.

For any $S$-fixed point $p$ we have $p\in F$ and $d(S(x),p)\le d(x,p)$. Applying the squared CAT(0) distance inequality twice gives $$d(x_n,p)^2-d(x_{n+1},p)^2\ge
\alpha_n\beta_n(1-\beta_n)d(x_n,S(x_n))^2
+\alpha_n(1-\alpha_n)d(x_n,S(y_n))^2. \tag{1}$$ In particular the sequence is Fejér monotone relative to the fixed points of $S$.

# Question 1: convergence

Both residuals in (1) tend to zero, so $d(x_n,x_{n+1})\to0$. Let $r=\lim_n d(x_n,p)$ at an $S$-fixed point. If $r=0$ there is nothing to prove. If $0<a<r$, changing the point at depth $a$ on successive segments $[p,x_n]$ requires a step of length greater than $2(r-a)$: their common initial segment has length less than $a$ and both radii are at least $r$. Thus the depth-$a$ point is eventually constant. For late $n,m$ this bounds $d(x_n,x_m)$ by $d(x_n,p)+d(x_m,p)-2a$. Sending $a$ to $r$ proves convergence to some $q\in E$.

Condition (I) and $d(x_n,T(x_n))\le d(x_n,S(x_n))\to0$ give $d(x_n,F)\to0$. Closedness gives $q\in F$. The projection estimate now yields $d(S(x_n),S(q))\le d(x_n,q)$, so $S(q)=q$ as well.

# Question 2: counterexample and repair

On $E=[-1,1]$ put $T(x)=\{-x\}$ and $x_1=1$. This map is nonexpansive, Hausdorff-continuous and hemicompact, and every anchor is a key. With $\alpha_n=1/2$ and $\beta_n=1-2^{-n-1}$ we have $\sum_n\alpha_n\beta_n=\infty$, but $x_{n+1}=\beta_n x_n$. The positive infinite product $\prod_{n\ge1}\beta_n$ is not the unique fixed point zero. This also contradicts Theorem 4.10 and Corollary 4.11 as printed, where the same pointwise clause appears.

Under the other hypotheses of Question 2, the sufficient replacement is $$\sum_n\alpha_n\beta_n(1-\beta_n)=\infty .$$ Indeed (1) supplies a subsequence with $d(x_n,S(x_n))\to0$, hence with vanishing $T$-residual. Hemicompactness gives a further subsequence converging to $q$. Hausdorff continuity and the projection estimate imply $S(q)=q$, and Fejér monotonicity gives convergence of the entire sequence to $q$. In particular the repair applies if $\limsup_n\beta_n<1$ and the original sum diverges.

#### Related work.

The gate estimate is already used in the original article. Samanmit’s later thesis (Samanmit 2016, Ch. 5) treats the key case with $\beta_n\to0$ and uses a different, moving-anchor iteration for the non-key case.

# AI Usage

OpenAI Dot developed the arbitrary-anchor fixed-point argument, the convergence and counterexample, and the exposition.

# AI Reviewers

A separate OpenAI Dot research agent checked the printed parameter clause, the gate argument, both convergence proofs, and the reflection counterexample.





Samanmit, Khanitin. 2016. “Fixed Point Theorems and Iteration Processes for Multivalued Nonexpansive Mappings in $\mathbb R$-Trees.” PhD thesis, Chiang Mai University. <https://archive.lib.cmu.ac.th/full/T/2016/math80216ksmit_ch5.pdf>.





Samanmit, Khanitin, and Bancha Panyanak. 2012. “On Multivalued Nonexpansive Mappings in $\mathbb R$-Trees.” *Journal of Applied Mathematics* 2012. <https://doi.org/10.1155/2012/629149>.





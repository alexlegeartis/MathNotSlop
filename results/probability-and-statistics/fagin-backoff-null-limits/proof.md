# Original question

A back-button walk has a finite set of types, a stochastic matrix $M$, and probabilities $\alpha_j\in[0,1]$. Its state is a stack, initially the singleton $i$. At a nonroot stack with top $j$, it pops $j$ with probability $\alpha_j$ and otherwise pushes a type sampled from $M_{j,\cdot}$. At the singleton it always pushes from $M_{i,\cdot}$. The visible process $X_n$ is the top type, not the whole stack. Fagin et al. write (Fagin et al. 2001):

> “It is an open problem as to whether there is always a stationary distribution in the aperiodic null case (we conjecture that there is).” *Fagin et al., §4.2, 2001, printed p. 831 ([author copy](https://people.csail.mit.edu/madhu/papers/2000/back-button-journ.pdf)).*

Here *null* means recurrent with infinite expected return time to the singleton, and the authors’ *stationary distribution* means the ordinary limit of $\mathbb P_i(X_n=j)$. The full stack always alternates its depth parity. The distinction from aperiodicity of the input matrix $M$ is also important.



**Theorem 1**. *For every null back-button walk and initial singleton $i$, there are finite rows $\pi_i,\eta_i$ such that $$\operatorname{Law}_i(X_n)=\pi_i+(-1)^n\eta_i+o(1).$$ In particular both parity limits exist. A type is called active if it can occur at positive depth and $\alpha_j<1$. On active types put $B_{jk}=(1-\alpha_j)M_{jk}/\alpha_j$. Call a strongly connected component critical if its diagonal block in $B$ has spectral radius one. If every critical component contains an odd directed cycle, then $\eta_i=0$. This hypothesis holds under the authors’ visible aperiodicity in their irreducible setting.*



# Pop times and the top-state series

Let $J$ be the types reachable at positive depth. Every $j\in J$ has $\alpha_j>0$, and its entry is eventually popped almost surely: a positive-probability path from the singleton that reaches the entry, followed by nonreturn to its parent, would prevent a return to the singleton. The law of this pop time $T_j$ is independent of the stack below its entry. It is odd. Define $w=z^2$, $c_j=1-\alpha_j$ and $\mathbb E z^{T_j}=zv_j(w)$. First-step decomposition gives $$\label{eq:pop}
 v_j(w)=\frac{\alpha_j}
 {1-wc_j\sum_{k\in J}M_{jk}v_k(w)}.$$ For a terminal type ($\alpha_j=1$), this simply means $v_j=1$. Every $v_j$ has nonnegative coefficients summing to one and is continuous on the closed unit disk. For an active type the coefficients of $1$ and $w$ are positive: for the latter, push a child, immediately pop that child, then pop the original entry. Consequently $|v_j(w)|<1$ for active $j$ when $|w|=1$ and $w\ne1$.

The active matrix $B$ has spectral radius at most one. For real $0<w<1$, write $d_j=1-v_j(w)$. Formula <a href="#eq:pop" data-reference-type="eqref" data-reference="eq:pop">[eq:pop]</a> yields $$d_j=v_j(w)\left[(1-w)c_j/\alpha_j+w(Bd)_j\right]$$ on the active types, since terminal coordinates of $d$ vanish. In each irreducible diagonal component $S$, all active $d_j>0$. Multiplying the restricted inequality by a positive left Perron vector gives $w\min_{j\in S}v_j(w)\,\rho(B_S)\le1$, and $w\uparrow1$ gives the claim. A singleton with zero diagonal has radius zero.

Put $Q_j(z)=v_j(z^2)/\alpha_j$ for $j\in J$, and let $$Q_{\mathrm{root}}(z)=\left(1-z^2\sum_{j\in J}
              M_{ij}v_j(z^2)\right)^{-1},
 \qquad
 H(z)=\operatorname{diag}(c)M_{J,J}\operatorname{diag}(Q(z)).$$ The series $Q_j$ counts loops at a nonroot stack that do not reach its parent: each elementary loop is a push and its complete pop excursion. The root loop factor is similar, but the first push is forced. A finite path ending at a stack splits at the last forward moves along its final stack, with exactly such loops between those moves and after the last one. Summing over the endpoint’s depth gives $$\label{eq:green}
 F_i(z):=\sum_{n\ge0}z^n\operatorname{Law}_i(X_n)
  =Q_{\mathrm{root}}(z)
    \left[e_i^\top+
      z M_{i,J}\operatorname{diag}(Q(z))(I-zH(z))^{-1}\right].$$ The second row in brackets is padded by zeros outside $J$. This decomposition uses the entire paths, not just fixed-stack return probabilities. Its geometric matrix sum converges on $|z|<1$: $\rho(|zH(z)|)\le |z|\rho(H(1))\le |z|$. Indeed, terminal rows are zero, and the active block of $H(1)$ is diagonally similar to $B$.

# Both parity limits

Each $v_j$ is algebraic. After clearing its denominator in <a href="#eq:pop" data-reference-type="eqref" data-reference="eq:pop">[eq:pop]</a>, the system is polynomial and has identity Jacobian in $v$ at $(w,v)=(0,\alpha)$. The germ therefore lies on a nonsingular one-dimensional algebraic component nonconstant in $w$; its coordinate functions are algebraic over $\mathbb C(w)$. Thus $F_i$ is algebraic as well.

At $|w|=1$, $w\ne1$, the Jacobian of the right side of <a href="#eq:pop" data-reference-type="eqref" data-reference="eq:pop">[eq:pop]</a> in the active variables has entries $w c_j v_j(w)^2 M_{jk}/\alpha_j$. Its absolute spectral radius is strictly below one, by the strict active modulus bound and $\rho(B)\le1$. Its denominators are nonzero by <a href="#eq:pop" data-reference-type="eqref" data-reference="eq:pop">[eq:pop]</a> and boundary continuity. The implicit function theorem therefore continues $v$ analytically there. On $|z|=1$, $z\ne\pm1$, the same strict modulus bound on the active columns of $H(z)$ makes $I-zH(z)$ invertible. Null recurrence also requires positive root-transition mass into some active type (otherwise the root returns in two steps), so $Q_{\mathrm{root}}$ has no additional boundary singularity. Formula <a href="#eq:green" data-reference-type="eqref" data-reference="eq:green">[eq:green]</a> continues through all of the unit circle except possibly $\pm1$.

At either exception each coordinate of $F_i$ has a convergent Newton–Puiseux expansion (Flajolet and Sedgewick 2009, Theorem VII.7). Along both real radii its modulus is bounded by $(1-r)^{-1}$. Hence its first exponent is at least $-1$ at each endpoint. Subtract the possible pole terms $\pi_i/(1-z)+\eta_i/(1+z)$. The remainder has an entrywise $O(|1\mp z|^{-1+\varepsilon})$ bound near each endpoint, for some $\varepsilon>0$, and is analytic across the remaining circle. Radial boundary values converge in $L^1$: for $r\ge1/2$, $|1\mp re^{it}|$ is bounded below by a constant times angular distance to the relevant endpoint, and the other arcs are uniformly bounded. Cauchy’s formula and the Riemann–Lebesgue lemma give $o(1)$ for its coefficients. This proves the claimed parity expansion. In particular $\pi_i$ is the already studied Cesàro limit; in the original irreducible setting it is the normalized left fixed vector of $(I-\operatorname{diag}(\alpha))M\operatorname{diag}(\alpha)^{-1}$ by Fagin et al.’s Theorem 4.35.

# Why the other pole disappears

An irreducible nonnegative block of Perron root one with an odd cycle has odd period, hence no eigenvalue $-1$. Subcritical blocks and terminal rows do not supply one either. Thus $I+H(1)$ is invertible, and the bracket in <a href="#eq:green" data-reference-type="eqref" data-reference="eq:green">[eq:green]</a> stays bounded as $z=-r$ tends to $-1$. For the return time $\tau$ to the singleton let $R(w)=\mathbb E_i w^{\tau/2}$. Then $$\frac{1-R(w)}{1-w}
   =\mathbb E_i\sum_{\ell<\tau/2}w^\ell\longrightarrow\infty
       \qquad(w\uparrow1)$$ by monotone convergence, since the stack is null. As $Q_{\mathrm{root}}(-r)=1/(1-R(r^2))$, this gives $(1-r)F_i(-r)\to0$, so $\eta_i=0$.

For an active type $j$ started at its singleton, an odd return to visible type $j$ is possible exactly when there is an odd closed directed walk of active types rooted at $j$. In fact the final depth has the parity of the elapsed time, and the final stack itself gives a legal directed walk. Any terminal type would prevent the next push in the interior of that walk. Conversely, follow the odd closed walk using only pushes. Authors’ visible aperiodicity (§4.2.2) thus supplies the odd-cycle condition on each critical block in the irreducible setting. For reducible chains the stated block condition is sufficient; a gcd test only at the original root is not asserted to suffice.

# Related work

The 2000 proceedings (Fagin et al. 2000) introduced the model; the exact question above is verified in the 2001 journal article. The authors’ Cesàro theorem does not determine the presence of a second, alternating term. Nagnibeda–Woess (Nagnibeda and Woess 2002) study algebraic Green functions and local limit laws on finite-cone-type trees, and Gilch–Müller (Gilch and Müller 2009) study directed covers; fixed-vertex Green functions alone do not control the sum over unbounded depths in a visible-type probability. The proof uses classical algebraic and boundary coefficient methods, not a new general singularity theory.

# AI Usage

OpenAI Dot derived the last-push decomposition over all depths, the two-pole convergence argument and the critical-component criterion. The proof is analytic and uses no computation or Lean.

# AI Reviewers

An independent OpenAI research agent checked the source and its visible-period convention, the stack Green function, the active spectral-radius bounds, the Puiseux boundary-coefficient argument, and the null-return cancellation at $-1$.





Fagin, Ronald, Anna R. Karlin, Jon Kleinberg, Prabhakar Raghavan, Sridhar Rajagopalan, Ronitt Rubinfeld, Madhu Sudan, and Andrew Tomkins. 2000. “Random Walks with Back Buttons.” In *Proceedings of the Thirty-Second Annual ACM Symposium on Theory of Computing*, 484–93. <https://people.csail.mit.edu/madhu/papers/2000/back-button-conf.pdf>.





———. 2001. “Random Walks with Back Buttons.” *The Annals of Applied Probability* 11 (3): 810–62. <https://doi.org/10.1214/aoap/1015345350>.





Flajolet, Philippe, and Robert Sedgewick. 2009. *Analytic Combinatorics*. Cambridge University Press. <https://algo.inria.fr/flajolet/Publications/book.pdf>.





Gilch, Lorenz A., and Sebastian Müller. 2009. “Random Walks on Directed Covers of Graphs.” <https://arxiv.org/abs/0902.0908>.





Nagnibeda, Tatiana, and Wolfgang Woess. 2002. “Random Walks on Trees with Finitely Many Cone Types.” *Journal of Theoretical Probability* 15 (2): 383–422. <https://doi.org/10.1023/A:1014810827031>.





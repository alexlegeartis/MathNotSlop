# The question

Ricceri’s Problem 3 (Ricceri 2004), reposed as Problem 8 (Ricceri 2007), asks whether the set $\{(u,v):J_f'(u)(v)=1\}$ can be disconnected in the strongest vector topology on the Sobolev space. The answer is no, even at critical growth. The later formulation credits T.-C. Tang, by personal communication, for the strictly subcritical negative answer.



**Theorem 1**. *Let $\Omega\subset\mathbb R^n$ be nonempty, bounded and open, with $n\ge3$, let $H=W_0^{1,2}(\Omega)$ with norm $\|u\|_H=\|\nabla u\|_2$, and write $p=2n/(n-2)$. For any Carathéodory function $f$ with $|f(x,s)|\le C(1+|s|^{p-1})$, define $$J_f(u)=\tfrac12\|u\|_H^2-\int_\Omega\int_0^{u(x)}f(x,s)\,ds\,dx.$$ Then $\{(u,v)\in H^2:J_f'(u)(v)=1\}$ is nonempty and path connected in every vector topology on $H$ with its product topology on $H^2$. The paths can be taken in finite-dimensional subspaces. Also, the complement of the critical set of $J_f$ is polygonally path connected.*





*Proof.* The continuous Sobolev embedding into $L^p$ and the growth condition imply $$J_f'(u)(h)=(u,h)_H-\int_\Omega f(x,u)h,$$ with $u\mapsto J_f'(u)$ norm continuous. Indeed, strong convergence in $L^p$ implies convergence in measure, and uniform integrability of the $p$th powers combines with the growth bound to give strong convergence of $f(\cdot,u)$ in $L^{p/(p-1)}$. Integrating this continuous derivative along line segments gives the stated Fréchet derivative.

For any finite-dimensional $E\subset H$ there are $w_j\in E^\perp$ with $\|w_j\|_H=1$ and $\|w_j\|_p\to0$. Take a nonzero real bump $\chi\in C_c^\infty(\Omega)$ and set $g_j=j^{-1}\chi\sin(jx_1)$. Then $\|g_j\|_p=O(j^{-1})$ and, by the Riemann–Lebesgue lemma, $\|g_j\|_H^2\to\tfrac12\|\chi\|_2^2$ while $g_j\rightharpoonup0$ in $H$. For weak convergence the leading gradient term pairs $\cos(jx_1)$ with an $L^1$ function, and the remaining term tends to zero in $L^2$. Subtract the projection onto $E$, which tends strongly to zero, and normalize. No compactness at critical growth is used.

The complement of the critical set is nonempty since $J_f'(w_j)(w_j)\to1$ (use $E=\{0\}$). For two noncritical points $u,v$, choose $\varepsilon>0$ so their closed norm balls of radius $\varepsilon$ contain no critical points. Take the constructed sequence with $E=\mathrm{span}\{u,v\}$. Join $u$ to $u+\varepsilon w_j$, then to $v+\varepsilon w_j$, and then to $v$. The first and last segments lie in the two balls. On the middle segment $u_s=(1-s)u+sv+\varepsilon w_j$, Hölder’s inequality gives $$J_f'(u_s)(w_j)\ge
 \varepsilon-C\bigl(|\Omega|^{1-1/p}+\|u_s\|_p^{p-1}\bigr)\|w_j\|_p>0$$ uniformly for sufficiently large $j$. This gives the polygonal path.

Every noncritical $u$ has a nonempty affine fiber $\{h:J_f'(u)(h)=1\}$. Along a polygonal noncritical path $c$, a local section is $h/J_f'(c(t))(h)$ with a fixed $h$ whose evaluation is nonzero on the corresponding open interval. Take a finite such cover of $[0,1]$ and a continuous partition of unity subordinate to it. The weighted sum of local sections is a section by linearity, with continuous scalar coefficients in a finite span of fixed vectors. Join its endpoint vectors to the desired ones by straight segments in their affine fibers. All path coordinates are continuous in every vector topology, because they are finite linear combinations of fixed vectors with continuous scalar coefficients. ◻



# Scope

This resolves the disconnectedness question in both formulations. It does not answer the adjacent questions or assert multiplicity of critical points.

# AI Usage

OpenAI Dot developed the high-frequency bridge and the affine-fiber path lifting, investigated the literature, and drafted the note.

# AI Reviewers

A separate OpenAI research agent checked the exact primary scope, critical-growth estimate, orthogonality construction, finite-dimensional path lifting, and the distinction from the credited subcritical case.





Ricceri, Biagio. 2004. “Three Topological Problems about Integral Functionals on Sobolev Spaces.” *Journal of Global Optimization* 28: 401–4. <https://doi.org/10.1023/B:JOGO.0000026457.77153.5e>.





———. 2007. “Topological Problems in Nonlinear and Functional Analysis.” In *Open Problems in Topology II*, edited by Elliott Pearl, 585–93. Elsevier.





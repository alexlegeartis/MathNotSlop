# The question

Let $K=\overline{B(0,1)}\subset\Omega=B(0,R)\subset\mathbb C^n$, $R>1$. Write $V_{K,Q}$ and $U_{K,Q,\Omega}$ for the weighted global and relative extremal functions, with logarithmic growth at infinity for the former and negative competitors on $\Omega$ for the latter, as in (Alan 2010). Open Problem 4.1, p. 15, explicitly asks whether equality of the supports of their Monge–Ampère measures implies mutual absolute continuity.



**Theorem 1**. *In every dimension $n\ge1$, the implication is false for smooth strictly plurisubharmonic negative weights on $K$.*



Take $Q(z)=a|z|^2/2-b$, $0<a<1$, $b>a/2$ and $\log R=(b-a/2)/a$. The two envelopes are $$\begin{split}
V(z)&=Q(z)\quad (|z|\le1),\qquad
 V(z)=Q(1)+\log|z|\quad (|z|\ge1),\\
U(z)&=Q(z)\quad (|z|\le1),\qquad
 U(z)=Q(1)+a\log|z|\quad (1\le|z|<R).
\end{split}$$ Indeed both candidates are plurisubharmonic because their log-radius profiles are convex and increasing, and satisfy the respective growth or boundary condition and obstacle constraint. Conversely a competitor cannot exceed the obstacle inside the unit ball. Restrict to each complex line through zero and apply the annular maximum principle to bound it above by the respective log-linear continuation; in the global case use the logarithmic growth bound and let the outside radius tend to infinity. This proves the exact formulas.

A radial continuous plurisubharmonic function with convex log-profile $f(t)$ has cumulative Monge–Ampère mass proportional to $f'(t)^n$ (with the right derivative for closed balls); see (Alan 2010, sec. 3). For smooth profiles this follows by integrating the radial Hessian, and piecewise smooth profiles follow by monotone or locally uniform smooth convex approximation. The mass on a sphere at a corner therefore equals a fixed positive normalization constant times the jump in the $n$th power of the derivative. Both measures have positive densities in the open ball and zero mass outside it. The first has a positive mass on its boundary, proportional to $1-a^n$, whereas the second has none. Thus both supports are the same closed ball and the first is not absolutely continuous with respect to the second.

For the reverse failure, take $a=1$ and choose $b$ and $R$ so $(b-1/2)/\log R=c>1$. The same argument gives outer slopes $1$ and $c$. The relative measure charges the boundary sphere, while the global one does not.

# The radial criterion

Suppose more generally that $Q$ is smooth, strictly plurisubharmonic, radial, and negative on $K$. Set $q(t)=Q(e^t)$ for $t\le0$, $L=\log R$, $a=q'(0)$ and $c=-q(0)/L$. The radial derivative is positive for finite $t$, strictly increasing, and tends to zero at $-\infty$.

Define global switch $t_G=0$ when $a\le1$ and otherwise the unique $t_G<0$ such that $q'(t_G)=1$. Define relative switch $t_R=0$ when $c\ge a$ and otherwise the unique negative root of $$q(t)+(L-t)q'(t)=0.$$ The latter is unique because the left side has derivative $(L-t)q''(t)>0$ and limit $q(-\infty)<0$. The global profile equals $q$ for $t\le t_G$ and continues with slope $1$; the relative profile equals $q$ for $t\le t_R$ and continues linearly to value zero at $L$. Convexity gives admissibility, including the obstacle constraint after an interior switch (the line is tangent there). The same line-restriction and annular comparison prove maximality: the obstacle gives the bound on the inside sphere at the switch, and the growth or outer boundary condition gives the other annular bound.

The supports are respectively the closed balls of radii $e^{t_G}$ and $e^{t_R}$. Within each radius the measure has strictly positive density, and its boundary sphere carries exactly the mass dictated by the slope jump. Thus mutual absolute continuity holds if and only if the switch radii agree and either both switches are interior (no jump for either), or they are both at zero with both boundary jumps positive or both zero. In the last case the conditions are $a<\min(1,c)$ or $a=c=1$. This is a complete radial criterion only; we do not claim a general characterization for arbitrary weights and domains.

# Related work

Alan’s Examples 2.8 and 2.9 already show failures of absolute continuity with distinct supports. Here the supports coincide. The question on which compact sets occur as supports (Problem 4.3) is different.

# AI Usage

OpenAI Dot located the explicit subquestion and derived the radial envelopes, boundary mass counterexamples and radial criterion.

# AI Reviewers

Independent OpenAI Dot review checked the original scope, annular comparison and radial mass calculation. No formal proof assistant was used.





Alan, Muhammed Ali. 2010. “Supports of Weighted Equilibrium Measures and Examples.” <https://arxiv.org/abs/1012.0471>.





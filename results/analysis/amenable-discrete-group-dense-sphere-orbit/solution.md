# A discrete amenable group with dense sphere orbits (2017)

Alexey Kravatskiy · SLOP: Solving Small and Large Open Problems

**Theorem.** Some separable infinite-dimensional real Banach space has a countable locally finite group of surjective linear isometries which is discrete in the weak operator topology and has a dense orbit on the unit sphere. As a locally finite group is amenable, this answers [Question 8.2 of Antunes, Ferenczi, Grivaux and Rosendal (2017)](https://arxiv.org/pdf/1711.03482v1#page=15).

## Finite extension

Let a finite group $K$ act by linear isometries $\rho$ on a finite-dimensional real Banach space $E$, and let $x,y\in S_E$. Given an integer $L\ge1$, we construct a finite group $F$ containing $K$ and an isometric $K$-equivariant embedding $J:E\to E'=\ell_\infty(F;E)$. Writing $\lambda$ for left translation, we obtain $\|\lambda(t)Jx-Jy\|\le1/L$ for some $t\in F$. Evaluation $P(u)=u(1)$ satisfies $PJ=I$ and $\operatorname{rank}(P\lambda(h)J)\le1$ for all $h\in F\setminus K$.

Let $\Gamma=K*\langle s\rangle$ with $s$ of infinite order. Let $\ell(w)$ count $s$ and $s^{-1}$ letters in reduced normal form, expanding powers. Choose norm-one $\varphi_x,\varphi_y$ with $\varphi_x(x)=\varphi_y(y)=1$. Define contractions $B_w$ by the following rules:

- $B_k=\rho(k^{-1})$ for $k\in K$.
- For a nontrivial leading $K$ block of $w=k u$, where $u$ begins with an $s$-letter, put $B_w=B_u\rho(k^{-1})$.
- If left multiplication by $s$ increases $\ell$, put $B_{su}v=\varphi_y(v)B_ux$.
- If left multiplication by $s^{-1}$ increases $\ell$, put $B_{s^{-1}u}v=\varphi_x(v)B_uy$.

These rules are unambiguous by the normal form. They give $B_{kw}=B_w\rho(k^{-1})$ for all $k\in K$ and $\operatorname{rank}B_w\le1$ off $K$. As the lengths of $w$ and $s^{-1}w$ differ by one, the rule for the longer of these two words gives
$$
B_{s^{-1}w}x=B_w y .
$$

Let $V$ consist of the finitely many words of length at most $L+1$. The left action of $K$ on $V$ is defined everywhere, and the partial bijection $w\mapsto sw$ on $V$ extends to a permutation of $V$. These maps define a homomorphism $q:\Gamma\to\operatorname{Sym}(V)$ with finite image $F$. Reading any word $w\in V$ from right to left moves $1$ through the normal-form suffixes, all of which lie in $V$, and finishes at $w$. Thus $q$ is injective on $V$. Identify $K$ with its image and let $t=q(s)$.

On $F$, define $C_{q(w)}=(1-\ell(w)/L)B_w$ for $\ell(w)<L$, and set all other $C_f$ equal to zero. Then $C_{kf}=C_f\rho(k^{-1})$ and $C_1=I_E$. If either $f$ or $t^{-1}f$ is represented in the support, lift the edge to $w,s^{-1}w$; both have length at most $L$ and injectivity rules out a different support lift. The edge identity and the taper, which changes by at most $1/L$ along an edge, give $\|C_{t^{-1}f}x-C_fy\|\le1/L$. Otherwise both terms are zero.

Set $(Jv)(f)=C_fv$. Since all $C_f$ are contractions and $C_1=I_E$, $J$ is isometric. The $K$ formula gives equivariance, and the edge bound gives the desired approximation. Evaluation at the identity yields $P\lambda(h)J=C_{h^{-1}}$, of rank at most one off $K$.

## Induction and discreteness

Start from $E_0=\ell_\infty^2$, the trivial group $K_0$, and $x_0=(1,0)$. Repeatedly use the finite extension with $x=x_0$. Identify old spaces and groups with their embedded copies. Write $P_n:E_{n+1}\to E_n$ for the contractive evaluations, each the identity on $E_n$.

Choose a numbered dense set $(y_{i,j})_{j\ge1}$ of $S_{E_i}$ when $E_i$ is constructed. At stage $n$, serve an unserved triple $(i,j,m)$ with $i\le n$, taking the least $i+j+m$ and breaking ties by a fixed order. Use target $y_{i,j}$ and $L>m$. Each triple eventually becomes eligible and has finitely many predecessors, so it is served. The orbit of $x_0$ under $G=\bigcup_nK_n$ is dense on the sphere of $X$, the completion of $\bigcup_nE_n$. The group acts faithfully by surjective isometries (faithfulness also follows from the isolation estimate below). The limit is separable and infinite-dimensional, since each $\ell_\infty$ extension has at least two coordinates.

The composites of the evaluations give a contraction $P:X\to E_0$ that is the identity on $E_0$. If $h\in G$ is nonidentity, at its first stage $h\in K_{n+1}\setminus K_n$, the lemma implies $\operatorname{rank}(Ph|_{E_0})\le1$. Therefore $\|Ph|_{E_0}-I\|\ge1$, as seen on a unit vector in the kernel of $Ph|_{E_0}$. In $\ell_\infty^2$, some matrix entry of this difference has absolute value at least $1/2$. The four weak operator tests using the two canonical vectors and the coordinate functionals composed with $P$ isolate the identity. Thus the group's weak and strong operator topologies are discrete. Every nonzero orbit is dense in its sphere, so no single vector distinguishes the identity.

[Doucha's work on universal metric actions](https://arxiv.org/abs/1612.09448) studies a different notion of universality; the present theorem is about dense sphere orbits for a single linear action.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the proof, check references, and prepare the manuscript.

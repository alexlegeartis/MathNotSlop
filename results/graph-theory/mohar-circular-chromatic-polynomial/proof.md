#### The question.

For a nonempty finite simple graph $G$, write $P_G$ for the chromatic polynomial, $k=\chi(G)$, and let $c_0$ be the largest real $c\le k$ with $P_G(c)=k!$. Mohar asked whether $\chi_c(G)\le c_0$ (Cameron 2003, Problem 403, p. 447); see also BCC18.12 in the [conference archive](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=53). For $k\ge2$, $P_G(k-1)=0$, and any proper $k$-coloring uses all its colors, whose permutations give $P_G(k)\ge k!$. Thus $c_0>k-1$ by continuity. In particular $\chi_c(G)-c_0<1$. The edgeless case $k=1$ has gap zero.

#### A five-cycle.

In a circular $r$-coloring, the two forward separations between the colors of adjacent vertices are at least one, or equivalently their circular distance is at least one. On an oriented $C_5$, the five forward increments lie in $[1,r-1]$ and sum to an integer multiple of $r$. For $r<5/2$ no such multiple lies in $[5,5r-5]$: indeed $2r<5\le 5r-5<3r$ whenever the latter interval is nonempty. At $r=5/2$ five successive unit steps give a valid coloring. Therefore $\chi_c(C_5)=5/2$. The odd cycle polynomial is $P_{C_N}(q)=(q-1)^N-(q-1)$ for odd $N$, by deletion–contraction. It is strictly increasing on $[2,3]$; in particular $P_{C_5}(5/2)=195/32>6$. Its $6$-level on $[2,3]$ is below $5/2$.

#### Sharp failure on critical graphs.

For fixed $k\ge4$ and odd $N\ge5$, let $G_N=K_{k-3}\vee C_N$, where the join adds all edges between the factors. The join is $k$-critical, meaning that its chromatic number is $k$ and every proper subgraph has smaller chromatic number. Indeed, the factors are respectively $(k-3)$-critical and $3$-critical; a deletion within one factor frees a color there. For deletion of a cross edge $uv$, color the factors with $u$ and $v$ respectively removed using disjoint palettes of sizes $k-4$ and $2$, then give $u,v$ a shared new color. This also covers $k=4$, when the first palette is empty.

A graph with a universal vertex has $\chi_c=\chi$: put the universal vertex at zero in a circular $r$-coloring and take floors of the other colors, which all lie in $[1,r-1]$. Adjacent vertices have ordinary distance at least one and hence different floors, so they use at most $\lfloor r\rfloor-1$ colors in addition to the universal vertex’s color. The reverse inequality follows by placing ordinary colors at equally spaced integer positions. Thus $\chi_c(G_N)=k$.

Writing $(q)_s=q(q-1)\cdots(q-s+1)$, choose the $k-3$ clique colors first and then color the cycle. Polynomial identity gives, for $0\le t\le1$, $$P_{G_N}(k-1+t)
=(k-1+t)_{k-3}\bigl((1+t)^N-(1+t)\bigr).$$ On that interval this is strictly increasing from zero to a value above $k!$, since $(k)_{k-3}=k!/3!$ and $2^N-2>3!$. Consequently $c_0(G_N)=k-1+t_N$ for a unique $t_N\in(0,1)$. For every fixed $t>0$ in the interval the right-hand side diverges as $N$ increases, proving $t_N\to0$. More precisely, $$N\log(1+t_N)=
 \log\!\left(1+t_N+\frac{k!}{(k-1+t_N)_{k-3}}\right)
 \longrightarrow\log(1+2k).$$ Hence $Nt_N\to\log(1+2k)$. In particular $\chi_c(G_N)-c_0(G_N)\to1$, matching the universal strict upper bound.

# Related Work

The circular chromatic number and the standard odd-cycle examples are surveyed by Zhu (Zhu 2001). Only classical chromatic polynomial identities and the explicit join construction are used here. The original inequality is answered in the negative; the sharp gap statement is quantitative and applies with the additional criticality restriction.

# AI Usage

OpenAI Dot’s graph-theory research agent located the original problem, identified the five-cycle counterexample, and derived the critical-family construction and sharp asymptotic gap. The proof is analytic and no computer search is needed.

# AI Reviewers

An independent OpenAI research agent checked the circular-coloring obstruction, chromatic polynomial calculation, criticality for every edge deletion, universal-vertex argument, and sharp asymptotic. The original source and recent literature were independently checked.





Cameron, Peter J. 2003. “Research Problems.” *Discrete Mathematics* 266: 441–51. <https://doi.org/10.1016/S0012-365X(02)00826-9>.





Zhu, Xuding. 2001. “Circular Chromatic Number: A Survey.” *Discrete Mathematics* 229 (1–3): 371–410. <https://doi.org/10.1016/S0012-365X(00)00231-1>.





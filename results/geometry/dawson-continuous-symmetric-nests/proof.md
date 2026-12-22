# The question

A family $(A_t)_{t\in[0,1]}$ of nonempty compact sets in $\mathbb R^d$ is *strongly nested* if $A_s\subset\operatorname{int}A_t$ for $s<t$. In Dawson’s formulation it is continuous in the sense that $$A_t=\overline{\bigcup_{s<t}A_s}\quad(t>0),\qquad
 A_t=\bigcap_{s>t}A_s\quad(t<1).$$ Assume that each $A_t$ is centrally symmetric with center $c_t$.

> Does it follow that the bodies $A_t-c_t$ are strongly nested? *Dawson, Problem 2, p. 217 (2009; proceedings of the 2007 Będlewo workshop)*

For convex bodies this follows by reflection and midpoints. Dawson exhibits nonconvex pairs for which recentering destroys nesting, but conjectures continuity of the nest rules this out (Dawson 2009b, fig. 1 and Remark 2.4).



**Theorem 1**. *Let $(A_t)$ be a strongly nested family of nonempty centrally symmetric compact subsets of $\mathbb R^d$, indexed by a real interval. If the centers $c_t$ vary continuously then the sets $A_t-c_t$ are strongly nested. In particular this holds under Dawson’s continuity assumptions.*



# Exact cancellation along a continuous path



**Lemma 1**. *For every continuous $c:[s,t]\to\mathbb R^d$, $s<t$, there is a partition $s=t_0<\cdots<t_N=t$ into at most $d+1$ intervals and signs $\sigma_i\in\{-1,1\}$ such that $$\sum_{i=1}^{N}\sigma_i
                         (c(t_i)-c(t_{i-1}))=0.$$*





*Proof.* For $x=(x_1,\ldots,x_{d+1})\in S^d$, put $u_0=s$ and $$u_i=s+(t-s)\sum_{j=1}^i x_j^2,\qquad
 F(x)=\sum_{i=1}^{d+1}\operatorname{sgn}(x_i)
                               (c(u_i)-c(u_{i-1})).$$ When $x_i\to0$, its interval length $(t-s)x_i^2\to0$, so the summand extends continuously by zero. The partition is even and the signs odd, hence $F$ is continuous and odd. Borsuk–Ulam (Borsuk 1933) gives a zero; discard zero-length intervals. ◻



This is the continuous-path form of the signed splitting argument used for the Hobby–Rice theorem (Pinkus 1976). No bounded variation or differentiability of $c$ is needed.

# Proof of strong nesting

Write $B_t=A_t-c_t$. For any $u<v$, strong nesting gives $$B_u+(c_u-c_v)\subset\operatorname{int}B_v .$$ Reflection gives the inclusion with the opposite displacement, since $B_u$ and $\operatorname{int}B_v$ are symmetric about $0$. For fixed $s<t$, take the partition and signs from the lemma for $c$ on $[s,t]$. Composing these signed inclusions gives $$B_s+\sum_{i=1}^{N}\sigma_i(c_{t_{i-1}}-c_{t_i})
       \ \subset\ \operatorname{int}B_t .$$ The sum is exactly zero, so $B_s\subset\operatorname{int}B_t$ without taking a limit.

Finally, under Dawson’s set-continuity assumptions, the maximum and minimum of each coordinate on $A_t$ are continuous in $t$. From below this follows directly from the union and closure. From above, extremizers along a decreasing sequence of times have a convergent subsequence in the first compact set, and the limiting point belongs to the intersection. The midpoint of the two corresponding extrema is that coordinate of $c_t$. Thus the centers vary continuously, as required.

# Scope

This proves the recentering conjecture (Dawson 2009a, 2009b), not the separate *Čebyšev* property for translations of nonconvex nests (Dawson 2009b, Remark 2.4 and Fig. 2).

# AI Usage

OpenAI Dot developed the signed displacement formulation and the application of Borsuk–Ulam to preserve strict containment. The proof is analytic and uses no computer-assisted checks.

# AI Reviewers

An independent OpenAI reviewer checked the original nonconvex scope, continuity of the centers, the odd map at vanishing coordinates, and the strict containment under exact cancellation.





Borsuk, Karol. 1933. “Drei Sätze Über Die $n$-Dimensionale Euklidische Sphäre.” *Fundamenta Mathematicae* 20: 177–90. <https://doi.org/10.4064/fm-20-1-177-190>.





Dawson, Robert J. MacG. 2009a. “Continuously Nested Families of Centrally Symmetric Bodies.” In *Convex and Fractal Geometry*, 84:217. Banach Center Publications. Institute of Mathematics, Polish Academy of Sciences. <https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=1>.





———. 2009b. “Some Čebyšev Sets with Dimension $d+1$ in Hyperspaces over $\mathbb{R}^d$.” In *Convex and Fractal Geometry*, 84:89–110. Banach Center Publications. Institute of Mathematics, Polish Academy of Sciences. <https://doi.org/10.4064/bc84-0-6>.





Pinkus, Allan. 1976. “A Simple Proof of the Hobby–Rice Theorem.” *Proceedings of the American Mathematical Society* 60: 82–84. <https://pinkus.net.technion.ac.il/files/2021/02/hr.pdf>.





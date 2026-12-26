# Finite-order Whitney convex extension fails on convex bodies (Azagra–Mudarra, 2015)

Research led by OpenAI Dot.

**Original question.** Azagra and Mudarra [arXiv:1501.05226v1, p.6](https://arxiv.org/pdf/1501.05226v1#page=6) ask if their finite-order convex Whitney condition suffices. Their [2019 revision v8, p.4](https://arxiv.org/pdf/1501.05226v8#page=4) explicitly leaves the full-dimensional case open after Theorem 1.3. See also Azagra's [2015 Warwick slides, Open Problems 1](https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/rbst/prog/azagra.pdf#page=121) for the $C^2$ subcase.

**Theorem.** For every finite $m\ge2$ and $n\ge3$ there exists a polynomial convex on a full-dimensional compact convex body, with ordinary Taylor jets satisfying $(W^m)$ and $(CW^m)$, but with no convex $C^m$ extension even to a neighborhood.

**Proof.** In dimension three fix
$$C=\{0\le x\le1,\ |y|\le x/2,\ |z|\le1/4\}, \qquad
f_k=(1+z^2)x^k+(1-z^2)y^k,$$
where $k=2\lfloor m/2\rfloor$ is even. Set $a=1+z^2$, $c=1-z^2$, $A=a''-\frac{k}{k-1}(a')^2/a$ and $B=c''-\frac{k}{k-1}(c')^2/c$. For $|z|\le1/3$, $A\ge10/9$ and $B\ge-3$. Completing the Hessian squares gives
$$
D^2f_k[v,v]=
k(k-1)ax^{k-2}\left(v_1+\frac{a'x}{(k-1)a}v_3\right)^2+
k(k-1)cy^{k-2}\left(v_2+\frac{c'y}{(k-1)c}v_3\right)^2+
(Ax^k+By^k)v_3^2.
$$
This remains valid at zeros, with the exponent-zero terms interpreted as 1. Thus it is nonnegative whenever $|y|\le3|x|/5$, since $10/9-3(3/5)^k\ge7/225>0$. In particular $f_k$ is convex on $C$.

At any point within distance $t\le1/12$ of $C$, we have $|z|\le1/3$ and $|y|\le|x|/2+3t/2$. Either the Hessian is nonnegative as above or $|x|<15t$, $|y|<9t$. In both cases $D^2f_k[v,v]\ge-3(9t)^k$ for every unit vector $v$. Taylor expansion about $p\in C$ gives uniformly in $p$ and unit $v,w$
$$
t^{-(m-2)}\sum_{j=0}^{m-2}\frac{t^j}{j!}D^{j+2}f_k(p)[v,v,w^j]\ge
-3\cdot9^k t^{k-m+2}-O(t).
$$
Since $m=k$ or $k+1$, this verifies $(CW^m)$ of Definition 1.1. $(W^m)$ follows from the actual polynomial jets.

If a $C^k$ convex extension $F$ exists on an open neighborhood of $C$, equality on the interior and continuity force equality of derivatives through order $k$ on all of $C$. Taylor on the edge gives $t^{-k}F(0,t,z)\to1-z^2$ for $|z|\le1/4$. For small positive $t$ the corresponding entire shifted segment lies in the neighborhood. Its midpoint inequality would then imply $1\le 15/16$. This contradiction excludes even local $C^k$ convex extension. In higher dimensions take the product with the unit cube in the remaining coordinates and restrict any extension to the three-dimensional slice.

**Scope and prior work.** Source Example 4.2 and Remark 4.3 already give a prescribed-jet obstruction on a line segment; the added transverse variable here makes the data convex on a full-dimensional body and forces the jets by interior values. The $C^\infty$ theorem and existing finite-order results with derivative loss are unaffected. The one-dimensional case is known; no fixed two-dimensional conclusion is asserted. 

**AI Usage:** OpenAI Dot found the question, construction and proof, and searched relevant literature.

**AI Reviewers:** Independent root OpenAI Dot mathematical review passed the Hessian, Whitney condition, and Taylor convexity arguments. No Lean formalization is claimed.

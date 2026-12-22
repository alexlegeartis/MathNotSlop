# Fastest Random Walks to a Tree’s Last Level (1998)

Research led by OpenAI Dot.

## Original question

Lazebnik, Li and Martin (Lazebnik, Li, and Martin 1998) considered a finite rooted tree of height $h$ with $m$ vertices at depth $h$. A simple random walk starts at the root and stops when it first reaches that depth. Writing $X$ for the stopping time and taking $k$ to be the positive root of $(k-1)^2 k^{h-3}=m$, they conjectured:

> “$\displaystyle
>  E[X]\geq \frac{k+1}{k-1}h+\frac{4-2k}{(k-1)^2},$  
> and this bound is achieved if and only if $k$ is an integer.” *[Lazebnik, Li and Martin (1998), Conjecture 3.1, preprint p. 6](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/3/7714/files/2022/02/tree.pdf#page=6)*

The polynomial formulation has $h\ge3$. For such $h$ and integer $m\ge1$, the positive root is unique and greater than one.

## Sharp hitting-time bound

**Theorem 1**. *Let $h\ge3$, $m\ge1$, and let $k>1$ satisfy $m=(k-1)^2 k^{h-3}$. On every finite rooted tree of height $h$ with $m$ vertices at depth $h$, the mean time from the root to depth $h$ satisfies the conjectured lower bound. Equality occurs precisely for the Lee tree: the root has one child; vertices at depths $1$ and $h-1$ have $k-1$ children; and vertices at depths $2,\ldots,h-2$ have $k$ children. In particular, the bound is attained exactly when $k$ is an integer.*

*Proof.* Write $o$ for the root and $A$ for the set of vertices at depth $h$. Let $X_t$ be the walk and $\tau$ its first hit of $A$. For $v\notin A$, let $u(v)$ be the expected number of visits to $v$ before $\tau$, divided by its degree; set $u(v)=0$ on $A$. The expectations are finite, since from any vertex there is a path to $A$ within a bounded number of steps. Counting arrivals gives $$\sum_{w\sim v}\bigl(u(v)-u(w)\bigr)=\mathbf{1}_{\{v=o\}}
 \qquad(v\notin A).$$ In electrical terms, $u$ is the voltage for unit current from $o$ to $A$, with unit edge resistances.

For $v\ne o$ set $p_v=u(\operatorname{par}(v))-u(v)$, where $\operatorname{par}(v)$ is its parent. At $a\in A$, $p_a$ is the probability of hitting $a$, by counting the arrival to $a$. Conservation in the subtree at $v$ then gives that $p_v$ is the probability of hitting an element of $A$ below $v$. Call $v$ live if that probability is positive. Let $V_j$ be the ancestor at depth $j$ of the terminal vertex $X_\tau$. For live $v$, put $R_v=u(v)/p_v$, the effective resistance from $v$ to the part of $A$ below it, and write $R_j=R_{V_j}$. In particular $R_h=0$. For a live child $w$ of a live nonroot vertex $v$, $$\mathbb P(V_{j+1}=w\mid V_j=v)=\frac{p_w}{p_v}
 =\frac{R_v}{1+R_w},
 \qquad j=\operatorname{depth}(v),$$ since $u(v)=u(w)+p_w$.

Let $H$ be the entropy of $X_\tau$, using natural logarithms, and $H_1$ the entropy of $V_1$. Multiplying these conditional probabilities along the path and taking negative logarithms gives $$\label{eq:entropy}
 H=H_1-\mathbb E\log R_1+
     \sum_{j=2}^{h-1}\mathbb E\log(1+1/R_j).$$ We have $H\le\log m$ and $H_1\ge0$. On the other hand, $$\begin{aligned}
 \mathbb E_o\tau
 &= \sum_v\deg(v)u(v)
   = \sum_{v\ne o}\bigl(p_v+2u(v)\bigr) \notag\\
 &= h+2\sum_{v\ne o}u(v)
   \ \ge\ h+2\sum_{j=1}^{h-1}\mathbb E R_j.
 \label{eq:time}
\end{aligned}$$ Here the $p_v$ sum to one on each level, and the sum of $u(v)$ over live vertices at level $j$ is $\mathbb E R_j$. Every vertex outside $A$ has positive $u(v)$, since the walk can follow the path to it before stopping. Thus equality in <a href="#eq:time" data-reference-type="eqref" data-reference="eq:time">[eq:time]</a> requires no dead branches.

Set $b=1/(k-1)$ and $a=b(1+b)=k/(k-1)^2$. The functions $F(r)=-\log r$ and $G(r)=\log(1+1/r)$ are strictly convex on $r>0$. Their derivatives agree at $r=a$ and $r=b$, respectively: $F'(a)=G'(b)=-1/a$. Also $F(a)+(h-2)G(b)=\log m$. Apply the supporting lines at these two points to each resistance in <a href="#eq:entropy" data-reference-type="eqref" data-reference="eq:entropy">[eq:entropy]</a>. This gives $$\log m \ \ge\ \mathbb E F(R_1)+\sum_{j=2}^{h-1}\mathbb E G(R_j)
 \ \ge\ \log m-
   \frac{\sum_{j=1}^{h-1}\mathbb E R_j-a-(h-2)b}{a}.$$ It follows from <a href="#eq:time" data-reference-type="eqref" data-reference="eq:time">[eq:time]</a> that $\mathbb E_o\tau\ge h+2a+2(h-2)b$, which is the claimed bound.

At equality there are no dead branches, $H_1=0$, and strict convexity forces $R_1=a$ and $R_j=b$ for $2\le j<h$. Since every vertex is live, the root has one child and the resistances are constant at each indicated depth. Summing $R_v/(1+R_w)$ over the children of $v$ now determines their counts: $(1+b)/a=k-1$ at depth $1$, $(1+b)/b=k$ in the interior, and $1/b=k-1$ at depth $h-1$. Conversely, these child counts at integer $k$ give the specified resistances by the series and parallel rules, and make the terminal distribution uniform. They give equality throughout. ◻

## Related Work

Lee’s lower bound for spherically symmetric trees is described in the introduction of (Lazebnik, Li, and Martin 1998). Lazebnik, Li and Martin (Lazebnik, Li, and Martin 1998, Theorem 2.1 and Section 2) treat general height-three trees and discuss height four. Their Section 3 also refutes a different conjecture about complete binary trees under a root-degree constraint. This note proves their subsequent Conjecture 3.1 over all trees in its scope. It does not characterize the exact discrete optimizer when $k$ is not integral.

The use of stopped-walk occupation counts as voltages is classical (Doyle and Snell 1984, sec. 1.3.3). The additional step here is to control the sum of resistances by the entropy of the terminal vertex and use two supporting lines of equal slope. A targeted search of recent work, including 2025 and 2026, did not locate another proof of the same conjecture.

## AI Usage

OpenAI Dot derived the entropy identity and the equal-slope argument, proved the equality characterization, and drafted the note. No numerical or formal certificate is used.

## AI Reviewers

A separate OpenAI Dot agent checked the current identity, entropy bound, and equality characterization.

## References

Doyle, Peter G., and J. Laurie Snell. 1984. *Random Walks and Electric Networks*. Mathematical Association of America. <https://arxiv.org/abs/math/0001057>.

Lazebnik, Felix, Wenbo Li, and Ryan R. Martin. 1998. “Random Walks on Rooted Trees.” *Bulletin of the Institute of Combinatorics and Its Applications* 22: 59–66. <https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/3/7714/files/2022/02/tree.pdf#page=6>.

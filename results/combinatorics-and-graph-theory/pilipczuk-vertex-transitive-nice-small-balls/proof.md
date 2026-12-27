::: slopquestion
Do there exist $\epsilon$-nice graphs with the $\epsilon$-small balls property for arbitrarily small $\epsilon$ and large $n$, preferably with vertex-transitivity?
:::

::: theorem
**Theorem 1**. *For every $0<\epsilon<1/2$ there are arbitrarily large vertex-transitive $n$-vertex graphs having no induced perfect subgraph of size at least $n^\epsilon$, no disjoint anticomplete sets each of size at least $\epsilon n$, and all balls of radius $\lfloor1/\epsilon\rfloor$ of size less than $\epsilon n$.*
:::

# A sparse outer graph

Fix $\epsilon$, choose $m=2^d$ large and set $\delta=\epsilon/4$ and $D=\lceil4\delta^{-2}\log(4m)\rceil$. Sample $g_1,\ldots,g_D$ independently uniformly from $\mathbb F_2^d$. Let $H$ have an edge for every distinct pair whose sum occurs among these generators. Its degree is at most $D$. The auxiliary averaging operator $Tf(x)=D^{-1}\sum_i f(x+g_i)$ is diagonal on characters. On each nontrivial character its eigenvalue is the mean of independent uniform signs. Hoeffding's inequality and a union bound give $$\Pr(\max_{a\ne0}|\lambda_a|>\delta)\le2m\exp(-D\delta^2/2)<1.$$ Fix generators satisfying the bound. For disjoint $U,V$ each of size at least $h=\lfloor\epsilon m/2\rfloor\ge\epsilon m/3$, centering the two indicators yields $$\langle 1_U,T1_V\rangle\ge\frac{|U||V|}{m}-\delta\sqrt{|U||V|}>0.$$ Hence there is an edge between them. The auxiliary inclusion of loops and repetitions does not matter because the sets are disjoint. With $r=\lfloor1/\epsilon\rfloor$, every ball in $H$ contains at most $(D+1)^r$ vertices: count sequences of $r$ generator moves or stays. Choose $d$ large enough that this is less than $\epsilon m/2$.

# Dense fibers

On $\mathbb F_2^k$, with $s=2^k$, independently include every nonzero vector as a Cayley connection with probability $1/2$. Let $R$ be the resulting graph. Write $t=4k$, $B=t^3+t$. Every set of size greater than $B$ contains $t$ elements with distinct unordered pair sums: greedily add a new element $x$ to an existing set $Q$ of size $j<t$, avoiding its elements and the at most $j\binom j2$ values $x=y+a+b$ with $y,a,b\in Q$ and $a\ne b$. This exhausts collisions of a new pair sum with an old one. For any such $t$-set all its $\binom t2$ sums correspond to independent connection bits. The probability of any monochromatic such set is at most $$2s^t2^{-\binom t2}<1$$ for all sufficiently large $k$. Fix $R$ with $\alpha(R),\omega(R)\le B$. A perfect induced subgraph of $R$ then has at most $B^2$ vertices, by coloring it with its clique number of colors.

# Product

Use the lexicographic product $G=H[R]$ on $\mathbb F_2^d\times\mathbb F_2^k$: fibers are copies of $R$ and adjacent outer vertices give complete bipartite coupling. Translation preserves all adjacency, making $G$ a Cayley graph and vertex-transitive. Its order is $n=ms$. Every perfect induced subgraph restricts to a perfect subgraph on each fiber, hence has size at most $mB^2<n^\epsilon$ for large $k$ with fixed $m$. If disjoint anticomplete sets $A,B'$ have sizes at least $\epsilon n$, their outer supports $I,J$ each have size at least $\epsilon m$. Select $U\subseteq I$ of size $h$ and $V\subseteq J\setminus U$ of size $h$. This is possible even for overlapping supports. The outer edge between them induces an edge from $A$ to $B'$, a contradiction. Every $G$-path projects to an outer walk with possible stays, so a radius-$r$ ball has at most $s(D+1)^r<\epsilon n/2$ vertices. This proves the theorem. For a simultaneous sequence $\epsilon\to0$ take $\epsilon=d^{-1/3}$ and $k=d^2$. Then $D=O(d^{5/3})$, $(D+1)^r=2^{O(d^{1/3}\log d)}=o(\epsilon m)$, and $mB^2=2^dO(d^{12})=o(n^\epsilon)$. All choices can be made deterministically by selecting the lexicographically first finite samples satisfying the guarantees; no efficient algorithm is claimed.

# Scope

The ingredients are elementary character concentration and a coarse Ramsey estimate for random Cayley graphs; much stronger bounds for the latter are known [@green; @mraz]. The contribution is their combination with the product. We do not assert $C_5$-freeness or the finer iterated-logarithm ball-size regime mentioned separately in the question.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the two Cayley constructions and product proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the original problem, character tail bound, Sidon extraction, hereditary perfectness, overlapping fiber supports and simultaneous limit.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].

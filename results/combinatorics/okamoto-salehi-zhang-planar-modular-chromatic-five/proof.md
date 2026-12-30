# A nine-vertex planar graph of modular chromatic number five (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

For a finite simple connected graph $G$ with at least two vertices, a modular $k$-coloring labels vertices by residues $c(v)\in\mathbb Z/k\mathbb Z$ so that the neighbor sums $s(v)=\sum_{u\sim v}c(u)$ differ at adjacent vertices. The least such $k\ge2$ is $\operatorname{mc}(G)$, and $\operatorname{mc}(G)\ge\chi(G)$ because the neighbor sums form a proper coloring.

Okamoto, Salehi and Zhang (2010), [Problem 5.4, p. 18 of the authors' manuscript](https://www.salehi.faculty.unlv.edu/MC1.pdf#page=18), ask:

> Does there exist a planar graph whose modular chromatic number is 5?

This is repeated in Andrews–Lumduanhom–Zhang (2014), [Problem 2.5, p. 81](https://combinatorialpress.com/article/jcmcc/Volume%20090/vol-090-paper%206.pdf#page=7), and Zhang (2016), [Question 11.2.16, p. 110](https://doi.org/10.1007/978-3-319-30518-9_11).

## Theorem

There is a planar graph $G$ on nine vertices with $\chi(G)=4$ and $\operatorname{mc}(G)=5$.

### Construction and ordinary chromatic number

Begin with $K_4$ on vertices $0,1,2,3$ embedded on the sphere. Insert each new vertex in the indicated triangular face and join it to its three corners.

| New vertex | Face |
|---|---|
| 4 | 013 |
| 5 | 012 |
| 6 | 025 |
| 7 | 134 |
| 8 | 347 |

The first two faces belong to the initial $K_4$, and the subsequent faces are created by vertices $5,4,7$ respectively. This gives a planar graph and the following complete neighborhood table.

| $v$ | $N(v)$ |
|---|---|
| 0 | 1,2,3,4,5,6 |
| 1 | 0,2,3,4,5,7 |
| 2 | 0,1,3,5,6 |
| 3 | 0,1,2,4,7,8 |
| 4 | 0,1,3,7,8 |
| 5 | 0,1,2,6 |
| 6 | 0,2,5 |
| 7 | 1,3,4,8 |
| 8 | 3,4,7 |

Every new vertex must take the fourth color missing at its three mutually adjacent older neighbors. Consequently $\chi(G)=4$, and the only four-color partition up to relabeling is

$$A=\{0,7\},\quad B=\{1,6,8\},\quad C=\{2,4\},\quad D=\{3,5\}.$$

### Obstruction modulo four

Let $M$ be the adjacency matrix. Consider the three indicator vectors $\mathbf{1}_{H_i}$ for

$$H_1=\{1,6,8\},\quad H_2=\{0,1,3,4,5,8\},\quad H_3=\{2,4,5,6,7,8\}.$$

Their neighborhood intersection counts are:

| Set / vertex | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| $H_1$ | 2 | 0 | 2 | 2 | 2 | 2 | 0 | 2 | 0 |
| $H_2$ | 4 | 4 | 4 | 4 | 4 | 2 | 2 | 4 | 2 |
| $H_3$ | 4 | 4 | 2 | 4 | 2 | 2 | 2 | 2 | 2 |

Every entry is even, so $M\mathbf{1}_{H_i}=0$ over $\mathbb F_2$. If a modular four-coloring existed, its neighbor sums $s=Mc$ would take distinct residues $a,b,\gamma,d$ on the four classes $A,B,C,D$. Reducing modulo two and using symmetry of $M$ gives $\mathbf{1}_{H_i}^{\mathsf T}s=0$ for all $i$. The class counts in the three sets give

$$b\equiv0,\quad a+\gamma\equiv0,\quad a+d\equiv0\pmod 2.$$

Thus $b$ is even, and $a,\gamma,d$ share one parity. This is impossible for a permutation of $0,1,2,3$, which contains exactly two odd residues. Smaller moduli are excluded by $\chi(G)=4$.

### A modular five-coloring

Use the following labels and induced neighbor sums modulo five:

| $v$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| $c(v)$ | 4 | 2 | 1 | 3 | 1 | 1 | 0 | 4 | 4 |
| $s(v)$ | 3 | 4 | 0 | 1 | 2 | 2 | 1 | 0 | 3 |

The neighborhood table verifies these sums. The four initial sums are distinct, and each inserted vertex has a sum different from the three face-corner sums. Thus all edges are distinguished. This proves $\operatorname{mc}(G)=5$.

## Related Work and a correction

The original paper's [Theorem 4.2](https://www.salehi.faculty.unlv.edu/MC1.pdf#page=12) gives $\operatorname{mc}(K_r\square K_2)=r+1$ for $r\ge3$ not congruent to 2 modulo 4, and $r$ for $r\equiv2\pmod4$. The $r=4$ graph is nonplanar (contract the other clique to obtain a $K_5$ minor). Paramaguru–Sampathkumar (2014), [Theorem 2.10](https://ejgta.org/index.php/ejgta/article/download/28/25#page=8), give $\operatorname{mc}(C_{4m+2}\vee C_{4n+2})=5$ for $m,n\ge1$, but these joins contain $K_{3,3}$.

Mahalakshmi–Rajasekaran (2026), [Theorems 4.3 and 4.5](https://etamaths.com/ijaa/article/24-106/ijaa-24-2026-106.pdf#page=16), assert $\operatorname{mc}(C_m\circ K_n)=n+1$ for $m\ge3,n\ge4$ and $\operatorname{mc}(K_m\circ K_n)=n+1$ for $3\le m\le n,n\ge4$. Their rooted product attaches one copy of $K_n$ at each vertex of the host by identifying it with the clique root. For $n=4$, the cycle hosts and $K_3,K_4$ hosts give planar graphs; the claimed values would answer the historical question. However, the following correction shows that their values in these cases are four, not five.

**Lemma.** For every nonempty finite simple graph $H$ satisfying $\chi(H)\le4$, $\operatorname{mc}(H\circ K_4)=4$.

**Proof.** Work in $\mathbb Z/4\mathbb Z$. Choose a proper four-color vector $s$ on the host $H$, write its adjacency matrix $A_H$, and define its root-label vector

$$t=(I-2A_H)(2\mathbf 1-s).$$

Because $(I-2A_H)^2=I$, we have $2\mathbf1-t+2A_Ht=s$. At root $i$, put $u_i=(A_Ht)_i$ and $q_i=t_i-u_i$. Give the three nonroot clique vertices the three distinct residues not equal to $q_i$. Their sum is $2-q_i$, and the total clique label sum is $T_i=2+u_i$.

The root sum is $T_i-t_i+u_i=2+2u_i-t_i=s_i$. The nonroot vertex labeled $r$ has sum $T_i-r$, and hence the three nonroots realize the three residues other than $T_i-q_i=s_i$. The host edges are separated by $s$ and every clique edge is separated. A contained $K_4$ forces the reverse inequality. $\square$

The deduction of a lower bound from modular colorings of initially disjoint cliques in the 2026 proof of Theorem 4.3 is not valid: root sums include the host-neighbor labels, so restricting a modular coloring of the rooted product to an isolated clique need not preserve its defining condition. The lemma corrects the relevant planar cases; the nine-vertex graph above supplies a valid existence witness. No other original problem, minimal-size assertion, or uniform upper bound for planar graphs is claimed.

## References

- F. Okamoto, E. Salehi and P. Zhang, *A Checkerboard Problem and Modular Colorings of Graphs*, Bull. Inst. Combin. Appl. 58 (2010), 29–47. [Authors' manuscript](https://www.salehi.faculty.unlv.edu/MC1.pdf#page=18).
- E. Andrews, C. Lumduanhom and P. Zhang, *From Combinatorial Problems to Graph Colorings*, J. Combin. Math. Combin. Comput. 90 (2014), 75–95. [Article](https://combinatorialpress.com/article/jcmcc/Volume%20090/vol-090-paper%206.pdf).
- P. Zhang, *A Kaleidoscopic View of Graph Colorings*, SpringerBriefs in Mathematics, 2016, Chapter 11. [DOI](https://doi.org/10.1007/978-3-319-30518-9_11).
- N. Paramaguru and R. Sampathkumar, *Modular colorings of join of two special graphs*, Electron. J. Graph Theory Appl. 2 (2014), 139–149. [DOI](https://doi.org/10.5614/ejgta.2014.2.2.6), [article](https://ejgta.org/index.php/ejgta/article/download/28/25#page=8).
- S. Mahalakshmi and G. Rajasekaran, *Some Results on Modular Coloring Problems of Some Graph Operations*, Int. J. Anal. Appl. 24 (2026), 106. [DOI](https://doi.org/10.28924/2291-8639-24-2026-106), [article](https://etamaths.com/ijaa/article/24-106/ijaa-24-2026-106.pdf#page=16).

## AI Usage

OpenAI Dot developed the construction, parity obstruction, explicit labeling and rooted-product correction, and located relevant sources.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the mathematical certificates, the corrected rooted-product result, the original question and related literature.

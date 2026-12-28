# A non-idomatic maximum b-coloring of a connected product of complete graphs (2010)

## Question

Valencia-Pabon ([Conjecture 1, p. 100](https://mc.sbm.org.br/wp-content/uploads/sites/15/2021/08/39-11.pdf#page=8)) conjectured that every $b$-coloring of a direct product of complete graphs $\prod_{i=1}^{k}K_{n_i}$, with $k,n_i\ge2$, is an idomatic partition. The question also appears in the author's 2010 slides ([slides, p. 82](https://lipn.fr/~cb/Seminaires/Slides/valenciapabon.pdf#page=82)). In the direct product, two vertices are adjacent exactly when they differ in every coordinate. A proper coloring is a $b$-coloring if each color has at least one vertex adjacent to every other color; it is idomatic (also called a fall-coloring) if every vertex has that property. The two-factor case is known, including Silva ([Theorem 4](https://arxiv.org/abs/1607.08453v3)). Silva's three-factor fall-coloring is not a counterexample.

> **Paraphrase.** Is every $b$-coloring of a direct product of complete graphs idomatic? [Valencia-Pabon (2010), Conjecture 1](https://lipn.fr/~cb/Seminaires/Slides/valenciapabon.pdf#page=82).

The literal conjecture allows disconnected graphs. Already $K_2\times K_2\times K_3$ consists of two copies of $C_6$, indexed by parity of the two binary coordinates. Color one cycle cyclically $1,2,3,1,2,3$ and the other alternately $1,2$. This three-color $b$-coloring is not idomatic. Our main result is stronger: a connected example at the degree upper bound.

## Theorem

The connected four-regular graph $K_2\times K_3\times K_3$ has a five-color $b$-coloring that is not idomatic. Its $b$-chromatic number is five.

**Proof.** Write vertices as $(e,i,j)$, with $e\in\{0,1\}$ and $i,j\in\{0,1,2\}$. Each vertex has four neighbors in the opposite layer. Any two vertices in layer zero share a neighbor in layer one by choosing each ternary coordinate different from both corresponding coordinates. Every vertex in layer one has neighbors in layer zero; hence the graph is connected.

Color the two layers by
$$
 A=\begin{pmatrix}5&3&2\\4&2&3\\1&2&5\end{pmatrix},
 \qquad
 B=\begin{pmatrix}4&2&3\\1&3&4\\5&1&1\end{pmatrix}.
$$
Rows and columns are indexed by $0,1,2$. The four neighbors of a vertex correspond to deleting its row and column in the opposite layer. Their sorted colors are:
$$
 N_A=\begin{pmatrix}1134&1145&1135\\1123&1345&1245\\2334&1344&1234\end{pmatrix},
 \quad
 N_B=\begin{pmatrix}2235&1345&1224\\2235&1255&1235\\2233&2345&2345\end{pmatrix}.
$$

Each string is a multiset of four colors. No entry includes the color of its own vertex. The coloring is therefore proper. For each color, the following vertex sees every other color:

| Color | Vertex | Neighbor colors |
|---|---|---|
| 1 | (1,2,1) | 2345 |
| 2 | (0,1,1) | 1345 |
| 3 | (0,1,2) | 1245 |
| 4 | (1,1,2) | 1235 |
| 5 | (0,2,2) | 1234 |

Thus the coloring is a $b$-coloring. Each $b$-vertex of a $q$-coloring has degree at least $q-1$, so $q\le5$. Yet $(0,0,0)$ has color five and sees no vertex of color two. Color class two is not dominating. This proves the theorem.

## More factors

For every appended sequence of complete factors of orders at least two, color by the original first three coordinates. Adjacency projects to adjacency, giving properness. Any lift of a displayed $b$-vertex can reach each other color by choosing an original neighbor and a distinct coordinate in each appended factor. Any lift of $(0,0,0)$ still sees no color two. Thus the products are counterexamples too. When every appended order is at least three the common-neighbor connectivity argument extends coordinatewise. We do not assert maximality of the five-color coloring on the enlarged products.

Only the original coloring conjecture is settled; the other idomatic-partition classification questions are not claimed.

## Related Work

The two-factor theorem and Silva’s three-factor fall-coloring do not imply the claim for arbitrary products. The connected maximum-color witness is the contribution; the lift is not a separate question.

## AI Usage
An OpenAI research agent found the finite coloring, verified its entries and proved the product extension, and screened primary and later literature.

## AI Reviewers
An independent OpenAI Dot agent checked the original indexed journal statement and the author's workshop slides, every neighbor entry, connectedness, maximality, the lift, and relevant later work. The review also identified a simpler disconnected example, which is distinguished from the connected result. No Lean formalization is claimed.


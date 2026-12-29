# Polynomial evaluation of the rational-subsemigroup kernel idempotent

Alexey Kravatskiy

Research led by OpenAI Dot.

## The question and result

Let $X$ be a nonempty finite totally ordered alphabet and $T\subseteq X^+$ a nonempty rational subsemigroup: a regular language of nonempty words closed under concatenation. Enumerate $T$ in shortlex order, comparing length first and then lexicographic order, as $v_1,v_2,\ldots$. Put



$$
w_1=v_1,\qquad w_{n+1}=(w_nv_{n+1}w_n)^{(n+1)!}.
\tag{1}
$$



[Costa and Steinberg (2009), Theorem 7.4](https://arxiv.org/pdf/0908.0439v1#page=27) prove that this sequence converges to a computable idempotent $\rho_T$ in the minimal ideal of the closure of $T$ in the free profinite semigroup. It specializes to the [Reilly–Zhang (2000)](https://doi.org/10.1007/s000120050183) kernel idempotent when $T=X^+$. Immediately after Corollary 7.5, [p. 28 of arXiv:0908.0439v1](https://arxiv.org/pdf/0908.0439v1#page=28) (also [institutional preprint p. 33](https://www.mat.uc.pt/preprints/ps/p0928.pdf#page=33)), they ask whether the polynomial-time evaluation algorithm for the latter extends to arbitrary rational subsemigroups. The journal paper appeared in [2011](https://doi.org/10.1112/plms/pdq024).

> whether the polynomial time algorithm in [9] to compute the Reilly-Zhang idempotent [...] can be extended to arbitrary rational subsemigroups.

Reference [9] in the quoted 2009 version is Almeida and Volkov.

## Related Work

[Almeida and Volkov (2003), §4, Lemma 4.2, Proposition 4.3, Lemma 4.4 and Theorem 4.5](https://doi.org/10.1142/S0219498803000519) already use a descending-idempotent staircase and restricted-attainability (RA) searches in their PI algorithm for the full free semigroup, attaining an $O(k^5)$ bound for a $k$-element target and a fixed alphabet. Their [2006 paper](https://doi.org/10.1142/S0218196706002883) studies other implicit operations. Here the new step is a direct search for the first word whose *image* changes the current idempotent, incorporating the automaton for $T$ into the search.

**Theorem.** Given a finite semigroup $S$ of order $k$ by its multiplication table, a morphism $\varphi:X^+\to S$ by the images of the letters, and an automaton for $T$, the exact value $\widehat\varphi(\rho_T)$ is computable in time polynomial jointly in these inputs. For an epsilon-free nondeterministic finite automaton (NFA) with $m$ states and $h$ labelled transitions accepting only nonempty words, the number of graph and multiplication-table operations is



$$
O((m+h)m(k+1)^3+k^2\log(k+1)+|X|(k+1)),
$$



with polynomial bit arithmetic for small factorials. The continuous extension $\widehat\varphi$ evaluates the particular limit in (1), not an arbitrary idempotent in the minimal ideal of $\varphi(T)$.

## 1. Cutoff and stabilization

Write $U=\varphi(T)$. Adjoin a fresh identity $1$ to $S$, even if it already has an identity, to get $S^1$ of order $k+1$. Reading $x$ on this monoid sends $s$ to $s\varphi(x)$. The product with the given NFA has $m(k+1)$ vertices. Every $a\in U$ is represented by a word accepted by a path ending with a final NFA state and semigroup component $a$. Delete repeated-vertex segments of a shortest successful path. Since $a\ne1$, the word remains nonempty; we have obtained a representative of length at most



$$
r=m(k+1)-1.
\tag{2}
$$



This is the product-automaton bound of Costa–Steinberg, Lemma 7.3, equally applicable to an NFA.

Let $N$ count the words of $T$ of length at most $r$; we will not compute it. A shortest word $v\in T$ has length at most $m-1$, since the NFA accepts no empty word and its shortest successful path has no repeated vertex. Consequently $v,v^2,\ldots,v^k$ are distinct members of $T$ of length at most $r$, so $N\geq k$.

For each $s\in S$, its unique idempotent power $s^\omega$ occurs among $s,\ldots,s^k$. Indeed, take $i<j\leq k+1$ with $s^i=s^j$; the least multiple of $j-i$ at least $i$ is at most $j-1$, is in the periodic tail and gives an idempotent power. Any two idempotent powers coincide on taking a common positive multiple of their exponents. The periodicity implies $s^{n!}=s^\omega$ for $n\geq k$. Thus the table of all omega powers costs $O(k^2)$ multiplications.

Set $e_n=\varphi(w_n)$. For $n\geq k$ this is idempotent, including the case $k=1$, and (1) becomes



$$
e_{n+1}=(e_n\varphi(v_{n+1})e_n)^\omega.
\tag{3}
$$



With the natural partial order on idempotents, $f\preceq e$ means $ef=fe=f$. Both products with $e_n$ fix the right side of (3), so $e_{n+1}\preceq e_n$, and there can be at most $k-1$ strict decreases.

The source's stabilization argument shows that $e_N$ lies in the minimal ideal of $U$: every $v_i$ with $i\leq N$ is a factor of $w_N$ with surrounding blocks in $T$ or empty, by the recursive definition (1). By (2) every $a\in U$ thus divides $e_N$ in $U^1$. Choosing $a$ from the unique minimal ideal of $U$ proves the claim. This ideal is completely simple and has no strictly comparable idempotents in the natural order, and (3) remains in it. Hence $e_n=e_N$ for $n\geq N$ and



$$
\widehat\varphi(\rho_T)=e_N.
\tag{4}
$$



## 2. First-successor search

For a word $w$ of length at most $r$ and a subset $B\subseteq S$, we find the least word in shortlex order satisfying



$$
v\in T,\quad w<v,\quad 1\leq|v|\leq r,\quad \varphi(v)\in B.
\tag{5}
$$



The empty word is permitted as an initial sentinel $w$.

A deterministic comparator records the length $j\leq r$ read so far and the sign of the lexicographic comparison with the corresponding prefix of $w$. While reading at most $|w|$ letters, fix the sign at the first unequal letter. Beyond that length the sign is irrelevant. Accept if $j>|w|$, or if $j=|w|$ and the sign is positive. Disallow transitions beyond $r$. There are at most $3(r+1)$ comparator states.

Use the product of this comparator, the NFA for $T$, and the letter-action automaton on $S^1$. Accept when the three components indicate acceptance in $T$, a strictly greater shortlex word, and image in $B$, respectively. The accepted words are exactly (5). There are at most $3m(k+1)(r+1)$ vertices and $3h(k+1)(r+1)$ labelled edges.

To find the lexicographically first among shortest successful labels, compute distances to the accepting set by reverse breadth-first search in this graph. If all initial vertices have infinite distance, there is no such word. Otherwise retain all initial vertices with the minimum finite distance $d$. At each step with remaining distance $j>0$, consider edges from retained vertices to vertices with distance $j-1$, choose the least label among these edges, and retain every such endpoint attainable with the chosen label. The retained set consists exactly of endpoints with the chosen prefix that admit a shortest completion. Greedy choice of the least label therefore gives the least shortlex accepted word. This process does not determinize the NFA.

Distances strictly decrease, so each vertex is retained at most once in the reconstruction. Inspecting its edges and marking selected targets takes work linear in the graph size in total (only the marks used need to be cleared). Every final retained vertex has the same semigroup component $\varphi(v)$, determined by the common word. We have found the word and its value in $O((m+h)(k+1)(r+1))$ graph operations.

## 3. Evaluator

Use (5) with $B=S$ to find the first $k$ shortlex words $v_1,\ldots,v_k$, starting with the empty sentinel and repeatedly setting $w$ to the returned word. These searches succeed by $N\geq k$. Compute $e_1,\ldots,e_k$ using (1) and repeated squaring for the factorial powers.

Now start with $(w,e)=(v_k,e_k)$. Form the set



$$
B_e=\{a\in S:(eae)^\omega\ne e\},
$$



which requires $O(k)$ table operations from the omega-power table.

Search for the first successor in (5) with $B=B_e$. If none exists, return $e$. Otherwise replace $w$ by the returned word $v$, replace $e$ by $(e\varphi(v)e)^\omega$, and repeat.

Suppose the current pair is $(v_i,e_i)$. If the successor is $v_j$, every intervening word $v_\ell$ for $i<\ell<j$ has image outside $B_e$. The recurrence (3) thus keeps its idempotent equal to $e$ through those indices and makes exactly the prescribed change at $j$. Our new pair is $(v_j,e_j)$. If the search fails, the same argument gives $e=e_N$; by (4) this is the desired value. The potentially enormous enumeration index $j$ is not needed once the loop starts.

Each successful iteration strictly decreases the idempotent, so there are at most $k-1$ such iterations and one final unsuccessful search. Including initialization, there are at most $2k$ successor searches.

## 4. Complexity

Using (2), the total search work is



$$
O(k(m+h)(k+1)(r+1))=O((m+h)m(k+1)^3).
$$



Each of the initial $k$ factorial exponents has $O(k\log(k+1))$ bits, so repeated squaring requires $O(k^2\log(k+1))$ table multiplications in total, and forming the factorials costs polynomial bit arithmetic. All omega powers and the changing subsets $B_e$ take $O(k^2)$ table operations, and precomputing the letter transitions costs $O(|X|(k+1))$. The graph indices are of logarithmic bit-width in the graph size. Reading the explicit multiplication table and the automaton is also polynomial in their input sizes. An automaton with epsilon transitions can first be normalized by epsilon closure, replacing epsilon–letter–epsilon paths by labelled edges and adjusting initials and finals. Intersection with the two-state automaton for $X^+$ excludes the empty word if necessary. Neither step requires subset determinization.

For $T=X^+$ and fixed alphabet, a two-state automaton suffices, giving $O(k^3)$ graph and table operations plus polynomial bit arithmetic. This is a smaller displayed operation-count upper bound than Almeida–Volkov's Theorem 4.5, not a measured improvement or optimality result. Their staircase idea and Costa–Steinberg's cutoff and stabilization are credited above. The direct bad-image test and product automaton prove the general rational-subsemigroup extension. Lemma 7.2 of Costa–Steinberg also yields a polynomial-time computable idempotent in the $\mathcal J$-class of an irreducible sofic shift by applying the theorem to its rational loop language.

## AI Usage

OpenAI Dot developed the direct image-based successor search, its complexity analysis and the manuscript, using the earlier construction and algorithm cited above.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the mathematical proof, the source question, the operation counts and bit complexity, and relevant prior literature on 29 December 2026. 

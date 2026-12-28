# Original questions

Two words are $k$-Abelian equivalent if they have the same counts of all contiguous factors of length at most $k$. A word is a *strongly $k$-Abelian $p$th power* if it is equivalent to an ordinary $p$th power of a nonempty word. Huova and Saarela ask:

> What is the length of the longest word avoiding strongly $k$-abelian $n$th powers? *(Huova and Saarela 2013, sec. 4, p. 167), with $n$ denoting the exponent.*

They also ask there for the number of powers of a given length, the number of equivalence classes containing a power of that length, and the number of avoiders of a given length. Section 5 asks for the number of words containing at least one such factor, the complement of the avoider count. We treat all these quantities, keeping $p\ge2$ for the exponent and $L$ for the word length.

# Exact tests and counts

Fix an alphabet $\mathcal A$ of size $q\ge1$ and put $h=k-1$. Let $V=\mathcal A^h$ and $E=\mathcal A^k$ be the vertices and edges of the directed de Bruijn graph: an edge runs from its $h$-prefix to its $h$-suffix. Write $v=q^h$, $e=q^k$ and $d=e-v$. For $h=0$ this is one vertex with $q$ loops. For a word of length at least $h$, let $s,t$ be its initial and terminal $h$-words and $c$ its edge count vector. Its class is exactly $(s,t,c)$: counts at length $j$ are obtained from the counts of one-letter right extensions plus the suffix indicator, and taking the difference recovers that suffix; left extensions recover the prefix. This also shows that all classes at lengths below $h$ are singletons.

With $\partial$ the out-minus-in incidence map, a nonnegative integral vector $c$ realizes a word starting at $s$ and ending at $t$ precisely when $\partial c=\delta_s-\delta_t$ and its positive edge support, including $s,t$, is connected without edge directions. The empty support is allowed if $s=t$. This is the Euler walk criterion, obtained by adding an edge from $t$ to $s$ and then removing it from an Euler circuit. The word length is $h+\sum c_a$.

For $t,s\in V$, let $b(t,s)$ be the count vector of the $h$ edges obtained by appending the letters of $s$ starting at $t$. If $L=pm$ and $m\ge\max(1,h)$, the exact strong-power condition is that the vector $$f=\frac{c-(p-1)b(t,s)}p
 \label{eq:test}$$ is nonnegative integral and has connected support including $s,t$. The empty-support convention is unchanged. Indeed, the internal edges of the root occur $p$ times, and each junction contributes one bridge; no length-$k$ factor crosses two junctions when $m\ge h$. Conversely the vector in <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a> has divergence $\delta_s-\delta_t$ and total $m-h$. An Euler walk gives the root, whose power has the required class. For $1\le m<h$, compare with the powers of the finitely many $m$-letter roots. Lengths not divisible by $p$ and the empty word are rejected.

Thus exponentiation bijects length-$m$ classes with the classes containing a power of length $pm$. For $m\ge h$ this follows from the affine edge identity. If $1\le m<h$, the length-$m$ prefix is recovered from the length-$m$ counts by subtracting the counts of one-letter left extensions. Thus distinct roots cannot merge. For direct evaluation of the length-$m$ class count when $m\ge h$, take the coefficient of $z^{m-h}$ in $$\sum_{s,t\in V}\mathop{\mathrm{CT}}_{\mathbf X}
 \left[\frac{X_t}{X_s}
 \sum_{\substack{F\subseteq E\\F\ \mathrm{connected\ including}\ s,t}}
 \prod_{a:u\to w\ \text{in }F}\frac{zX_u/X_w}{1-zX_u/X_w}\right].
 \label{eq:ct}$$ The graph condition again allows the empty support only for $s=t$. Expansion counts positive integer vectors on each support once; the constant term imposes the required incidence. For $m<h$ the count is simply $q^m$ when $m\ge1$.

For a fixed triple $(q,k,p)$, a finite deterministic power automaton stores the endpoint words, length modulo $p$, and, for each edge, both $c_a$ modulo $p$ and $\min(c_a,(p-1)h+1)$. It stores the initial short word until the long-length rule applies and treats length zero separately. These data update by appending a letter and decide <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a>, including which residual counts are positive. Let $U_{ij}$ count letters on transitions from state $i$ to $j$, $i_0$ be the initial state, and $a$ the accepting indicator. The number of length-$L$ powers is $\mathbf e_{i_0}^{\,T}U^L a$.

For avoidance, track the set of power-automaton states of all nonempty suffixes of the prefix read. When reading $x$, update each member and the initial state by reading $x$, and delete the transition if an accepting state is reached. Initially the suffix-state set is empty. On reachable states let $W$ be this letter-count matrix. The counts of avoiders and words containing a power factor are $$\mathbf e_\varnothing^{\,T}W^L\mathbf1,\qquad
 q^L-\mathbf e_\varnothing^{\,T}W^L\mathbf1.$$ The reachable safe graph is acyclic by the bound below. Consequently its longest path from the empty state is the exact maximum length, equivalently the degree of the polynomial $\mathbf e_\varnothing^{\,T}(I-zW)^{-1}\mathbf1$.

# A polynomial bound on the longest avoider

For $h\ge1$, the maximum avoider length is at most $$2h-1 + (p+1)h\,v^2 p^{d+1}.
 \label{eq:bound}$$ For $h=0$ it is at most $p^q-1$, by taking two equal prefix letter count vectors modulo $p$. On a unary alphabet the exact maximum is $p-1$.

To prove <a href="#eq:bound" data-reference-type="eqref" data-reference="eq:bound">[eq:bound]</a>, consider all $L-2h+1$ cuts with at least $h$ letters on both sides. Record the preceding $h$ letters $Q$, the following $h$ letters $P$, and the edge counts of the prefix modulo $p$. With its fixed start and end $Q$, the prefix has fixed divergence. The residues on the edges of an underlying spanning tree are uniquely determined by the other residues and this divergence, by successively considering the leaves. This works even when $p$ is composite. There are thus at most $v^2p^{d+1}$ records. If $L$ exceeds <a href="#eq:bound" data-reference-type="eqref" data-reference="eq:bound">[eq:bound]</a>, one record occurs more than $(p+1)h$ times, and we can greedily choose $p+2$ occurrences spaced at least $h$ apart.

Take the factor from just after the first cut through the last cut. It starts with $P$ and ends with $Q$. The count vector $a$ of all transitions between these cuts is zero modulo $p$; its first $h$ edges have count $b=b(Q,P)$, so the factor’s own internal count vector is $c=a-b$. Moreover $a$ contains at least $p+1$ disjoint copies of the bridge, one starting at each chosen cut except the last. Thus $(a-pb)/p$ is nonnegative integral and has the same positive edge support as $a$, which is connected and includes $P,Q$. The factor has length $\sum_{j\in E} a_j$ divisible by $p$. Now <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a> proves it is a strong power. This also supplies a finite cutoff for the longest-path computation.

# Sharp density of powers

For fixed $q,k,p$ there exists $\rho<1$ such that at length $L=pm$, as $m\to\infty$, the number of strongly $k$-Abelian powers is $$q^L \big(p^{-d}+O(\rho^L)\big).
 \label{eq:density}$$ The unary case is exact. Suppose $q\ge2$. For a uniform word, any particular edge count dominates its number of occurrences among disjoint $k$-blocks, a binomial count of success probability $q^{-k}$. Therefore the probability some edge count is at most $(p-1)h$ is exponentially small. Apart from this error, <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a> is simply the target $c\equiv -b(t,s)\pmod p$ for each pair of endpoints $s,t$. Writing $T=L-h$ for the number of edges, the target $a=-b(t,s)$ has divergence $\delta_s-\delta_t$ and total congruent to $T$.

Put $\zeta=\exp(2\pi i/p)$ and for $\theta\in(\mathbb Z/p\mathbb Z)^E$ define $$M_\theta(u,w)=q^{-1}\sum_{a:u\to w}\zeta^{\theta_a}.$$ Given start $s$, the $s,t$ entry of $M_\theta^T$ is the Fourier-weighted probability of terminal $t$. The matrix $M_0$ is stochastic and $(M_0^T)_{s,t}=1/v$ for $T\ge h$ because the last $h$ letters are fresh and uniform. Each $M_\theta$ has spectral radius at most one. If it has a unit-modulus eigenvalue $\lambda$, start at a maximum modulus coordinate of an eigenvector $z$. Equality in the triangle inequality propagates to all vertices by strong connectivity and gives $$\zeta^{\theta_a}=\lambda z_u/z_w\qquad (a:u\to w).$$ Conversely this relation exactly gives $M_\theta=\lambda\operatorname{diag}(z)M_0\operatorname{diag}(z)^{-1}$. A fixed loop forces $\lambda=\zeta^\ell$, and each vertex phase relative to a fixed base vertex is a $p$th root of unity by following a path. There are exactly $p^v$ such characters: one exponent $\ell$ and $v-1$ free normalized vertex exponents $r_u$, all modulo $p$, recovered uniquely from the loop and the edge relations. This also covers the single vertex with parallel loops when $h=0$.

Fourier inversion at the target uses the factor $\zeta^{-\theta\cdot a}$. For each of these $p^v$ characters, $\theta\cdot a=\ell T+r_s-r_t$ modulo $p$, canceling the phase in $(M_\theta^T)_{s,t}$. Each character contributes $1/v$ before the normalizing factor $p^{-e}$. All other matrices have spectral radius strictly below one; they are finitely many, so their powers are bounded by $O(\rho_1^T)$ for some $\rho_1<1$. Summing over terminals and averaging over the start gives $p^{v-e}$ plus exponentially small error. Adding the edge-abundance error proves <a href="#eq:density" data-reference-type="eqref" data-reference="eq:density">[eq:density]</a>.

# Related Work

Huova and Saarela (Huova and Saarela 2013, Lemmas 8 and 11 and Theorem 12) give the Euler model, sufficient divisibility and abundance conditions, and unavoidability. They also note the equality of class counts for square roots and square-containing classes. Saarela (Saarela 2016, Theorem 6.1) obtains the order of growth of cumulative power-class counts. Cassaigne, Karhumäki, Puzynina and Whiteland (Cassaigne et al. 2017, Theorem 9) establish rationality for counting all root classes, so rationality of the resulting power-class counts alone is not new. Further work (Karhumäki et al. 2017) counts members of a prescribed class. The statements here pertain to strong powers, not ordinary blockwise $k$-Abelian repetitions.

Peter Graham (2026) answered the whole-word counting question in a preprint dated 11 December and registered on 12 December 2026. His Theorem 1 and Sections 2–4 give a rational generating function and the same residual-support criterion and limiting proportion; his proof of Lemma 2 explicitly contracts total variation at a geometric rate, which also implies exponential convergence for the uniform source. Zixuan He (2026) answered the longest-avoider and avoidance-count questions on 13 December 2026: his Theorem 1 gives the same capped-residue suffix-state transfer, its finite generating polynomial, and complementary counts. These works predate the posting of this note. The results above are therefore presented as alternative derivations, not first answers to these questions. The displayed polynomial bound is an additional estimate: for $q,k\ge2$ fixed, its exponent in $p$ is $q^k-q^{k-1}+2$, smaller than $q^k(q^k+3)/2$ in He’s Theorem 2. He also gives exact boundary cases for $k=1$ and the unary alphabet.

# AI Usage

OpenAI Dot developed the residual-support test, the suffix-state transfer and the spaced-cut bound, and derived the Fourier classification of the nondecaying characters.

# AI Reviewers

A separate OpenAI reviewer checked the original questions, the Euler realization and finite transfer, the spaced-cut argument, and the character count and exponential error in the density formula.





Cassaigne, Julien, Juhani Karhumäki, Svetlana Puzynina, and Markus A. Whiteland. 2017. “$k$-Abelian Equivalence and Rationality.” *Fundamenta Informaticae* 154: 65–94. <https://doi.org/10.3233/FI-2017-1553>.





Huova, Mari, and Aleksi Saarela. 2013. “Strongly $k$-Abelian Repetitions.” In *Combinatorics on Words*, 8079:161–68. Lecture Notes in Computer Science. <https://doi.org/10.1007/978-3-642-40579-2_18>.





Karhumäki, Juhani, Svetlana Puzynina, Michaël Rao, and Markus A. Whiteland. 2017. “On Cardinalities of $k$-Abelian Equivalence Classes.” *Theoretical Computer Science* 658: 190–204. <https://doi.org/10.1016/j.tcs.2016.06.010>.





Saarela, Aleksi. 2016. “Equivalence Relations Defined by Numbers of Occurrences of Factors.” *Fundamenta Informaticae* 145 (3). <https://doi.org/10.3233/FI-2016-1367>.





Graham, Peter. 2026. “Counting words equivalent to powers.” Zenodo, version 1. <https://doi.org/10.5281/zenodo.25123254>.

He, Zixuan. 2026. [“Exact counting of strong abelian-power avoidance.”](https://worldresearchstate.com/research/papers/WRS-P008579/v/1/) WRS Research, WRS-P008579-v1. Originally registered at <https://doi.org/10.5281/zenodo.25144132>.

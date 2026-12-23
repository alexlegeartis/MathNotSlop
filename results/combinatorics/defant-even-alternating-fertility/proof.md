# Original question

Write $s$ for West’s stack-sorting map. Equivalently, if $v$ is the maximum letter of a word written $L\,v\,R$, then $s(L\,v\,R)=s(L)s(R)v$, with the empty word fixed. Throughout, alternating means $\sigma_1<\sigma_2>\sigma_3<\cdots$. Defant (Defant 2022, Theorem 4.8) expresses the number of alternating preimages of an odd-length permutation as a sum of products of Catalan numbers over its valid hook configurations. He asks:

> Find an analogue of Theorem 4.8 for permutations of even length. *Defant, Problem 4.9, p. 23 of the 2020 preprint (Defant 2020); also p. 22 of the revised preprint (Defant 2022).*

The question is per prescribed output, not just about the total number of alternating permutations sorted by two passes.

# The two alternating tree shapes

A word with distinct labels is the inorder reading of a unique decreasing binary plane tree, obtained by splitting at its maximum. Its postorder is $s$ of that word. A nonempty odd alternating inorder corresponds to a full tree, with zero or two children at every vertex. A nonempty even alternating inorder corresponds to a tree with one unary vertex, at the end of the right spine, having a left child; all other vertices have zero or two children. The right spine starts at the root and follows right edges, and its length counts vertices.

To verify these statements, in an alternating word of length greater than one the maximum has even index. Its left word is odd and alternating; its right word is alternating with the original parity and may be empty only for even total size. The two descriptions follow by induction, including the converse: a nonempty full left subtree has odd size, so the adjoining root is at an even position. The one-letter case is a full tree.

Let $G_q(r)$ be the number of shapes of the appropriate type of size $q\ge1$ with spine length $r\ge1$, and let $C(x)=1+xC(x)^2$ be the Catalan series. Then $$\begin{aligned}
 G_{2m+1}(r)&=[x^{m-r+1}]C(x)^{r-1},\\
 G_{2m}(r)&=[x^{m-r}]C(x)^r.
\label{eq:G}
\end{aligned}$$ A negative exponent gives zero. At each nonterminal spine vertex there is a nonempty full left subtree. In even length there is one at the terminal unary vertex as well, whereas in odd length the terminal vertex is a leaf. Counting internal vertices of the off-spine subtrees gives the displayed powers. For an increasing prescribed postorder every shape has a unique decreasing labelling, so <a href="#eq:G" data-reference-type="eqref" data-reference="eq:G">[eq:G]</a> also gives the spine vector for each increasing component.

# What a hook does to the spine

In the iterative rightmost-descent decomposition of (Defant 2022, secs. 3–4), let $d$ be the rightmost descent of the current output $\pi$. Choose a hook to an index $j>d+1$ with $\pi_j>\pi_d$. The intervening word $Q=\pi_{d+1}\cdots\pi_{j-1}$ is the sheltered component and is increasing. The unsheltered word $U$ retains positions $1,\ldots,d,j+1,\ldots,|\pi|$. Put $t=|U|-d=|\pi|-j$.

The tree operation inserts a parent at the vertex $v$ carrying $\pi_d$ in the tree for $U$. The new parent carries $\pi_j$, has $v$ as left child, and has the sheltered tree on its right. For clarity, in a tree of postorder $\pi$ the old parent of $v$ cannot immediately follow it since $\pi_{d+1}<\pi_d$. Hence $v$ is a left child, with a nonempty intervening right subtree of that parent. Cutting this subtree and contracting the resulting left edge gives $U,Q$. In the inverse construction any ancestor immediately above the inserted parent has a label in the increasing suffix after $j$, larger than $\pi_j$. Thus the insertion preserves decreasing labels and is inverse to the cut. Defant’s iterative bijection identifies the entire hook choice sequences with the ordinary valid hook configurations.

In postorder the right-spine vertices occupy, in reverse order, a contiguous terminal segment. Consequently, if the upper tree’s spine length is $h$, then $v$ belongs to that spine exactly when $h>t$. If $h\le t$, insertion leaves the spine length $h$ unchanged, and the sheltered tree must be full. If $h>t$ and the shelter has spine length $r$, the new spine length is $t+1+r$: the $t$ ancestors above $v$, the new parent, and the sheltered spine. Now the upper tree must be full. Indeed, a binary graft creates no unary vertex, and the unique unary vertex, if present, must be on the new right spine. These conditions are also sufficient, and the inverse cut places the unary vertex in the corresponding component.



**Theorem 1**. *For each valid hook configuration $H$ of $\pi$, perform its rightmost-descent deletions. Record each sheltered length $q$ and offset $t$ as above. Start at the terminal increasing component of length $m$ with vector $V=G_m$. Reinsert the hooks in reverse order. For each recorded pair $(q,t)$, add $V(h)G_q(r)$ to the new vector at index $$\begin{cases}
 h,&h\le t \text{ and }q\text{ is odd},\\
 t+1+r,&h>t \text{ and }m\text{ is odd},
 \end{cases}$$ and add nothing if neither condition holds. Then replace $m$ by $m+q+1$ and continue. Let $W(H)$ be the sum of the final vector entries. The exact number of alternating preimages is $$\#\{\sigma:s(\sigma)=\pi,\ \sigma\text{ alternating}\}
   =\sum_{H\in\operatorname{VHC}(\pi)}W(H).$$*



The proof is the inverse cut and spine update just established, starting with the exact terminal vectors. In odd total size, the retained pieces must all be odd, and either spine branch accepts all its relevant pairs. Summing over the spine then recovers Defant’s published Catalan products. In even size it is not enough to have just one even component: its unary vertex must stay on the final spine. For example, output $1324$ has a hook from position 2 to 4, with unsheltered word $13$ and shelter $2$. Its unique upper tree has a unary root. The graft moves it off the right spine, and the hook contributes zero.

For a positive increasing output, the single empty hook configuration uses just its vector $G_q$. For an output with no valid hook configurations the sum is zero. The empty output has one empty preimage, if included.

# A cubic-arithmetic calculation

The hook sum can be computed without enumerating its terms. For each contiguous postorder interval, count trees of its parity type, starting with count one for a singleton. An interval whose last entry is not its maximum has count zero. Otherwise choose each possible nonempty odd-length left prefix among the entries before the root, multiply its count by the count of the remaining right interval, and sum. In even length an empty right interval gives factor one; in odd length greater than one it is forbidden. Postorder makes both pieces contiguous. The two tree descriptions prove the recursion, and interval maxima can be precomputed. There are $O(n^2)$ interval states and $O(n)$ splits per state, giving $O(n^3)$ arithmetic operations on polynomial-bit integers.

# Related work and scope

The decreasing-tree bijection, the odd-length formula, and the underlying hook decomposition are Defant’s (Defant 2022). The extra right-spine state is needed because the even-length tree family is not preserved by every binary graft. The formula counts fibres of a prescribed output in one pass; it does not assert new enumeration formulas for arbitrary numbers of sorting passes.

# AI Usage

OpenAI Dot identified the terminal unary vertex invariant, derived the Catalan spine vectors and hook transitions, and drafted the proof and interval implementation. A direct small-permutation comparison checked counts through length eight; the proof does not depend on that computation.

# AI Reviewers

An independent review in the parent Dot thread verified the two parity types, the Catalan initial vectors, the rightmost-descent hook bijection and spine update, and the interval recursion.





Defant, Colin. 2020. “Troupes, Cumulants, and Stack-Sorting.” <https://arxiv.org/pdf/2004.11367v1>.





———. 2022. “Troupes, Cumulants, and Stack-Sorting.” *Advances in Mathematics* 399: 108270. <https://doi.org/10.1016/j.aim.2022.108270>.





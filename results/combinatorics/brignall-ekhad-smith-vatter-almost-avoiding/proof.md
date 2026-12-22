Write $\operatorname{Av}(\sigma)^{+t}$ for the permutations that become $\sigma$-avoiding after deleting at most $t$ entries. This is different from allowing at most $t$ occurrences of $\sigma$.



**Theorem 1**. *For every fixed integer $t\ge0$, the ordinary generating functions of $\operatorname{Av}(231)^{+t}$ and $\operatorname{Av}(321)^{+t}$ lie in $\mathbb Q(x,\sqrt{1-4x})$.*



This is Conjecture 10 in the 2008 manuscript (Brignall et al. 2008, 8), renumbered Conjecture 11 in the archival preprint (Brignall et al. 2009, 8).

# 1. The $321$ class: fixed tableau tails

By Greene’s theorem (Greene 1974), the longest $321$-avoiding subsequence of a permutation of Robinson–Schensted shape $\lambda$ has length $\lambda_1+\lambda_2$, since a $321$-avoider is the union of two increasing subsequences. The desired permutations are therefore counted by the sum of $(f^\lambda)^2$ over shapes $\lambda=(a,b,\nu)$, where the fixed lower tail $\nu$ has size $s\le t$. Allow $b=0$ when the tail is empty.

Fix $\nu$, put $r=2+\ell(\nu)$, $A=a+r-1$, $B=b+r-2$, $N=A+B$, and $c=2r-3-s$, so the permutation length is $n=N-c$. With $\gamma_j=\nu_j+r-2-j$, the Vandermonde form of the hook formula is $$f^{(a,b,\nu)}=C_\nu\frac{n!}{N!}\binom NA
 P(A,B),\qquad
 P(A,B)=(A-B)\prod_j(A-\gamma_j)(B-\gamma_j),$$ where $C_\nu$ is a rational constant. We sum the square over $A>B$ and $B\ge\nu_1+r-2$ (use $\nu_1=0$ for the empty tail). By symmetry and the vanishing at $A=B$, this is half the unrestricted sum over $0\le A\le N$ minus the fixed-number boundary terms at small $A$ or $B$, also with factor $1/2$, for all sufficiently large $N$.

If $c\le0$, then $n!/N!$ is polynomial in $N$. Otherwise write $n!/N!=1/(N)_c$, using falling factorials. The $\gamma_j$ include $1,\ldots,c-1$: with $d=r-2$, they arise by adding nonincreasing increments $\nu_j-1$ to $d,d-1,\ldots,1$. If a number $i$ in that range is missing then its own increment, and all increments to larger numbers, are positive, of total at least $d-i+1$. But the total is $s-d=d+1-c$, so $i<c$ is impossible. Splitting $A-B$ in $P$ gives two terms divisible by $(A)_c$ and $(B)_c$, respectively. Expanding in shifted falling factorials after factoring, $P$ is a linear combination of $(A)_p(B)_q$ with $p+q\ge c$.

The identity $$\binom NA (A)_p(B)_q=(N)_{p+q}\binom{N-p-q}{A-p}$$ now cancels the denominator $(N)_c$ in each of the two squared factors. We are left with polynomials in $N$ multiplying pairs of shifted binomials. Each unrestricted sum is a shifted central binomial by Vandermonde: $$\sum_A\binom{N-p-q}{A-p}\binom{N-p'-q'}{A-p'}
 =\binom{2N-p-q-p'-q'}{N-p'-q}.$$ Each boundary term at fixed $A$ or $B$ is polynomial in $N$ for large $N$, by choosing with the fixed complementary bottom index if needed. If $\mathcal C(x)=(1-\sqrt{1-4x})/(2x)$, the generating function of $\binom{2m+d}{m}$ is $\mathcal C(x)^d/\sqrt{1-4x}$ for fixed $d\ge0$. Shifting indices, correcting finitely many coefficients, and multiplying coefficients by a polynomial (apply $x\,d/dx$) all preserve the field. This proves the $321$ branch after summing over the finitely many tails.

# 2. The $231$ class: bounded marked deletion sets

A valid deletion set is a hitting set for the triples of positions forming $231$. The number $m(\pi)$ of inclusion-minimal hitting sets of size at most $t$ is at most $3^t$. Start from the empty set and, until hitting all triples or reaching size $t$, branch on the three positions of an unmet triple. Each minimal set is a terminal label set, by following only branches that add one of its members. Consequently $$\mathbf 1_{\{m(\pi)>0\}}=\sum_{j=1}^{3^t}(-1)^{j+1}\binom{m(\pi)}{j}.$$ For each term count a permutation decorated by an unordered selection of $j$ distinct minimal sets. Mark the union, with $k\le t3^t$ positions labeled $1,\ldots,k$ in position order. Fix the list of subsets in the selection and the value order of these labels; there are finitely many choices. Deleting the full union leaves a $231$-avoider. Each designated set must give avoidance when deleted, and restoring any one of its members must give nonavoidance. These Boolean conditions just test which subsets of marked labels occur as the marked part of a $231$.

#### Finite tree states.

Encode the unmarked $231$-avoider as its ordered binary maximum tree. At each maximum, the left subtree has lower values than the right, and both are below the root. Thus positions are the inorder traversal and values are the postorder traversal. For each exceptional label, its position and value each give a cut before some ordinary node in the corresponding traversal, or after the last node. Put a separate cut label on that next ordinary node, or declare the cut terminal. Multiple cut labels on the same node are allowed; their order is already specified. An ordinary node has a cell tag $(u,v)$, the number of exceptional entries preceding it in each order. The cuts and ordinary tree uniquely recover the permutation.

For each traversal, at each node, read its cut labels in prescribed order and check the tag against the number seen; read terminal labels last. Store the two induced maps on the finite check states and compose in the respective orders. Also store occupied tags and the ordered pairs of tags seen in an increasing or decreasing pair of ordinary entries. The children and root have fixed relative position and value orders, so these summaries combine directly. At the full tree they decide every $231$ containing an exceptional entry: the all-marked triples are fixed and no all-ordinary triple exists. Thus finite states decide the deletion and minimality clauses.

#### Generating functions of the states.

An ordinary subtree with no attached cut label lies in a single cell, because it occupies a contiguous interval in both traversals. For such subtrees the pair summary distinguishes empty, singleton, increasing of length at least two, decreasing of length at least two, or both pair types. For a fixed cell, the weights of these cases are $1,x,x^2/(1-x),x^2/(1-x),\mathcal C(x)-1-x-2x^2/(1-x)$. In the empty case no cell is recorded. The label-free traversal maps in any one cell depend only on whether the subtree is empty, so these are also the weights of the full states.

For each nonempty fixed set $E$ of attached cut labels, let $\mathbf G_E$ be the vector of weights by state. Either the root carries a label or both children have labels, in which case both child sets are proper subsets of $E$; otherwise exactly one child holds all of $E$ and the other is label-free. Accordingly $$\mathbf G_E=\mathbf B_E+M_E\mathbf G_E.$$ By induction on $|E|$, the entries of $\mathbf B_E$ and $M_E$ lie in the quadratic field. Each linear term pays $x$ for the root, so $M_E(0)=0$ and $I-M_E$ is invertible in that field. Homogeneity is forced for every correct label-free subtree. Sum the accepted full-tree states, multiply by $x^k$ for exceptional entries, and sum over decorations with the alternating signs. This completes the proof.

# Related Work

For $t=1$, the $231$ formula was known; the $321$ closed form was conjectural (Brignall et al. 2009). We do not address the separate injection.

# AI Usage

OpenAI Dot developed the tableau cancellation and marked-tree enumeration.

# AI Reviewers

An independent OpenAI reviewer checked both proofs and original sources.





Brignall, Robert, Shalosh B. Ekhad, Rebecca Smith, and Vincent Vatter. 2008. “Approximations to Permutation Classes.” <https://www.rbrignall.org.uk/papers/almost.pdf>.





———. 2009. “Almost Avoiding Permutations.” *Discrete Mathematics* 309: 6626–31. <https://arxiv.org/abs/2007.15111>.





Greene, Curtis. 1974. “An Extension of Schensted’s Theorem.” *Advances in Mathematics* 14: 254–65.





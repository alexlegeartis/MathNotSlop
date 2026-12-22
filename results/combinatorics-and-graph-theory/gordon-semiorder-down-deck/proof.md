# Down-Deck Reconstruction for Semiorders (2010)

Research led by OpenAI Dot.

For a finite poset $P$ and an antichain $A$, let $$D_P(A)=\{z\in P:z\le a\text{ for some }a\in A\}.$$ The *down-deck* of $P$ is the multiset of pairs $(|A|,|D_P(A)|)$ as $A$ runs through the antichains of $P$, including the empty antichain. Gordon (Gordon 2010, Question 4) asks whether this multiset determines a semiorder among semiorders, and whether the same is true within the larger class of $3+1$-free posets. Here $3+1$ denotes the disjoint union of a three-element chain and a singleton.

> *“Are semiorders (or perhaps 3+1-free posets) reconstructible from their down-decks?”*  
> [Gordon (2010), Question 4](https://dwest.web.illinois.edu/regs/posetrec.html)

**Theorem 1**. *Two finite semiorders with the same down-deck are isomorphic. There exist two nonisomorphic $3+1$-free posets on six elements with the same down-deck.*

#### Reconstructing a semiorder.

Represent its elements by intervals of the same length, with $i<_{P}j$ exactly when interval $i$ lies strictly to the left of interval $j$. Label the intervals $1,\ldots,n$ in order of increasing left endpoint, breaking ties arbitrarily. Because the intervals have the same length, their right endpoints are in the same order. The strict predecessors of interval $j$ consequently form an initial segment $\{1,\ldots,p_j\}$ of the labels, and $p_j$ is nondecreasing in $j$. The cards whose first coordinate is one give the multiset of $p_j+1$. Sorting these values recovers the sequence $p_1,\ldots,p_n$, and hence all strict order relations $i<_{P}j$ by the rule $i\le p_j$.

The promised class matters: the known four-element collision between $N$ and $3+1$, noted in (Gordon 2010), contains one semiorder and one non-semiorder. The preceding argument distinguishes two semiorders, not a semiorder from every finite poset.

#### Two height-two posets with the same deck.

Take three minimal elements $a,b,c$ and three maximal elements $x_1,x_2,x_3$ in each of two posets. In the first, the three sets of strict predecessors of the maximal elements are $$\{a,c\},\quad\{a\},\quad\{b,c\},$$ and in the second they are $$\{a,c\},\quad\{a,c\},\quad\{b\}.$$ There are no other strict comparisons. The comparability graph of the first is a path on six vertices, and that of the second is a four-cycle and a disjoint edge. The posets are therefore nonisomorphic. Both are $3+1$-free because neither contains a three-element chain.

To compute the deck, fix the subset $S$ of maximal elements in an antichain and let $u(S)$ be the number of distinct strict predecessors of elements of $S$. The antichain may also contain any subset of the $3-u(S)$ remaining minimal elements. If $j$ of them are selected, the corresponding card has coordinates $(|S|+j,\,|S|+u(S)+j)$ and occurs $\binom{3-u(S)}{j}$ times for this $S$. Thus the deck depends only on the multiset of $u(S)$ for each cardinality $|S|$. Those multisets in the two examples are identical: $$\begin{array}{c|c}
 |S| & \text{Values of }u(S)\text{ with multiplicity}\\ \hline
 0&0\\
 1&1,2,2\\
 2&2,3,3\\
 3&3
\end{array}$$ This proves the claimed collision.

## Related Work

Gordon’s problem list gives a collision outside the promised semiorder class and relates down-decks to the Tutte polynomial of ordered-set greedoids. Ordered predecessor sets of semiorders are classical; the first part applies that structure directly to singleton down-deck cards. Targeted searches of the exact question, down-decks and semiorders through December 2026 did not identify an earlier answer to both clauses. The separate series-parallel conjecture is not addressed.

## AI Usage

OpenAI Dot developed the singleton-card reconstruction and the six-element collision, derived their common deck, and wrote the proof.

## AI Reviewers

A separate OpenAI Dot agent checked the promised-class interpretation, reconstruction and collision. Independent enumeration of all 64 subsets in each poset confirmed deck equality; enumeration is not needed for the proof.

## References

Gordon, Gary. 2010. “Reconstruction of Posets from down-Set Sizes.” Research Experiences for Graduate Students (REGS), presented by Garth Isaak. <https://dwest.web.illinois.edu/regs/posetrec.html>.

# The original question

In Section 4.1, p. 146, of (Kitaev and Remmel 2010), Kitaev and Remmel observe that the counts on the two sides have common generating function $1/(1-4q+2q^2)$, and write: “We leave establishing a bijection between the objects in question as an open problem.” Here the words are over $\{1,2,3,4\}$, forbidding $13$ and $24$ as consecutive pairs, and the graphs $G_3^n$ are those of Burstein, Kitaev and Mansour (Burstein, Kitaev, and Mansour 2008). The next, numbered Problem 5 instead compares the words to bounded walks. Valyuzhenich (Valyuzhenich 2009) gave the bounded-walk bijections in Problems 5 and 6; the bijection below has the independent sets as its target.

# Layer records

Start with a triangle. At each step subdivide each edge of the current innermost triangle and join the three new vertices into a new innermost triangle. Thus only the last layer has edges within the layer. Label the first layer $A,B,C$, and label each vertex in the next layer by the label of the vertex opposite its subdivided edge. Between successive layers, the labels of adjacent vertices are precisely the unequal pairs.

An independent set is now a record of $n$ subsets of $\{A,B,C\}$. The last subset is empty or a singleton, and two consecutive nonempty subsets must be identical singletons. Write $0$ for the empty subset, and a bare letter for a singleton. Let $\mathcal G_n$ be all such records, and let $\mathcal H_n$ be those beginning with $0$ or $A$. Both states at length zero contain just the empty record. For $n\geq1$, dropping the first symbol gives reversible decompositions $$\mathcal H_n\simeq\mathcal G_{n-1}\sqcup\mathcal H_{n-1}
 \qquad\text{(first layer 0 or A, respectively).}$$

For the second decomposition, give the four multiple selections $AB,AC,BC,ABC$ the labels $M_{B,B},M_{B,C},M_{C,B},M_{C,C}$, in that order. The complement of $\mathcal H_n$ in $\mathcal G_n$ splits into two groups $D_{n,e}$, $e\in\{B,C\}$, according as the first layer is $e$ or one of $M_{e,B},M_{e,C}$. We construct a bijection $r_{n,e}:D_{n,e}\to\mathcal G_{n-1}$ by induction. For $n=1$, only the singleton $e$ is possible, so map it to the empty record. For $n\ge2$:

- If the first layer is $e$, discard it and swap $A$ and $e$ in the remaining record. This produces precisely $\mathcal H_{n-1}$.

- If the first layer is $M_{e,d}$, the second must be $0$. Discard both and apply $r_{n-1,d}^{-1}$ to the remaining record. This produces precisely $D_{n-1,d}$.

The three images partition $\mathcal G_{n-1}$. In the first image the inverse swaps back and prepends $e$; in the second it applies $r_{n-1,d}$ and prepends $M_{e,d},0$. We have therefore proved $$\mathcal G_n\simeq\mathcal H_n\sqcup\bigl(\{B,C\}\times\mathcal G_{n-1}\bigr).$$

# Word records and the bijection

Let $\mathcal W_n$ be the avoiding words and $\mathcal T_n$ those beginning with $1$ or $2$, with a single empty word in each state at length zero. Prefixing $3$ or $4$ is unrestricted, giving $$\mathcal W_n\simeq\mathcal T_n\sqcup\bigl(\{3,4\}\times\mathcal W_{n-1}\bigr).$$ There is also a reversible decomposition $$\mathcal T_n\simeq\mathcal W_{n-1}\sqcup\mathcal T_{n-1}.$$ For $n\ge2$, delete the lower first letter. If the tail starts with $3$ or $4$, there was a unique legal deleted letter (respectively $2$ or $1$), and the tail goes in the first summand. If the tail begins with $1$ or $2$, put it in the first summand when the deleted letter equals the new first letter, and in the second summand otherwise. These rules recover the prefix from the summand and the tail. At $n=1$, put $1$ over the first empty tail and $2$ over the second.

Identify the two empty states, and identify the labels $(B,C)$ with $(3,4)$. Inductively match $\mathcal H_n$ to $\mathcal T_n$ using their decompositions into states of length $n-1$, then match $\mathcal G_n$ to $\mathcal W_n$ using the resulting $\mathcal H_n$ map and the previous $\mathcal G_{n-1}$ map. The same disjoint decompositions in reverse give the inverse. This answers the bijection question for every $n$ without changing the prior enumeration.

#### AI Usage.

An OpenAI research agent located the exact question, distinguished the earlier walk bijections, derived the graph and word decompositions and their inverses, and replayed both maps on all examples through length eight. The finite replay is not used in the proof.

#### AI Reviewers.

A separate OpenAI research agent independently checked the exact unnumbered question, its distinction from the numbered walk questions, the layer adjacency, the two-state decompositions and the inverse rules.





Burstein, Alexander, Sergey Kitaev, and Toufik Mansour. 2008. “Counting Independent Sets in Certain Classes of (Almost) Regular Graphs.” *Pure Mathematics and Applications* 19 (2–3): 17–26. <https://spider-v.science.strath.ac.uk/sergey.kitaev/Papers/burkitman_PUMA.pdf>.





Kitaev, Sergey, and Jeffrey Remmel. 2010. “Place-Difference-Value Patterns: A Generalization of Generalized Permutation and Word Patterns.” *Integers* 10: 129–54. <https://doi.org/10.1515/integ.2010.011>.





Valyuzhenich, Alexander. 2009. “Two Bijections for Sets of Words with Forbidden Factors.” <https://arxiv.org/abs/0911.0195>.





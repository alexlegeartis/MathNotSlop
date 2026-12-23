# Original question

Hull, Morales, Nash and Ter-Saakov (Hull et al. 2022a) study valid mountain-valley assignments for a single flat-foldable vertex. In the equal-sector pattern $A_{2n}$, validity is exactly the condition that the two sign counts differ by two (Hull et al. 2022a, sec. 2). A face flip changes its two bounding signs and is allowed if the resulting assignment is valid.

> “What is the computational complexity of finding a shortest path between two vertices $\mu$ and $\nu$ in $\mathrm{OFG}(A_{2n})$?” *[Hull et al., Open Problem 2, p. 515](https://jgaa.info/index.php/jgaa/article/download/paper605/2349/2156#page=13)*

# Exact distance and shortest sequence



**Theorem 1**. *Put $N=2n$. Let $\delta_i=1$ if assignments $\mu,\nu$ differ at crease $i$, and zero otherwise. Index creases and faces cyclically, with face $i$ between creases $i$ and $i+1$. The system $$f_{i-1}+f_i=\delta_i\quad\text{over }\mathbb F_2$$ has two complementary solutions. Writing $|f|$ for the number of ones, $$d(\mu,\nu)=\min\{|f|,N-|f|\}.$$ A shortest sequence can be output in $O(n)$ word time and $O(n)$ space. The worst-case time is optimal for explicit input and output.*





*Proof.* The number of mountain signs is $n+1$ or $n-1$, so $\sum_i\delta_i=0$ in $\mathbb F_2$. Choose one bit and propagate along the cycle. This gives exactly the two solutions. For any path its vector of face multiplicities modulo two solves the system, so its length is at least the displayed minimum.

Choose either support. Maintain a current valid assignment and a set $E$ of pending faces whose unordered flips would produce $\nu$. A face is illegal precisely when both its signs are minority signs: a mixed pair preserves the sign excess, and toggling a majority pair reverses it. If $E$ is nonempty and every pending face is illegal, all incident creases have the minority sign. Then $E$ is not the whole cycle and is a disjoint union of nonempty runs. The creases changed by the pending flips are exactly the run endpoints, at least two in total. Every such crease becomes a majority sign and none changes in the reverse direction. Thus the resulting absolute excess would be at least six, contradicting validity of $\nu$. In the two-crease case the two face labels have the same endpoints; the only nonempty proper sets are single-face runs and the same argument applies. Thus a legal flip always exists. Perform it, delete that face, and repeat; the endpoint relation is preserved because bit toggles commute.

To implement this in linear time, scan the differences, propagate one parity solution, and take the lighter support. Initialize three indexed mutable doubly linked lists of pending faces, by their *actual* sign pair: MM, mixed, and VV. Take a face from the mixed list or the current majority-pair list. Remove it, flip its two signs, update the total, and adjust the entries of at most two other pending faces, those with a boundary sign changed. A switch of majority just changes which list is consulted. All updates cost constant word operations per flip; initialization and the scan are linear. For $\nu=-\mu$, the parity vectors alternate, so the output has $n$ face labels, proving a worst-case $\Omega(n)$ bound. ◻



Even if only the distance is requested, there is a linear worst-case input-probe lower bound. On the input $\nu=\mu$, fewer than $n-1$ probes of $\nu$ leave at least one sign of each type unread. Swapping these two signs gives a different valid assignment indistinguishable by those probes.

# Related Work

The original paper’s FEA-Halves uses the smaller of the two complementary face sets and orders it by a search for a flippable member (Hull et al. 2022a, sec. 4, Lemma 4 and Algorithm 2). Coupled with the parity lower bound, it already gives a shortest path; the published running time is quadratic. Our contribution is linear-time implementation and a direct proof of legality, not primacy for the underlying scheduling idea. The March 2022 preprint (Hull et al. 2022b) has FEA-Halves but its numbered Open Problem 2 is a different question about partitions. The [MathILy bibliography](https://mathily.org/mathilyest/past.html) lists a related manuscript on connectivity for flat-foldable vertices. Targeted searches of later results up to December 2026, including origami reconfiguration work and public open-problem indexes, found no exact prior linear implementation of this equal-sector shortest-path result. No firstness claim is made. Neither other angle patterns, nor layer orderings or rigid folding motions, are addressed here.

# AI Usage

OpenAI Dot developed the parity lower bound, pending-run proof, and three-list implementation, inspected the primary sources, and checked the distance formula against exhaustive finite examples in JavaScript. The computation is not used in the proof.

# AI Reviewers

An independent OpenAI reviewer checked the exact published question, the earlier FEA-Halves algorithm and its stated time bound, the parity lower bound, the legality argument, and the time and output analysis.



9 T. Hull, M. Morales, S. Nash and N. Ter-Saakov, *Maximal origami flip graphs of flat-foldable vertices: properties and algorithms*, J. Graph Algorithms Appl. 26 (2022), 503–517, [doi:10.7155/jgaa.00605](https://doi.org/10.7155/jgaa.00605). T. Hull, M. Morales, S. Nash and N. Ter-Saakov, [arXiv:2203.14173v1](https://arxiv.org/abs/2203.14173v1), 2022.







Hull, Thomas, Manuel Morales, Sarah Nash, and Natalya Ter-Saakov. 2022a. “Maximal Origami Flip Graphs of Flat-Foldable Vertices: Properties and Algorithms.” *Journal of Graph Algorithms and Applications* 26 (4): 503–17. <https://doi.org/10.7155/jgaa.00605>.





———. 2022b. “Maximal Origami Flip Graphs of Flat-Foldable Vertices: Properties and Algorithms.” arXiv:2203.14173v1. <https://arxiv.org/abs/2203.14173v1>.





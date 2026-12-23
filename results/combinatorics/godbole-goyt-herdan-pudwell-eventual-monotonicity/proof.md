# Original question

Godbole, Goyt, Herdan and Pudwell (Godbole et al. 2014, Conjecture 2) ask whether, for fixed $k$ and sufficiently large $n$, $$\operatorname{op}_{n,k+1}(\rho)>\operatorname{op}_{n,k}(\rho)>
 \cdots>\operatorname{op}_{n,|\rho|}(\rho).$$ Here $\operatorname{op}_{n,k}(\rho)$ counts ordered partitions of $[n]$ into $k$ nonempty blocks which avoid $\rho$: no sequence of elements drawn from increasing distinct blocks has order type $\rho$. This is Conjecture 2 of the 2012 preprint (Section 6, p. 14) and its 2013 revision (Section 7, p. 15).



**Theorem 1**. *For every fixed permutation pattern $\rho$ of length $d\ge2$ and every $k\ge d-1$, there is $c(\rho,k)>0$ such that, for all sufficiently large $n$, $$\operatorname{op}_{n,k+1}(\rho)
 \ \ge\ c(\rho,k)n\,\operatorname{op}_{n,k}(\rho).$$*



For fixed $k$, only finitely many patterns of length at most $k+1$ enter the original comparisons, so the eventual threshold can be uniform over them. If $k<d-1$, both counts are unrestricted ordered-partition counts, asymptotic to $k^n$ and $(k+1)^n$, respectively. A literal length-one pattern has no nonempty avoiders, so the strict comparison necessarily excludes this degenerate case.

# Splitting the largest letter

Associate to an ordered partition the word whose $i$-th symbol is the index of the block containing label $i$. This bijects partitions with words using every letter of $[k]$. If $d$ elements from distinct blocks have order type $\rho$ in block order, their block indices in increasing label order have order type $q=\rho^{-1}$, and conversely. This is the ordered-partition/word correspondence in (Kasraoui 2014, (1.3)). Write $\mathcal W_{n,k}(q)$ for these onto $q$-avoiding words and $A_{n,k}(q)=|\mathcal W_{n,k}(q)|$. Reversing words exchanges $q$ and its reversal without changing either alphabet’s count. Choose the orientation in which $d-1$ occurs before $d$ in $q$.

For $w\in\mathcal W_{n,k}(q)$, let $N_k(w)$ be the number of copies of its largest letter. For each $1\le j<N_k(w)$, replace the first $j$ copies of $k$ by $k+1$. This uses every letter of $[k+1]$. If an occurrence of $q$ uses at most one of $k,k+1$, collapsing $k+1$ back to $k$ gives the same order type in the old word. If it uses both, they are the second-largest and largest letters of the occurrence, yet the largest comes before the second-largest, impossible by the orientation. The output therefore avoids $q$. Collapsing recovers $w$, and the number of new letters recovers $j$, so $$\label{eq:split}
 A_{n,k+1}(q)\ge
 \sum_{w\in\mathcal W_{n,k}(q)}(N_k(w)-1).$$

# The largest letter occurs often

Set $\ell=d-1\ge1$. For each $d$-subset $T\subseteq[k]$, there is one concrete word on $T$ with order type $q$. Track the length of its longest prefix obtained as a subsequence so far. The vector of these lengths is a finite deterministic state, with coordinates nondecreasing. Reject as soon as a complete pattern has been tracked. When $k=d-1$ the vector is empty and there is just one state. This is an explicit version of the subsequence automaton method in (Brändén and Mansour 2005).

A non-rejected state has at most $\ell$ self-loop letters: if $d$ distinct letters were self-loops, reading them in the concrete order $q$ would both fix the state and complete a forbidden pattern. At the initial state, if $q_1=a$, the letters changing the state are precisely $a,\ldots,k-d+a$, with an empty interval when $k=d-1$. This is the range permitting $a-1$ smaller and $d-a$ larger distinct letters. Thus the initial state has $\ell$ self-loop letters, including $k$ because $a<d$.

Remove the self-loop steps from a word’s path and record the remaining moves with their letter labels. There are finitely many such labeled paths, because each move increases at least one tracked coordinate. Between the strict moves, including before the first and after the last, arbitrary words on the corresponding self-loop alphabets are allowed. The labeled path describes some onto word exactly when its move labels together with the union of loop alphabets cover $[k]$. Sufficiency follows by inserting a fixed finite prefix in each chosen loop segment to supply any absent letters. At least one such path exists: one of the ascending and descending words using each letter once avoids $q$.

Let $e\ge1$ be the maximum number of $\ell$-letter loop segments on an onto-capable path. Every path starts with such a segment. A path with $s\le e$ full segments contributes at most $O(n^{s-1}\ell^n)$ words. Indeed the full segments distribute the residual length among $s$ parts; each shorter alphabet of size $b<\ell$ contributes the summable relative factors $(b/\ell)^j$ over its possible lengths $j$, with an empty alphabet permitting length zero only. The finite path sum is $A_{n,k}(q)=O(n^{e-1}\ell^n)$.

Conversely, fix a path attaining $e$, force the finitely many letters needed to be onto, and put all the remaining $n-O(1)$ letters in the full segments. There are $\Omega(n^{e-1})$ distributions of those letters in which the initial segment receives at least $n/(2e)$; subtract $\lceil n/(2e)\rceil$ from its allotted length to count the distributions. For each of them there are $\ell^{n-O(1)}$ choices of free letters. A fixed positive fraction have at least $n/(4e\ell)$ copies of $k$ in the initial segment: this follows from a binomial estimate on the uniformly chosen initial free letters, and is immediate when $\ell=1$. Different choices give distinct words, since the state path and its loop segments are recovered from the word. Hence $\Omega(n^{e-1}\ell^n)$ onto words have at least a constant times $n$ copies of $k$. Comparing with the upper bound, they constitute a positive fraction of all onto avoiding words. Substitution in <a href="#eq:split" data-reference-type="eqref" data-reference="eq:split">[eq:split]</a> proves the theorem.

# Related work and scope

Kasraoui (Kasraoui 2014, Conjecture 2.5 and Theorem 2.7) restated the conjecture and proved it for increasing patterns and certain patterns with the same avoidance counts. Brändén and Mansour (Brändén and Mansour 2005, Theorem 3.2) gave the general fixed-alphabet word asymptotics by automaton paths. Here the new comparison is the injective splitting of the largest letter, together with a loop count that enforces the onto condition. The theorem concerns fixed $k$ as $n\to\infty$, not monotonicity over all block counts at fixed $n$.

# AI Usage

OpenAI Dot developed the order-safe splitting injection and the onto path estimate, checked the exact original wording and prior results, and wrote the proof.

# AI Reviewers

A separate OpenAI reviewer checked the inverse pattern correspondence, injection, initial loop alphabet, onto path count, and original quantifiers.





Brändén, Petter, and Toufik Mansour. 2005. “Finite Automata and Pattern Avoidance in Words.” *Journal of Combinatorial Theory, Series A* 110 (1): 127–45. <https://doi.org/10.1016/j.jcta.2004.10.007>.





Godbole, Anant, Adam Goyt, Jennifer Herdan, and Lara Pudwell. 2014. “Pattern Avoidance in Ordered Set Partitions.” *Annals of Combinatorics* 18 (3): 429–45. <https://doi.org/10.1007/s00026-014-0232-y>.





Kasraoui, Anisse. 2014. “Pattern Avoidance in Ordered Set Partitions and Words.” *Advances in Applied Mathematics* 61: 85–101. <https://doi.org/10.1016/j.aam.2014.08.004>.





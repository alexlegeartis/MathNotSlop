#### Original question.

Deb and Sokal (Deb and Sokal 2024, sec. 5.4, Open Problem 5.6), first posed in 2023 and published on p. 1040 in 2024, ask in part (a) for a natural intermediate class $\mathfrak S_{2n}^{\mathrm{ca}}\subseteq\mathcal C_n\subseteq\mathfrak S_{2n}$ of size $E_{2n+1}$, where $E_j$ is the Euler zigzag number. Part (b) asks for statistics on this class yielding a nice S-fraction extending the tangent coefficients $h(h+1)$, preferably specializing to their cycle-alternating continued fractions. Part (a) is already given by Deutsch–Elizalde (Deutsch and Elizalde 2011, Propositions 2.1–2.3): a cycle-up-down permutation is one whose cycles, written from their least entries, are up-down words. Here an up-down word has comparisons $,<,\ldots$. The subset with all cycles even is precisely $\mathfrak S_{2n}^{\mathrm{ca}}$, and the entire class on $[2n]$ has size $E_{2n+1}$. We take $\mathcal C_n$ to be this established class.



**Theorem 1**. *There are statistics on $\mathcal C_n$ with weights $X,A_i,B_{r,s},Y_{r,s}$, defined below, whose generating polynomial $F_n$ satisfies $$\sum_{n\ge0}F_nt^n=
  \frac{1}{1-\frac{\alpha_1t}{1-\frac{\alpha_2t}{1-\cdots}}},
  \qquad
  \alpha_h=A_{h-1}\sum_{r+s=h-1}B_{r,s}(h-1+X+Y_{r,s}).$$ The summands use nonnegative $r,s$. At all weights $1$, one has $\alpha_h=h(h+1)$; at $Y_{r,s}=0$ for all $r,s$, this is exactly Deb–Sokal’s second master fraction.*



#### From odd cycles to marked even cycles.

We use two label-preserving maps from Deutsch–Elizalde (Deutsch and Elizalde 2011, sec. 2.2). For an even up-down word, cut before each left-to-right minimum and close each block as a cycle. Cut positions are odd, so every block has even length and starts at its least label. To invert, write the cycles from their minima in decreasing order of these minima and concatenate; each join is a descent.

For any up-down word, take the prefix through its least letter (at an odd position), reverse it, and close it as a cycle. If a suffix remains, reverse the order of its alphabet within its own label set and recurse; the suffix starts with a descent before this reversal of values. This makes a cycle-up-down permutation with only odd cycles. To invert, take the cycle containing the least remaining label, write it from that label and reverse it. Then decode the other cycles recursively, reverse the order of their label set, and concatenate. The join is an ascent from the least label, followed by a descent if there are enough suffix letters.

For $\tau\in\mathcal C_n$, keep its even cycles and color them blue. The odd cycles use an even number of labels. On these labels, use the inverse of the odd-cycle map followed by the even-word map, and color the resulting even cycles red. This is a bijection from $\mathcal C_n$ to cycle-alternating permutations $\sigma$ with independently blue or red cycles. The inverse works by the opposite two maps on the red labels, and is the identity when all cycles are blue. Thus the red cycles are not the actual odd cycles of $\tau$.

#### A weighted scan.

Scan $\sigma$ in order of increasing labels, considering the directed graph induced by the labels seen. Its components are closed cycles or open paths, including isolated vertices. A valley opens one path. A peak chooses a path end for its predecessor and a path start for its successor; it either joins two paths or closes their common path. A singleton path can close into a 2-cycle. Thus the successive path counts form a Dyck path, with a rise at each valley and a fall at each peak. Conversely its step choices and the two selected endpoints at each peak reconstruct $\sigma$. A color is chosen exactly when a cycle closes.

Attach $A_i$ to a valley with $i$ open paths before it. If a peak sees $h$ paths and its chosen start has $r$ bigger and $s$ smaller starts, attach $B_{r,s}$. At a blue or red closure, attach also $X$ or $Y_{r,s}$, respectively. These rules define weights directly from the decoded $\sigma$ and its colors. For each of the $h$ start ranks, there are $h-1$ ends on other paths, and its own end can close in either color. The total weighted factor at the peak is therefore $\sum_{r+s=h-1}B_{r,s}(h-1+X+Y_{r,s})$. For any fixed sequence of step types, backward induction gives the product of these factors and the $A_i$: the total of all completions depends only on the remaining step types and current height, not on the identities of the open paths. Combining the rise and fall factors at each height gives the stated $\alpha_h$. First return at height $j$ gives the familiar excursion recursion $G_j=(1-\alpha_{j+1}tG_{j+1})^{-1}$, equivalently the S-fraction (Flajolet 1980). Everything is formal in $t$, and every coefficient sees only finitely many levels.

#### Exact specialization.

At a peak $k$, every other open start belongs to the lower arc of a future peak. An open start above the chosen start $\sigma(k)$ contributes a lower crossing; an open start below it contributes a lower nesting. Hence $(r,s)$ is exactly the lower crossing/nesting pair in (Deb and Sokal 2024, Eq. (5.8)). At a valley $i$, each old open end corresponds to an upper arc starting before $i$ and ending after $i$. It crosses or nests the upper arc starting at $i$, and all such crossings and nestings arise this way. Thus the index of $A$ is their sum, as in the same equation. Setting all $Y_{r,s}=0$ forbids all red cycles, and $X$ is now the actual cycle marker. The coefficients become $$(X+h-1)A_{h-1}\sum_{r+s=h-1}B_{r,s},$$ exactly (Deb and Sokal 2024, Eqs. (5.8)–(5.10)), including their Theorems 5.1–5.2 as specializations. No claim concerns the different first master fraction.

#### Related work.

Deutsch–Elizalde already proved the unweighted model and studied parity-of-cycle enumerators. Their Section 5 recovers the classical secant fraction for the even-cycle subfamily. The Dyck path method and unweighted tangent fraction are classical (Flajolet 1980), and the second master for cycle-alternating permutations is due to Sokal–Zeng (Sokal and Zeng 2022, Theorem 2.23). The new point is a rank-dependent statistic for closure in the encoded odd-cycle part while still recovering that master fraction by setting its weights to zero.

# AI Usage

OpenAI produced the proof by connecting the established even- and odd-cycle maps to an endpoint scan, then introducing an independent weight for each rank of a red cycle closure. It checked the specialization against the original crossing and nesting conventions.

# AI Reviewers

A separate OpenAI reviewer checked the exact original wording and master formulas, the reversible color encoding, and the local weighted endpoint count.





Deb, Bishal, and Alan D. Sokal. 2024. “Continued Fractions for Cycle-Alternating Permutations.” *The Ramanujan Journal* 65: 1013–60. <https://doi.org/10.1007/s11139-024-00905-7>.





Deutsch, Emeric, and Sergi Elizalde. 2011. “Cycle-up-down Permutations.” *Australasian Journal of Combinatorics* 50: 187–99. <https://ajc.maths.uq.edu.au/pdf/50/ajc_v50_p187.pdf>.





Flajolet, Philippe. 1980. “Combinatorial Aspects of Continued Fractions.” *Discrete Mathematics* 32: 125–61. <https://doi.org/10.1016/0012-365X(80)90050-3>.





Sokal, Alan D., and Jiang Zeng. 2022. “Some Multivariate Master Polynomials for Permutations, Set Partitions, and Perfect Matchings, and Their Continued Fractions.” *Advances in Applied Mathematics* 138: 102341. <https://doi.org/10.1016/j.aam.2022.102341>.





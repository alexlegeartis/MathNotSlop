# Question and answer

For a block of distinct numbers its *standardization* replaces each entry by its rank within the block. The consecutive pattern poset $\mathcal P$ orders nonempty permutations by containment in a standardized consecutive block. We write $\sigma\preceq\tau$ for this order. Elizalde and McNamara (Elizalde and McNamara 2018, Problem 5.8) asked:

> Characterize those intervals $[\sigma,\tau]$ in $\mathcal P$ that are lattices.

They preferred simple conditions on the two endpoint permutations.



**Theorem 1**. *Let $\sigma\preceq\tau$ and $s=|\sigma|$. Then $[\sigma,\tau]$ is a lattice if and only if, for every length-$s+1$ pattern $p$ containing $\sigma$, the starting positions of $p$ in $\tau$ are consecutive. The empty set and singletons satisfy this condition.*



In particular, one may scan the length-$s+1$ blocks of $\tau$, keep those with standardized prefix or suffix equal to $\sigma$, and check that each standardization is confined to a single run of starting positions. If $\sigma=1$, this says exactly that the signs of successive comparisons in $\tau$ change at most once.

# A local obstruction

We first use an elementary fact about any finite poset with a bottom and a top: it is a lattice if and only if every two distinct lower covers of any element have a meet. To see the reverse implication, induct over tops $t$ to show that every pair $x,y\leq t$ has a meet. If one is $t$, the claim is immediate. If they lie below a common lower cover of $t$, use induction there. Otherwise take distinct lower covers $a,b$ of $t$ with $x\leq a$ and $y\leq b$. Let $m=a\wedge b$. By induction $x\wedge m$ exists below $a$, and then $(x\wedge m)\wedge y$ exists below $b$. This is $x\wedge y$ because every common lower bound of $x,y$ is below $m$. Finally the meet of the nonempty set of common upper bounds of any two elements is their join.

Fix a pattern $\rho$ in $[\sigma,\tau]$. Its only possible lower covers are the standardized prefix and suffix of length $|\rho|-1$. If these are distinct and both contain $\sigma$, call them $a,b$. Let $i$ be the standardized block obtained by deleting both ends of $\rho$, and $x$ its longest proper standardized bifix (a pattern occurring as both a prefix and a suffix). A common lower pattern of $a,b$ either occurs in $i$, or has to occur at both ends of $\rho$ and is therefore a prefix of $x$. Conversely, every pattern below $i$ or $x$ is below both $a,b$. Also $|x|\leq |i|$, as $a\ne b$. Consequently $a,b$ lack a meet in $[\sigma,\tau]$ exactly when $$\sigma\preceq i,\qquad \sigma\preceq x,\qquad x\npreceq i.$$ Only $|\rho|\geq3$ can have two distinct lower covers in the nonempty-permutation poset. In the obstruction, $x\ne\sigma$: otherwise $x=\sigma\preceq i$.

Equivalently, the interval fails to be a lattice if and only if some strict superpattern $p\succ\sigma$ has a gap between consecutive starting positions in $\tau$. Indeed, for an obstructing $\rho$, choose one occurrence of $\rho$ in $\tau$; its two end occurrences of $x$ have a gap of at least two, with no $x$ inside its interior. Conversely take consecutive starts $u<v$ of such a $p$, with $v-u\geq2$. The standardized block $\rho$ from $u$ to $v+|p|-1$ has $p$ at both ends and not in its interior. In particular, $\rho$ is not monotone: every block of length $|p|$ of a monotone block has the same standardization. Thus its two lower covers are distinct (equality of the length-$(|\rho|-1)$ prefix and suffix would make all its successive comparison signs equal). The longest bifix $x$ contains $p$, so $x$ cannot occur in $i$. To see that $\sigma\preceq i$, fix any occurrence of $\sigma$ in $p$. If it does not start at the first position of $p$, it survives in the first copy. Otherwise it survives in the second copy, as $|\sigma|<|p|$ and it thus ends before the last position. All three conditions hold, proving the equivalence.

# Only one extra entry is needed

Suppose every length-$s+1$ pattern containing $\sigma$ has a consecutive set of starting positions. We show no larger $p\succ\sigma$ can have a gap.

If $p$ is monotone, its occurrences within any maximal monotone run in the same direction have consecutive starts. A gap therefore needs two different runs of this direction, each of length at least $|p|$. Both runs also contain the monotone length-$s+1$ pattern of that direction, which contains $\sigma$. Its occurrence starts in the different runs cannot be consecutive across the intervening opposite comparison. This contradicts the hypothesis.

If $p$ is nonmonotone and $s\geq2$, first find a nonmonotone length-$s+1$ block of $p$ containing $\sigma$. For nonmonotone $\sigma$, extend any of its occurrences by one entry. For monotone $\sigma$, take a maximal monotone run in $p$ in its direction that contains an occurrence of $\sigma$. Since $p$ is not monotone, at one end of this run there is an adjacent opposite comparison. Use the $s$ entries of the run at that end and the next entry across the opposite comparison. The standardized block $q$ so obtained has both signs and contains $\sigma$. Two occurrences of $p$ give two occurrences of this same $q$ at a fixed relative position. But adjacent starts of any pattern force all its comparison signs equal, by comparing the successive signs in the overlap. Hence a nonmonotone $q$ cannot occur twice with a consecutive set of starts. This excludes the gap.

Finally when $s=1$, the length-two hypothesis says that each of the two comparison signs occupies a single run. A nonmonotone pattern in $\tau$ must then include the unique change of sign. Its location relative to the pattern is fixed, so the pattern has at most one occurrence. All cases reduce to the previous section, and the converse follows from that section applied to length $s+1$. 0◻

# Related Work

The interior and exterior appear in earlier formulas for the Möbius function (Bernini, Ferrari, and Steingrímsson 2011; Sagan and Willenbring 2012). Elizalde and McNamara (Elizalde and McNamara 2018, secs. 2–3) use the bifix condition to study disconnected intervals, and recall that a uniquely occurring bottom gives a product of two chains. The criterion here applies without uniqueness and uses only blocks of the next length. It is not a classification for the classical, nonconsecutive pattern order.

# AI Usage

OpenAI Dot’s scheduled research lane identified the local lower-cover obstruction and proved the exact characterization via repeated patterns. During review, an independent research lane reduced the criterion to patterns of length $s+1$ and prepared the exposition.

# AI Reviewers

An independent OpenAI Dot research lane checked the full original formulation, the bounded-poset reduction, and the two directions of the occurrence-gap characterization. It also checked the final length-$s+1$ criterion on all intervals with top length at most seven by testing pairwise meets directly, independently of the proof. A second independent research lane separately verified every case of the reduction to length $s+1$, including the monotone-run argument and the bottom of length one.





Bernini, Antonio, Luca Ferrari, and Einar Steingrímsson. 2011. “The möbius Function of the Consecutive Pattern Poset.” *Electronic Journal of Combinatorics* 18 (1): P146. <https://doi.org/10.37236/633>.





Elizalde, Sergi, and Peter R. W. McNamara. 2018. “The Structure of the Consecutive Pattern Poset.” *International Mathematics Research Notices*, no. 7: 2099–2134. <https://doi.org/10.1093/imrn/rnw293>.





Sagan, Bruce E., and Robert Willenbring. 2012. “Discrete Morse Theory and the Consecutive Pattern Poset.” *Journal of Algebraic Combinatorics* 36: 501–14. <https://doi.org/10.1007/s10801-012-0347-3>.





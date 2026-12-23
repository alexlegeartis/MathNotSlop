# Original question

A family in $2^{[n]}$ is $k$-Sperner if it contains no chain of $k+1$ sets. Let $\operatorname{sat}(n,k)$ denote the least size of an inclusion-maximal $k$-Sperner family. Gerbner, Keszegh, Lemons, Palmer, Pálvölgyi and Patkós asked:

> Can one find a sequence of families showing $\operatorname{sat}(k,k)=o(2^k)$? *(Gerbner et al. 2013, sec. 4, first bullet, preprint p. 8).*

Their bullet also asks for the orders of the strong and weak diagonal saturation numbers and whether those orders coincide. We answer the displayed question, not those broader ones.



**Theorem 1**. *As $n\to\infty$, $$\operatorname{sat}(n,n)
   = O\!\left(2^n\frac{(\log n)^{3/2}}{\sqrt n}\right).$$*



# Excluding points from every maximal extension

A chain of $n+1$ sets in $2^{[n]}$ starts at $\varnothing$, ends at $[n]$ and adds exactly one ground point at each step. Partition the ground set into pairs, leaving one point unused if $n$ is odd. Choose a nonempty collection of tests, each a nonempty union of pairs. For $S\subseteq[n]$, a test is *empty* if it is disjoint from $S$ and *full* if it is contained in $S$. Define $$\begin{aligned}
 R&=\{S:S\text{ has an empty test but no full test}\},\\
 B&=\{S:S\text{ has a full test but no empty test}\}.
\end{aligned}$$ The family $R$ is a downset containing $\varnothing$, and $B$ is a disjoint upset containing $[n]$. There is no one-point step from $R$ to $B$: the added point must both destroy an empty test and create a full test. Its pair would have to be empty and half-filled before the step, respectively. If the added point is unpaired, it affects no test. Hence $R\cup B$ contains no full chain.

Call $S$ good if it has no empty or full test, and it has both a test containing exactly one point of $S$ and a test containing exactly one point outside $S$. Deleting the one present point of the first test puts $S$ in $R$; adding the one absent point of the second puts it in $B$. Here deletion cannot create a full test and addition cannot create an empty one. By taking a chain up to the predecessor in $R$, passing through $S$, and then taking a chain from the successor in $B$ to $[n]$, we obtain a full chain whose only point outside $R\cup B$ is $S$. Thus every good $S$ is excluded from *every* full-chain-free extension of $R\cup B$. A maximal extension exists by finite greedy addition and has size at most the number of sets that are not good.

# Choosing the tests

Put $m=\lfloor n/2\rfloor$, $w=2\sqrt{m\log m}$ and $s=\lfloor \sqrt{m/\log m}/10\rfloor$, for all sufficiently large $n$. One random test chooses a uniform $s$-subset of the $m$ pairs. For a uniform subset $S\subseteq[n]$, let $e,f,h$ count the empty, full and half-filled pairs. Both $e$ and $f$ have $\operatorname{Bin}(m,1/4)$ marginals, and by Hoeffding their distances from $m/4$ are both at most $w$ except with probability at most $4m^{-8}$. On this event $h\ge m/3$.

Write $u(t)=\binom{t}{s}/\binom{m}{s}$, $t_-=\lfloor m/4-w\rfloor$, $t_+=\lceil m/4+w\rceil$, and $u_\pm=u(t_\pm)$. Conditional on $S$, the probabilities of an empty and a full test are $u(e)$ and $u(f)$, both at most $u_+$. The probability that a random test contains exactly one point of $S$ is $$\frac{h\binom{e}{s-1}}{\binom m s}
   = u(e)\frac{hs}{e-s+1}\ \ge\ \frac{s u_-}{3}.$$ The formula with $f$ in place of $e$ gives the same lower bound for exactly one point outside $S$. Also $$\log\frac{u_+}{u_-}
 \le \frac{s(2w+2)}{t_--s+1}=O(1)$$ by expanding the ratio into $s$ factors. All these bounds are uniform on the stated event.

Draw $M=\lceil 9\log m/(s u_-)\rceil$ tests independently. Conditional on such a typical $S$, the chance of any empty or full test is at most $2M u_+=O(\log m/s)$. The chance of missing either of the two one-point tests is at most $2\exp(-Ms u_-/3)\le2m^{-3}$. Thus the expected fraction of sets that are not good is $O((\log m)^{3/2}/\sqrt m)$. Some deterministic choice of tests has at most this fraction. Its maximal extension gives the theorem.

#### A deterministic alternative.

The same no-step argument works when the tests are disjoint blocks of size $\ell\ge2$ rather than unions of pairs. Use $\ell=\lfloor\log_2(n/(4\log\log n))\rfloor$ and $b=\lfloor n/\ell\rfloor$ such blocks, ignoring leftover elements. For uniform $S$, the probability of not being good is at most $2b2^{-\ell}+2\exp(-b\ell 2^{-\ell})$, by disjointness and the union bound. This is $O(\log\log n/\log n)$, already enough to answer the original question by greedy extension.

# Related Work

Gerbner et al. (Gerbner et al. 2013, Theorem 2(i)) gave the diagonal bound $(15/16)2^{n-1}$. Their stronger upper bound in Theorem 2(ii) concerns the weak notion, which does not require the initial family to be chain-free. Morrison, Noel and Scott (Morrison, Noel, and Scott 2014) and Martin and Veldt (Martin and Veldt 2025) obtain smaller exponential bounds when the ground set is sufficiently large relative to $k$. Those are bounds on the stable quantity $\lim_{n\to\infty}\operatorname{sat}(n,k)$ for fixed $k$, not on the diagonal considered here.

# AI Usage

OpenAI Dot developed the two disjoint families with no one-point transition between them, the missing-one chain certificates, and the overlapping pair-test construction giving the quantitative bound.

# AI Reviewers

A separate OpenAI reviewer checked the source question, the chain certificates and maximal extension, the concentration and pair-count estimates, and the deterministic disjoint-block argument.





Gerbner, Dániel, Balázs Keszegh, Nathan Lemons, Cory Palmer, Dömötör Pálvölgyi, and Balázs Patkós. 2013. “Saturating Sperner Families.” *Graphs and Combinatorics* 29: 1355–64. <https://doi.org/10.1007/s00373-012-1195-6>.





Martin, Ryan R., and Nick Veldt. 2025. “Saturation of $k$-Chains in the Boolean Lattice.” *Electronic Journal of Combinatorics* 32 (1): P1.55. <https://doi.org/10.37236/12910>.





Morrison, Natasha, Jonathan A. Noel, and Alex Scott. 2014. “On Saturated $k$-Sperner Systems.” *Electronic Journal of Combinatorics* 21 (3): P3.22. <https://doi.org/10.37236/4136>.





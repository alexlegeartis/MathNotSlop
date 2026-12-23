# Original question

For an antichain $\mathcal A$ on $[n]$, write $P_\ell(\mathcal A)$ for the family of $\ell$-sets comparable by inclusion with a member of $\mathcal A$, including any member of size $\ell$. Its volume is $\sum_{A\in\mathcal A}|A|$. The squashed order is colex: the largest element of the symmetric difference belongs to the later set. To form a squashed antichain with specified level sizes, scan the ranks downwards and at each take the first available sets in colex, excluding sets comparable with higher members. A flat antichain occupies at most two consecutive ranks.

In Open Problem 9.10, Lieby (Lieby 1999, 189) takes a nonflat antichain $\mathcal A$ and its squashed flat counterpart $\mathcal A^*$ of the same size and volume, and asks whether $$|P_\ell(\mathcal A)|\ge |P_\ell(\mathcal A^*)|
 \quad\text{for each }0\le \ell\le n .$$ This adapts Lieby’s notation $\lozenge^{(\ell)}$ to $P_\ell$. The answer is no.

# A reversal at the ceiling of the average

On $[6]$, abbreviate $\{1,2,3,4\}$ by $1234$, and similarly for the other sets. Consider $$\begin{aligned}
 \mathcal A&=\{1234;\ 125,135,235,145;\ 16,26,36,46,56\},\\
 \mathcal B&=\{123,124,134,234,125,135;\ 45,16,26,36\}.
 \end{aligned}$$ The only $4$-set of $\mathcal A$ is first in colex. Its $3$-shadow is $\{123,124,134,234\}$ and the displayed triples are the first four remaining triples. The $2$-shadow of these upper two levels is all pairs of $[5]$. The five pairs listed in $\mathcal A$ are therefore the first available pairs. This also verifies that $\mathcal A$ is a squashed antichain.

Both families have size $10$ and volume $26$. The only flat profile with these parameters is six triples and four pairs. The first six triples in colex are just those listed in $\mathcal B$. Their lower shadow consists of the nine pairs of $[5]$ other than $45$, leaving $45,16,26,36$ as the first four available pairs. This proves $\mathcal B=\mathcal A^*$.

The triples in $P_3(\mathcal A)$ are the four triples below $1234$, the four members of $\mathcal A$ at rank 3, and all ten triples containing $6$. Thus $|P_3(\mathcal A)|=18$. For $\mathcal B$, there are six members at rank 3, four supersets $145,245,345,456$ of the pair $45$, and nine triples containing $6$ other than $456$ covering the pairs $16,26,36$. These three classes are disjoint, giving $|P_3(\mathcal B)|=19$. The average rank is $13/5$, so the failure is at its ceiling.

# Reversals at upper ranks

A smaller witness in size uses $$\mathcal A_0=\{1234,1235,1245;\ 16\},\qquad
 \mathcal B_0=\{1234,1235;\ 145,245\}.$$ Both have size four and volume fourteen. The $2$-shadow of the first three $4$-sets is all pairs of $[5]$; the $3$-shadow of just the first two is $\{123,124,134,234,125,135,235\}$. This verifies that $\mathcal A_0$ is squashed and $\mathcal B_0=\mathcal A_0^*$. Their intersections are $\{1\}$ and $\varnothing$, respectively. A $5$-set misses the upward closure of either family exactly when its omitted letter lies in that family’s intersection, giving respective counts $5$ and $6$.

The two families remain squashed counterparts when embedded in $[n]$ for any $n\ge6$. For ranks $i=2,3,4,5$ in $[6]$, the sizes of their upward closures are $(1,4,9,5)$ and $(0,2,7,6)$. At rank 4 the former counts its three listed sets and six supersets of $16$; the latter counts its two listed sets and five supersets of $145$ or $245$. The other rank counts follow directly above; ranks $0,1,6$ give equality. For $\ell\ge4$, the projection involves only upward closure. Hence, with binomial coefficients zero outside their range and $N=n-6$, $$\begin{aligned}
 |P_\ell(\mathcal A_0)|-|P_\ell(\mathcal B_0)|
  &=\binom{N}{\ell-2}+2\binom{N}{\ell-3}
       +2\binom{N}{\ell-4}-\binom{N}{\ell-5}.
 \end{aligned}$$ This is negative throughout $1\le R:=n-\ell\le(n-1)/4$. The last magnitude $\binom{N}{R-1}$ is positive, and each step down in its lower index multiplies the coefficient by at most $(R-1)/(N-R+2)\le1/3$, with zero thereafter if the index becomes negative. The positive terms sum to at most $(1/27+2/9+2/3)\binom{N}{R-1}=\frac{25}{27}\binom{N}{R-1}$.

# The weak comparison at the floor

The floor rank behaves differently. This is a consequence of the existing flat antichain theorem (Kisvölcsey 2006) and Kruskal–Katona (Kruskal 1963; Katona 1968). Let $\mathcal A$ be nonempty, of size $s$ and volume $v$, and put $k=\lfloor v/s\rfloor$ and $r=v-ks$. The case $k=n$ is trivial. Add to $\mathcal A$ every rank-$k$ set not in $P_k(\mathcal A)$. The enlarged antichain has size $s'=s+\binom{n}{k}-|P_k(\mathcal A)|$ and volume $ks'+r$. Its flat counterpart has $r$ sets of rank $k+1$ and $s'-r$ of rank $k$, since $0\le r<s\le s'$. Let $D$ be the size of the lower shadow of the first $r$ colex $(k+1)$-sets. The $r$ upper sets have at least $D$ lower neighbors, disjoint from the $s'-r$ rank-$k$ members. Consequently $$\binom nk\ge s'-r+D,\qquad
 |P_k(\mathcal A)|\ge s-r+D=|P_k(\mathcal A^*)|.$$ For $r=0$, the same argument has $D=0$. This proof of the weak inequality does not establish the strict inequality in Lieby’s separate Conjecture 9.9.

# Related Work

Lieby (Lieby 2004) proved the flat antichain theorem for families on three consecutive ranks. Kisvölcsey (Kisvölcsey 2006) completed the existence theorem for a size-and-volume-preserving flat counterpart. Here the issue is the stronger comparison of individual rank projections, not existence of a counterpart. The coordinate projections in Engel, Mitsis, Pelekis and Reiher (Engel et al. 2018) are a different operation.

# AI Usage

OpenAI Dot checked Lieby’s definitions, searched colex profiles for a strict reversal, and derived the explicit counts, the interval of upper-rank reversals, and the argument for the weak comparison at the floor.

# AI Reviewers

A separate OpenAI Dot review checked the exact thesis question, both pairs of colex profiles and their projection counts, the binomial comparison, and the application of the two prior theorems at the floor rank.





Engel, Konrad, Themis Mitsis, Christos Pelekis, and Christian Reiher. 2018. “Projection Inequalities for Antichains.” <https://arxiv.org/abs/1812.06496>.





Katona, Gyula O. H. 1968. “A Theorem of Finite Sets.” In *Theory of Graphs*, 187–207. Academic Press.





Kisvölcsey, Ákos. 2006. “Flattening Antichains.” *Combinatorica* 26 (1): 65–82. <https://doi.org/10.1007/s00493-006-0005-2>.





Kruskal, Joseph B. 1963. “The Number of Simplices in a Complex.” In *Mathematical Optimization Techniques*, 251–78. University of California Press. <https://doi.org/10.1525/9780520319875-014>.





Lieby, Paulette. 1999. “Extremal Problems in Finite Sets.” PhD thesis, Northern Territory University. <https://ris.cdu.edu.au/ws/portalfiles/portal/22709400/Thesis_CDU_6305_Lieby_P.pdf#page=208>.





———. 2004. “Antichains on Three Levels.” *The Electronic Journal of Combinatorics* 11 (1): R50. <https://doi.org/10.37236/1803>.





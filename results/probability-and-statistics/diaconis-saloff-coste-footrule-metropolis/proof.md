# Quadratic lower bound for footrule Metropolis mixing (1995)

Note 694. First published 23 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that the random-transposition Metropolis chain with Spearman's footrule and fixed $0<\theta<1$ has total variation distance tending to one at every subquadratic proposal time from the identity. This refutes the $n\log n$ sufficiency conjecture of Diaconis and Saloff-Coste (1995). The proof tracks a fixed prefix, unlike Wang's subsequent quadratic lower bound by a drift argument.

Diaconis and Saloff-Coste [2, Remark 3 after Theorem 2.1, p. 114] conjecture that order $n\log n$ random-transposition Metropolis steps suffice for reasonable permutation metrics, as for the Cayley metric. Their journal version explicitly names the unnormalized footrule [3, Eq. (2.2b), Remark 3, pp. 21–22]; Diaconis repeats the question [1, § 5.4, p. 200]. The footrule is Eq. (2.2a) of the conference version.

For the identity center, let $\sigma\in S_n$, and define

$$
D(\sigma)=\sum_{i=1}^n|\sigma(i)-i|,\qquad
\pi(\sigma)=\frac{\theta^{D(\sigma)}}{\sum_{\tau\in S_n}\theta^{D(\tau)}}.
$$

Each raw proposal chooses two independent uniform positions $i,j$, with equal positions giving a hold. Accept the swapped permutation $\tau$ with probability $a(\sigma,\tau)=\min(1,\theta^{D(\tau)-D(\sigma)})$; otherwise hold. Choosing uniform labels gives the same kernel by the bijection $(i,j)\mapsto(\sigma(i),\sigma(j))$. Each position-swap is an involution, and

$$
\theta^{D(\sigma)}a(\sigma,\tau)=\min\{\theta^{D(\sigma)},\theta^{D(\tau)}\}.
$$

This gives detailed balance with $\pi$; each unordered distinct pair has proposal probability $2/n^2$. Since all transpositions have positive acceptance and generate $S_n$, and equal proposals give self-loops, the chain is irreducible and aperiodic. Standard finite-chain theory gives convergence to the unique stationary law (cf. [3, Lemma 1]).

**Theorem 1.** For the distribution $p_t$ after $t$ proposals from the identity, write $d_{\mathrm{id}}(t)=\max_A|p_t(A)-\pi(A)|$. With $r=\theta^2$, for every integer $t\ge0$ and even $2\le m\le n$,

$$
 d_{\mathrm{id}}(t)\ge 1-(1+r)^{-m/2}-\frac{t}{n^2}\left(\frac{2mr}{1-r}+\frac{4r}{(1-r)^2}\right).
$$

In particular, for each fixed $\theta$, the identity-start $1/4$-mixing time is $\Omega_\theta(n^2)$, and $d_{\mathrm{id}}(t_n)\to1$ whenever $t_n=o(n^2)$.

**Proof.** The point is to track a fixed number of the first positions. They are unlikely to remain all fixed at equilibrium, yet changes to such a prefix from a state fixing it are rare. Let $A_m=\{\sigma:\sigma(i)=i\text{ for }1\le i\le m\}$. The identity belongs to every $A_m$.

Let $W(A)=\sum_{\sigma\in A}\theta^{D(\sigma)}$. For $2k\le n$, interchange the entries at positions $2k-1,2k$ in each $\sigma\in A_{2k}$. This is an injective map; its image lies within $A_{2k-2}$ but is disjoint from $A_{2k}$. Since the two entries were fixed, each of their energy contributions increases by one, so $D$ increases by exactly two, and the total weight of the image is $rW(A_{2k})$. Consequently

$$
(1+r)W(A_{2k})\le W(A_{2k-2}).
$$

Iterating from $W(A_0)=W(S_n)$ and dividing by the partition function gives

$$
\pi(A_m)\le(1+r)^{-m/2}.\tag{1}
$$

This yields the disjoint-toggle estimate without enumerating all toggle subsets.

Fix any $\sigma\in A_m$. Equal-position proposals and swaps entirely within the suffix do not leave the event. If $i<j\le m$, energy increases by $2(j-i)$ and acceptance is $r^{j-i}$. Their sum over unordered pairs is at most

$$
\sum_{i=1}^m\sum_{j=i+1}^m r^{j-i}\le m\frac{r}{1-r}.
$$

For a cross-prefix pair $i\le m<j$, write $v=\sigma(j)>m$. On permutations fixing the prefix, both the position and its label lie in the suffix. Only positions $i,j$ contribute to the energy change. Their change is

$$
(v-i)+(j-i)-|v-j|=2(\min(v,j)-i).
$$

The acceptance is therefore $r^{\min(v,j)-i}\le r^{v-i}+r^{j-i}$. For each $i$, the suffix labels $v$ occur exactly once as $j$ ranges over the suffix, so the two sums agree after reindexing. Hence the total acceptance of these unordered pairs is bounded by

$$
2\sum_{i=1}^m\sum_{j=m+1}^n r^{j-i}
=2\left(\sum_{i=1}^m r^{m-i}\right)\left(\sum_{j=m+1}^n r^{j-m}\right)
\le\frac{2r}{(1-r)^2}.
$$

Multiplying both unordered-pair estimates by $2/n^2$, the one-step exit probability from any state in $A_m$ is at most $b=C_m/n^2$, where $C_m=2mr/(1-r)+4r/(1-r)^2$.

The initial law $p_0$ is the identity point mass. All states in $A_m$ have conditional probability at least $1-b$ of staying in $A_m$ on the next step. Entry from the complement is nonnegative, so

$$
p_{t+1}(A_m)\ge (1-b)p_t(A_m)\ge p_t(A_m)-b.
$$

Since $0\le p_t(A_m)\le1$, induction gives $p_t(A_m)\ge1-tb$; this remains valid when the lower bound is negative. Testing total variation on $A_m$ and applying (1) proves the stated inequality.

Fix $\theta\in(0,1)$ and hence $r$, then take an integer $k$ so large that $(1+r)^{-k}\le1/4$, and put $m=2k$. Then for all $n\ge m$ and $t\le n^2/(4C_m)$, the distance is at least $1/2$, proving the quadratic lower bound. Now suppose $t_n/n^2\to0$. For each $\varepsilon>0$, first choose a fixed even $m$ large enough that $(1+r)^{-m/2}<\varepsilon/2$. For all sufficiently large $n$, both $n\ge m$ and $t_n C_m/n^2<\varepsilon/2$. Total variation is at most one. This proves convergence to one. In particular for every fixed $C>0$, any integer proposal sequence bounded by $C n\log n$ is subquadratic (since $\log n/n\to0$). This refutes sufficiency of the conjectured order, without asserting a matching upper bound or cutoff.

$\square$

## Related work and scope
Zhong [5, § 3.4, Theorem 3.7, arXiv v1] obtains an order $n\log n$ lower bound for the footrule Metropolis chain at an inverse temperature of order $1/n$; here $\beta=-\log\theta>0$ is fixed. His hit-and-run algorithm is distinct.

Wang [4, first theorem and section on cut-load dynamics], in a preprint dated 30 December 2026, proves the same fixed-parameter quadratic obstruction via cut-load drift, a bound on accepted moves and adjacent-label orientation counts. His argument also implies convergence of the distance to one at subquadratic times. He additionally studies other temperature regimes, cutoff and equilibrium spectra. This note uses the fixed-prefix mechanism instead. The first repository addition of this note is dated 23 December, before the observed repository and DOI records of Wang's manuscript. These are document dates, not evidence about the respective discovery dates. We make no firstness claim. The result is not a bound for $\theta=1$, changing $\theta$, the accepted-move clock, other metrics or a matching upper bound.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d275ed73d196775909ed047b75b8713bc942b6f4/results/probability-and-statistics/diaconis-saloff-coste-footrule-metropolis/lean) uses actual finite permutations, the unnormalized footrule, normalized Gibbs weights, the raw ordered-pair accept/reject transition kernel and actual iterated identity-start probability laws. The label- and position-proposal kernels are equal by a bijection. Lean proves detailed balance, stationarity, the prefix mass and exit estimates with exact constants, the total variation bound, quadratic obstruction and subquadratic limit, including any $O(n\log n)$ proposal sequence. There are no additional mathematical theorem premises. The elementary irreducible/aperiodic convergence statement explains the usual mixing-time definition; the lower bound does not require that convergence theorem. All eleven modules were independently replayed and the fifteen Main axiom reports contain only standard Lean axioms.

## AI Usage
OpenAI Dot developed the fixed-prefix argument, refined its exposition and formalized the revised proof. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI review covered the sources, proof, formal correspondence and replay. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/dc0474c0c5d5474086cb303dbaaf653d35a1be64/results/probability-and-statistics/diaconis-saloff-coste-footrule-metropolis/note.pdf) used simultaneous disjoint toggles and a first-exit union bound. We retain the mechanism, replace them by adjacent-pair induction and an additive law recurrence, add the subsequent Wang reference and formal verification. The bound is unchanged.

## References

[1] Persi Diaconis. From shuffling cards to walking around the building: An introduction to modern Markov chain theory. *Documenta Mathematica*, Extra Volume ICM 1998, I:187–204, 1998. [doi:10.4171/DMS/1-1/3](https://doi.org/10.4171/DMS/1-1/3)

[2] Persi Diaconis and Laurent Saloff-Coste. What do we know about the Metropolis algorithm? In *Proceedings of the Twenty-Seventh Annual ACM Symposium on Theory of Computing*, pages 112–129. ACM, 1995. [doi:10.1145/225058.225095](https://doi.org/10.1145/225058.225095)

[3] Persi Diaconis and Laurent Saloff-Coste. What do we know about the Metropolis algorithm? *Journal of Computer and System Sciences*, 57(1):20–36, 1998. [doi:10.1006/jcss.1998.1576](https://doi.org/10.1006/jcss.1998.1576)

[4] Zhen Wang. Slow mixing, sparse cold cutoff, and equilibrium spectra for the Spearman-footrule Mallows model. Preprint, 2026. [doi:10.5281/zenodo.25795141](https://doi.org/10.5281/zenodo.25795141)

[5] Chenyang Zhong. Mallows permutation models with $L^1$ and $L^2$ distances I: hit and run algorithms and mixing times, 2021. [arXiv:2112.13456v1](https://arxiv.org/abs/2112.13456v1)

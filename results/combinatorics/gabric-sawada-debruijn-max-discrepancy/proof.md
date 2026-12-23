# Original conjecture

A binary de Bruijn cycle of order $n$ contains every binary word of length $n$ exactly once as a cyclic window. Its *discrepancy* is the maximum absolute difference between the numbers of zeros and ones in a contiguous substring. Put $K=\lfloor n/2\rfloor$ and $D_n=\binom{n-1}{K}+K$. Gabric and Sawada conjectured the following:

> The discrepancy of $DB_{\max}(n)$ is $D_n$, and this is the maximum possible discrepancy among binary de Bruijn sequences of order $n$. *Gabric and Sawada, Conjecture 5.5, p. 11 of the 2020 preprint (Gabric and Sawada 2020); also p. 14 of the authors’ final manuscript (Gabric and Sawada 2022).*

Their Theorem 5.3 already proves the lower bound $D_n$ for their specific $DB_{\max}(n)$. Thus it suffices to prove the universal upper bound.

# A capped suffix potential



**Theorem 1**. *Every binary de Bruijn cycle of order $n\ge1$ has discrepancy at most $\binom{n-1}{\lfloor n/2\rfloor}+\lfloor n/2\rfloor$.*





*Proof.* Use the de Bruijn digraph whose vertices are binary words of length $n-1$. An edge $e$ is a binary word of length $n$, oriented from its prefix $u$ to its suffix $v$. Its weight $w(e)$ is $+1$ if its last bit is zero and $-1$ otherwise. Write $Z(s),O(s)$ for the zero and one counts of a word $s$. Define $$\Phi(v)=\max_{s\text{ suffix of }v}
       \bigl(\min\{K,Z(s)\}-O(s)\bigr),$$ including the empty suffix, so $0\le\Phi(v)\le K$. Call $e$ low when $Z(e)\ge K+1$ (low weight when counting ones), and set $w'(e)=w(e)-\Phi(v)+\Phi(u)$.

We claim that $w'(e)\ge0$ on low edges and $w'(e)\le0$ on all other edges. For an edge that is not low, no suffix of either endpoint needs the cap. A maximizing suffix of $u$ followed by the last bit of $e$ is a suffix of $v$, unless the maximizing suffix is all of $u$. In that case the appended word is $e$, whose uncapped value is $2Z(e)-n\le0$. In either case $\Phi(v)\ge\Phi(u)+w(e)$.

On a low edge ending in zero, any nonempty suffix of $v$ extends a suffix of $u$ by one zero, increasing the capped value by at most one. The empty suffix also has value at most $\Phi(u)+1$. On a low edge ending in one, every nonempty suffix candidate decreases the predecessor’s value by one. Moreover $Z(u)\ge K+1$ and $O(u)\le K-1$, so the full suffix $u$ has value at least one, and even the empty suffix of $v$ has value at most $\Phi(u)-1$. Thus $\Phi(v)\le\Phi(u)+w(e)$ in both low cases, proving the claim.

The cycle is an Euler tour, and a cyclic substring corresponds to a trail of distinct edges. Its zero excess is $$\sum_{\mathrm{trail}}w
 =\Phi(\mathrm{end})-\Phi(\mathrm{start})
   +\sum_{\mathrm{trail}}w'
 \le K+\sum_{e:\,Z(e)\ge K+1}w'(e).$$ The low subgraph is balanced at each vertex: the same bits qualify when prepended as when appended. Thus the potential differences sum to zero on all low edges. At zero count $j$ the total ordinary weight is $\binom{n-1}{j-1}-\binom{n-1}{j}$ by counting last bits. Consequently $$\sum_{e:\,Z(e)\ge K+1}w'(e)
  =\sum_{j=K+1}^n
     \left(\binom{n-1}{j-1}-\binom{n-1}{j}\right)
  =\binom{n-1}{K}.$$ Complementing the bits applies the same argument to the one excess. This proves the bound. It also gives the same bound on ordinary substrings of any rotation of the cycle. ◻



# Attainment

Combining the bound with Gabric and Sawada’s Theorem 5.3 proves that their $DB_{\max}(n)$ attains $D_n$, so both assertions of Conjecture 5.5 follow.

For completeness there is also a short Euler-tour witness for the numerical maximum. For $n\ge2$ start at $u=0^{K-1}1^{n-K}$ and append $K$ consecutive zeros, ending at $v=1^{n-K-1}0^K$. The edges have exactly $K$ zeros and are distinct, since their trailing zero runs have lengths $1,\ldots,K$. At $v$ take an Euler circuit of the low subgraph. It is balanced, and its nonisolated vertices have at least $K$ zeros. Each can reach $0^{n-1}$ by appending zeros, and can be reached from $0^{n-1}$ by appending its own bits; each edge of the latter walk contains at least one original zero plus at least as many zeros as the target vertex. Hence the low subgraph is strongly connected on its nonisolated vertices.

The unused edges form the high subgraph minus the first path. The degree imbalance is that of a trail from $v$ to $u$. All the append-one edges of the high subgraph are untouched, so every nonisolated vertex can still reach $1^{n-1}$. Thus the unused edges admit an Euler trail from $v$ to $u$. The concatenation is a full Euler tour, and its initial path and low circuit contribute $K+\binom{n-1}{K}$ zeros in excess of ones. The case $n=1$ is the cycle $01$.

# Related work

Cooper and Heitsch (Cooper and Heitsch 2010) obtained the earlier asymptotic order, and Gabric and Sawada (Gabric and Sawada 2022) obtained the exact matching lower bound for their construction. The new step is the uniform capped-suffix upper bound. No claim is made about the other discrepancy conjectures in (Gabric and Sawada 2022).

# AI Usage

OpenAI Dot developed the capped suffix potential and independent Euler-tour witness, verified the local edge inequalities on small orders, and gave the all-orders analytic proof.

# AI Reviewers

An independent OpenAI review checked the exact original assertions, the sign inequalities for each edge type, the potential cancellation and binomial sum, and both Euler connectivity arguments.





Cooper, Joshua, and Christine Heitsch. 2010. “The Discrepancy of the Lex-Least de Bruijn Sequence.” *Discrete Mathematics* 310 (6–7): 1152–59. <https://doi.org/10.1016/j.disc.2009.11.010>.





Gabric, Daniel, and Joe Sawada. 2020. “Investigating the Discrepancy Property of de Bruijn Sequences.” <https://arxiv.org/abs/2005.01638v1>.





———. 2022. “Investigating the Discrepancy Property of de Bruijn Sequences.” *Discrete Mathematics* 345 (4): 112780. <https://doi.org/10.1016/j.disc.2021.112780>.





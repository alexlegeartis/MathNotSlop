# Proof of Patkós's Conjecture 4.2 (2015)

The exact revised primary statement is on p. 15 of [arXiv:1406.1887](https://arxiv.org/pdf/1406.1887#page=15). We prove the precise polynomial-size formulation, not an unspecified broader interpretation of the first version's wording.

Let F be weak butterfly-free, omitting empty and full sets; let M be the members strictly between two others, m=|M|≤n^d with fixed integer d≥0, and D=Σ(n,2)−|F|. A four-chain is a weak butterfly, hence M is an antichain. Every M member has exactly one strict F-subset and one strict F-superset (two strict predecessors together with M and a successor would be a butterfly, and dually). H=F\M is 2-Sperner. For m=0, D≥0 by the 2-Sperner theorem.

Uniform polynomial shadow bound: if 1≤s≤n^d and floor(n/2)≤l≤ceil(n/2)+1, define x≥l by binom(x,l)=s. For sufficiently large n, binom(l+d+1,l)>n^d; hence x−l+1≤d+2 and binom(x,l−1)=ls/(x−l+1)≥ns/[3(d+2)]. For s=1, x=l. By Patkós Lemma 2.4(a), an antichain of s sets of size≥l has a shadow of at least this size onto rank l−1. Complementing gives the upper shadow. 

Case 1: every extremal adjacent-level pair S has |H\S|≥m. Apply Patkós Lemma 2.6 with ε=1/4, parameter m≤n^d≤binom(3n/4,floor(n/2)) and l=ceil(n/2)+1. It gives Σ−|H|≥g(l,m)=binom(x,l−1)−m. Since |H|=|F|−m, D≥(n/[3(d+2)]−2)m.

Case 2: choose S with |H\S|<m; then |F\S|<2m. S consists of ranks a,a+1, with a=r when n=2r+1 and a=r−1 or r when n=2r. Partition M into sizes ≤a and ≥a+1. The larger subgroup has s≥m/2. If high, take its shadow onto rank a, l=a+1. At most s of these sets are in F by unique strict predecessor. If low, take complements and shadow onto rank n−a−1, l=n−a, corresponding to strict supersets at rank a+1. At most s are in F by unique strict successor. Both l lie in the valid range. Thus |S\F|≥(n/[3(d+2)]−1)s ≥(n/[6(d+2)]−1/2)m. Subtract |F\S|<2m. For n≥30(d+2) and the other large-n conditions, D≥nm/[12(d+2)]. Case 1 also implies this bound. This proves the full precise conjecture.

Priority scope: source's Lemmas 2.4 and 2.6 and prior extremal theorem are credited. Exact main/LTS/Vibe and indexed literature before and after the proof yielded no same-scope match; these searches are not absolute novelty evidence. Independent OpenAI Dot root reviewer passed the primary statement, both lemma hypotheses, parity and constants. No human or formal verification or award claim.

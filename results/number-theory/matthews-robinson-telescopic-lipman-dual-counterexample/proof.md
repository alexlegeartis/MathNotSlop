# Iterated duals need not lie in iterated Lipman semigroups of a telescopic semigroup (2007)

**Question.** Matthews and Robinson (2007), [p. 2, Eq. (1)](https://math.colgate.edu/~integers/a26int2005/a26int2005.pdf#page=2), ask in particular whether every symmetric or every telescopic numerical semigroup satisfies B_i(S) ⊆ L_i(S) for every nonnegative i.

**Answer.** Both statements are false. Let S = <77,80,140,245>. Its generators are minimal and the order (140,245,77,80) is telescopic: the gcds are 140,35,7,1, and the successive normalized membership checks are 7∈<1>, 11=4+7, 80=4·20. By the source's Lemma 3 S is symmetric and F=−140+3·245+4·77+6·80=1383. The iterated Lipman semigroup is L_i=<3,80−3i> for 1≤i≤17, so 49∉L_17=<3,29>. For T⊇S, every n>F lies in T, and x∈B(T) iff x+g∈T for every minimal generator g of T. Define $T_0=S\cap[0,F]$. For $i=0,\ldots,16$, obtain the minimal generators $G_i$ by considering positive members of $T_i$ in increasing order, excluding those expressible as a previously selected generator plus a member of $T_i$. Then set $T_{i+1}=\{x\in[0,F]:x+g>F\text{ or }x+g\in T_i\text{ for all }g\in G_i\}$. The exact counts of gaps for $i=0,\ldots,17$ are $692,691,687,678,662,639,609,572,528,479,426,396,348,289,222,180,132,61$. This recurrence yields $49\in T_{17}$.

All calculations are bounded and exact. Minimal generators are recognized in increasing order, with n nonminimal precisely if n−g lies in T for some smaller known generator g. Generators >F, if any, automatically satisfy the dual test. No smallest-example claim, no solution of the separate three-generator question, and no general characterization is claimed.

**AI Usage.** Research led by OpenAI Dot; an agent discovered and computed the certificate. **AI Reviewers.** A separate Dot mathematical reviewer independently checked the original hypotheses and replayed the certificate. No human or Lean verification is claimed.

## Reference
G. L. Matthews and R. S. Robinson. A variant of the Frobenius problem and generalized Suzuki semigroups. INTEGERS 7(2), A26, 2007.
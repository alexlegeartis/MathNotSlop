# Iterated duals need not lie in iterated Lipman semigroups of a telescopic semigroup (2007)

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.

**Question.** Matthews and Robinson (2007), [p. 2, Eq. (1)](https://math.colgate.edu/~integers/a26int2005/a26int2005.pdf#page=2), ask in particular whether every symmetric or every telescopic numerical semigroup satisfies B_i(S) ⊆ L_i(S) for every nonnegative i.

**Answer.** Both statements are false. Let S = <77,80,140,245>. Its generators are minimal and the order (140,245,77,80) is telescopic: the gcds are 140,35,7,1, and the successive normalized membership checks are 7∈<1>, 11=4+7, 80=4·20. By the source's Lemma 3 S is symmetric and F=−140+3·245+4·77+6·80=1383. The iterated Lipman semigroup is L_i=<3,80−3i> for 1≤i≤17, so 49∉L_17=<3,29>. For T⊇S, every n>F lies in T, and x∈B(T) iff x+g∈T for every minimal generator g of T. Thus the finite exact algorithm below computes B_17 on 0..F and shows 49∈B_17.

```python
F = 1383
T = [True] + [False] * F
for n in range(1, F+1):
    T[n] = any(n >= g and T[n-g]
               for g in (77,80,140,245))
assert not T[F]
assert all(T[n] != T[F-n] for n in range(F+1))
def minimal(T):
    G = []
    for n in range(1, F+1):
        if T[n] and not any(n >= g and T[n-g] for g in G):
            G.append(n)
    return G
gaps = []
for i in range(18):
    gaps.append(sum(not a for a in T))
    if i == 17:
        break
    G = minimal(T)
    T = [all(n+g > F or T[n+g] for g in G)
         for n in range(F+1)]
assert gaps == [692,691,687,678,662,639,609,572,528,
                479,426,396,348,289,222,180,132,61]
assert T[49]
```

All calculations are bounded and exact. Minimal generators are recognized in increasing order, with n nonminimal precisely if n−g lies in T for some smaller known generator g. Generators >F, if any, automatically satisfy the dual test. No smallest-example claim, no solution of the separate three-generator question, and no general characterization is claimed.

**AI Usage.** Research led by OpenAI Dot; an agent discovered and computed the certificate. **AI Reviewers.** A separate Dot mathematical reviewer independently checked the original hypotheses and replayed the certificate. No human or Lean verification is claimed.

## Reference
G. L. Matthews and R. S. Robinson. A variant of the Frobenius problem and generalized Suzuki semigroups. INTEGERS 7(2), A26, 2007.
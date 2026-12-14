# Gaussian Simplex Stability at Small Negative Correlations

**Question.** Which partition of Gaussian space minimizes the probability that two negatively correlated observations fall in the same cell? See [Isaksson and Mossel, Conjecture 1.4(ii)](https://arxiv.org/pdf/0903.3362#page=2).

**Result.** Fix $k\ge3$. For all sufficiently small $r>0$, the standard simplex partition $T$ uniquely minimizes agreement at correlation $-r$, up to rotations, reflections, relabeling and null sets. This holds in every dimension $d\ge k-1$ without prescribing the masses of the cells. More precisely,

$$
S_{-r}(A)-S_{-r}(T)\ge \tfrac12\sum_{i=1}^k\left(\gamma_d(A_i)-\tfrac1k\right)^2+c_k r D(A)^2,
$$

where $D(A)$ is the minimum sum of the Gaussian measures of the symmetric differences from a simplex partition.

**Scope.** Unconditional proof near zero, with constants depending only on $k$. No explicit correlation threshold or assertion for the full negative interval. For $k=3$, [Heilman, Theorem 7.1](https://arxiv.org/pdf/2608.00333#page=21) already gives the minimum for $-1/2\le\rho<0$.

**Method.** The proof adapts [van Rijn’s positive-correlation argument](https://hexagonmath.org/pdf/2611.01281v1) and includes the derivation of the balanced first-moment bound from the [Gaussian multi-bubble theorem](https://annals.math.princeton.edu/2022/195-1/p02). The mass penalty controls imbalances even when they are arbitrarily small relative to $r$.

**Proof date:** 14 December 2026 (UTC).

- [Proof](solution.md)
- [Article (PDF)](note.pdf) and [LaTeX source](note.tex)

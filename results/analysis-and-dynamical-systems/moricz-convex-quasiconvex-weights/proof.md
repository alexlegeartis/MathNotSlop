# Proof: Móricz's 1995 mixed convexity question

The complete self-contained proof, exact source question, and separate AI usage and review sections appear in [note.tex](note.tex) and [note.pdf](note.pdf).

For a null sequence $a$ with $\Delta_{21}a,\Delta_{12}a\ge0$, let $b=\Delta_{11}a$. It is nonnegative, separately decreasing, and $\sum b=a_{00}$. Conversely any such summable $b$ defines $a$ by its rectangular tails. Thus $\Delta_{22}a=\Delta_{11}b$.

Telescoping gives $\sum(j+1)|\Delta_{11}b|\le2\sum b$ and its swapped analogue. Weighted AM–GM implies finiteness for all $\alpha,\beta\ge0$ with $\alpha+\beta\le1$.

For $\alpha+\beta>1$, take $N_i=2^{i+2}$ and $b_{jk}=\sum_i N_i^{-(\alpha+\beta+1)}1_{j+k\le N_i}$. It is summable and separately decreasing. Its mixed difference has disjoint positive and negative shells at $j+k=N_i$ and $N_i-1$. Each positive shell contributes at least a constant to the weighted sum by restricting $j$ to the middle third. This proves divergence, and hence answers the original $\alpha=\beta=1$ question negatively.

# How far can a stored observation miss the sample median?

Liechty, Lin and McDermott (2003, §5, p. 98) conjectured that their one-pass tracker would maintain a cube-root window about the actual sample median for arbitrary continuous input distributions. [Original paper, §5](https://www.stat.purdue.edu/~dkjlin/documents/publications/2003/2003_StatComp.pdf#page=8).

Answer: no. With at most m irrevocably retained observations and even unlimited auxiliary information, the best eligible observation misses the empirical rank of any fixed quantile by at least a constant times (m+1)^(-2/3) n^(1/3)(log n)^(2/3) infinitely often almost surely, for every continuous iid distribution. No claim concerns unrestricted synthetic outputs, consistency for population medians, or a matching upper bound.

The critical one-third exponent was already identified in fixed-horizon random-order streaming work by Guha–McGregor and McGregor–Valiant. This note proves an anytime endpoint obstruction.

AI usage: OpenAI Dot derived the rank-block argument and checked its sources. An independent OpenAI Dot review checked the prefix concentration, two conditional probability costs, and almost-sure conclusion. No human or Lean verification is asserted.

[Proof](proof.md)

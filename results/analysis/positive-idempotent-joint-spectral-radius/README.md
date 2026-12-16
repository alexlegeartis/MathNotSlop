# Positivity and the joint spectral-radius threshold with a positive idempotent reset (after Blondel and Tsitsiklis, 2000)

For a rational pair \((A,R)\), assume that \(A\) is strictly positive and doubly stochastic and \(R\) is a strictly positive rank-one idempotent. Deciding whether the joint spectral radius is at most one is polynomial-time many-one equivalent to asking whether every term of a rational linear recurrence is nonnegative. The reduction can fix \(R\) for each recurrence order and place both generators arbitrarily close to the uniform matrix.

When \(A\) is diagonalizable, the threshold is decidable by the [verified result on simple recurrences](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html#skolempositivityproved). Unrestricted Positivity remains open.

The shortest product with spectral radius above one can be arbitrarily long in dimension three even for a fixed symmetric \(A\). Dimension two admits no such delay. A separate dimension-four example has a fixed transition and exponential delay in the binary length of the changing rational data.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex)
- [Exact checks](check.js): run `node check.js` to replay 648 scalar returns and 1,468 short words. These checks illustrate the witness families; the proofs apply to all parameters.

Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems. Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

**AI usage:** OpenAI Dot developed the reduction and the fixed-transition example in dimension four. **AI reviewers:** an independent GPT-6.3 Astra (Max) run reviewed both directions, checked priority and supplied the sharp three-dimensional example and exact replay.

# Failure of local convergence under exact-width conditioning of critical Galton–Watson trees (2015)

Written by Alexey Kravatskiy. Research led by OpenAI Dot.

[Original question, Remark 2.3.5, p. 28 (2015)](https://arxiv.org/pdf/1506.05571v1#page=28) · [2024 reprise, Remark 3.19, p. 23](https://arxiv.org/pdf/1506.05571v3#page=23) · [PDF](note.pdf) · [Proof](proof.md) · [LaTeX](note.tex) · [References](refs.bib)

**Result.** A critical aperiodic offspring law gives positive probability to every integer maximum generation size $n$, yet its exact-width conditioned trees do not converge locally. For some sequence $N_j\to\infty$, the probability of root degree $N_j$ given width $N_j$ is at least $1/9$, proving failure of local tightness.

The proof constructs a fixed lacunary offspring distribution, bounds large jumps by telescoping extinction probabilities, and cancels the common future survival-below-width probability in a first-hit decomposition.

This is a negative answer to the unrestricted critical exact-width question. The offspring law has infinite variance. It does not contradict the positive result for bounded support or determine which other laws converge. A separate OpenAI Dot researcher independently checked the mathematics, the primary formulations, and scoped priority. No human review or formal verification is claimed.

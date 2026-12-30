# Finite-Rank Markov Chains and the Realization of Renewal Sequences (1983)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

In [*On Markov chains of finite rank*, Section 3.5, pp. 91–92 (1983)](https://pure.tue.nl/ws/files/2152330/108664.pdf#page=97), Æ. H. Hoekstra attributes a question to J. F. C. Kingman (1973). Given a renewal sequence $u_n=\mathbb P(X_n=x\mid X_0=x)$ from a denumerable Markov chain:

> For which sequences $(u_n)$ can the chain be taken of finite rank?

The source uses ordinary algebraic rank of the transition kernel, not nonnegative rank. The thesis gives a necessary exponential-convergence condition, but not a characterization.

## Result and scope

The following are equivalent:

1. The renewal sequence is realizable by a countable-state discrete-time Markov chain of finite ordinary rank.
2. It is realizable by a finite-state chain.
3. Its first-return law is zero, or conditional on returning it is discrete phase-type.
4. The first-return generating function $F$ is rational and there exists a positive integer $H$ such that each decimated series

   $$
   F_j(w)=\sum_{k\ge0}f_{Hk+j}w^k,\qquad 0\le j<H,\quad f_0=0,
   $$

   is a polynomial or has a unique pole of minimum modulus.

It suffices to take the least common multiple of the orders of the root-of-unity phases of all finite poles of $F$, and $H=1$ for an empty list.

The proof establishes scalar spectral-radius visibility after trimming accessible and coaccessible states, uses Lotz's classical peripheral cyclicity theorem, and obtains a single simultaneous decimation period. It then uses the classical discrete phase-type characterization of O'Cinneide to construct a finite chain, including defective and zero-return laws.

The result answers the precise 1983 reprise of the question attributed there to Kingman's 1973 chapter, for a single scalar renewal sequence. It does not assert finite-state realization of all hidden Markov outputs, preservation of the original transition rank or joint histories.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the exact original question, the complete proof, the external theorem hypotheses and the relevant prior work.

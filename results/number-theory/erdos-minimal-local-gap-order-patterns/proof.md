# Minimum order complexity of consecutive gaps (1985)

## Original question

In [Erdős (1985), p.61](https://www.renyi.hu/~p_erdos/1985-33.pdf#page=3), an admissible sequence is an increasing sequence of integers \(a_n\sim n\log n\) whose consecutive \(k\) gaps \(D_n=a_{n+1}-a_n\) are distinct for almost every \(n\), for each fixed \(k\). Determine the minimum \(G(k)\) of the number of distinct order permutations occurring in these windows. The author also asks if \(F(k)>G(k)\) for some \(k\), where \(F(k)\) counts the corresponding prime-gap patterns.

## Theorem

\(G(1)=1,\ G(2)=2,\ G(k)=1\) for every \(k\ge3\), whether counting all patterns or only infinitely recurring ones. A single sequence attains these minima simultaneously and has even gaps with \(D_n/\log n\to1\).

## Proof

Start with \(N_1=1\). At stage \(j\), put \(b_j=2\max(1,\lfloor\tfrac12\log(N_j+2)\rfloor)\), \(L_j=2+\lfloor\sqrt{\log(N_j+2)}\rfloor\). Use the block
\[
b_j,b_j,b_j+2,\ldots,b_j+2(L_j-1),b_j+2(L_j-1)
\]
of \(L_j+2\) entries and start the next block at \(N_{j+1}=N_j+L_j+2\).

In the \(j\)th block \(D_n=\log(N_j+2)+O(1+\sqrt{\log(N_j+2)})\), and \(\log n-\log(N_j+2)=o(1)\). Hence \(D_n/\log n\to1\). Define \(a_1=1,a_{n+1}=a_n+D_n\). Summation gives \(a_n\sim n\log n\). Because \(L_j\to\infty\), there are \(o(x)\) blocks started by \(x\). For any fixed \(k\), at most \(O(k)\) window starts per block do not lie wholly in its strictly increasing interior, so the set of starts whose windows have a tie has density zero.

A descent \(D_i>D_{i+1}\) always crosses a block boundary, and then \(D_{i-1}=D_i,\ D_{i+1}=D_{i+2}\). Any consecutive window of length at least three containing the descent includes one of those repeated entries. It is not distinct. Thus every distinct window of length \(k\ge3\) increases strictly, and such windows occur with density one. This proves \(G(k)=1\).

For \(k=2\), if descents were finite then the integer gaps would eventually be nondecreasing. Almost-all adjacent pairs are unequal, so \(D_n\ge n-o(n)\) and \(a_n\ge(1/2-o(1))n^2\), a contradiction. If ascents were finite, the eventually nonincreasing positive integer gaps would have infinitely many strict decreases, impossible. Both patterns therefore recur, giving \(G(2)=2\). The length-one result is immediate.

Finally [Banks–Freiberg–Turnage-Butterbaugh (2015), Corollary 1](https://arxiv.org/pdf/1311.7003#page=2) supplies infinitely many increasing and decreasing runs of \(k\) consecutive prime gaps. Hence \(F(k)\ge2>G(k)\) for each \(k\ge3\). We do not determine \(F(k)\) or claim a new theorem about prime-gap runs.

This construction relies on the literal density-one distinctness assumption; a version forbidding every tie is not claimed.

**AI Usage:** OpenAI Dot's research agent discovered and developed the block construction.

**AI Reviewers:** A separate OpenAI Dot mathematical reviewer independently checked the argument. No human or Lean verification is claimed.


# An exact enumeration of excedance classes of 123-avoiding permutations

**Original question.** Baril, Mansour and Petrossian (2014), §3, [p. 457](https://intlpress.com/site/pub/files/_fulltext/journals/joc/2014/0005/0004/JOC-2014-0005-0004-a004.pdf#page=5), ask for the cardinality of the equivalence classes of \(123\)-avoiding permutations under equality of their entire strict excedance board \(\{(i,\pi_i):\pi_i>i\}\).

**Theorem.** For every \(n\ge0\), the number \(A_n\) of classes is given by the explicit recurrence below, involving a fixed number of polynomially bounded counters. It uses \(O((n+1)^{16})\) integer additions and comparisons on \(O(n+1)\)-bit counts. It determines which records are admissible and constructs a representative. We do not claim a closed generating function.

## 1. Two increasing chains

Complement values by \(\tau_i=n+1-\pi_i\). Then \(\tau\) avoids \(321\), and the original board becomes precisely the points with \(i+\tau_i\le n\). Let \(U\) denote strict excedance points of \(\tau\), \(V\) the others. Both chains are increasing. An inversion at two excedances \(i<j\) leaves a value at most \(j\) after \(j\), forming a decreasing triple. An inversion at two nonexcedances \(i<j\) leaves one of the first \(i\) entries greater than \(\tau_i\le i\), since the smaller value \(\tau_j\) is missing from those entries. Conversely, two increasing chains preclude a decreasing triple.

Let \(P(t),Q(t)\) count \(U\) positions and \(U\) values in \([t]\), with \(P(0)=Q(0)=0\); assume the totals agree. Matching positions and values increasingly within each chain yields the required diagonal classifications exactly when

\[
 P(t-1)\ge Q(t)\quad(1\le t\le n).
\]

For \(U\), this means that the \(j\)-th position is strictly smaller than the \(j\)-th value. For the complementary \(V\) chain the condition is \(P(t)\ge Q(t)\), which follows.

The visible points of each chain are an initial segment, since their coordinate sum increases. Encode them by two words \(X,Y\in\{U,V,H\}^n\) on the position and value axes, with \(H\) denoting hidden points. The visible positions and values of each chain must have equal cardinalities and are paired increasingly. A feasible pair of words thus represents precisely one recorded board, irrespective of how its hidden part is completed.

Write \(r_U,r_V,s_U,s_V\) for the last occurrences of the visible letters in \(X,Y\), respectively, and \(p,q\) for the first hidden occurrences. Use zero for absence. The visible pairs have coordinate sum at most \(n\) exactly when

\[
 r_U+s_U\le n,\qquad r_V+s_V\le n.
\]

## 2. Hidden completion and interval criterion

Hidden members come after all visible members of their chain on each axis. A hidden \(U\) value \(j\) has \(2j\ge n+2\); a hidden \(V\) position \(i\) has \(2i\ge n+1\). If the least hidden position \(p\) is positive and \(2p\le n\), it cannot be \(V\). Then every hidden \(U\) value is at least \(n+1-p\), since that is required for the first hidden \(U\) pair and the pairs are increasing. Otherwise every hidden \(U\) position exceeds \(n/2\), and the strict diagonal relation alone implies the needed sum bound. Similarly, if \(q>0\) and \(2q\le n\), it must be \(V\), and every hidden \(V\) position is at least \(n+1-q\). Otherwise the weak diagonal relation suffices.

The exact local allowances, in conjunction with the ballot inequality, are therefore:

- A hidden position \(i\) may be \(U\) if \(i>r_U\); it may be \(V\) if \(i>r_V\), \(2i\ge n+1\), and \(i+q\ge n+1\) whenever \(0<2q\le n\).
- A hidden value \(j\) may be \(V\) if \(j>s_V\); it may be \(U\) if \(j>s_U\), \(2j\ge n+2\), and \(j+p\ge n+1\) whenever \(0<2p\le n\).

Reject a slot with neither allowance. A slot with one is forced and with two is flexible. These conditions suffice together with equal \(U\) totals and the ballot inequality: increasing matching places visible members first, and the argument with the first hidden member ensures that every hidden pair has sum at least \(n+1\).

Write \(a,b\) for the numbers of forced hidden \(U\)'s and \(R,S\) for the numbers of flexible slots in \(X,Y\), respectively. The common hidden \(U\) total \(k\) must lie in

\[
 \max(a,b)\le k\le\min(a+R,b+S).
\]

For fixed \(k\), give \(U\) to the first \(k-a\) flexible positions and last \(k-b\) flexible values. This maximizes \(P(t-1)\) and minimizes \(Q(t)\) simultaneously for every \(t\), so if any allowed completion of this size satisfies the ballot inequalities, this one does.

Let \(d_t\) count visible plus forced \(U\)'s in \(X\) before \(t\), minus the same count in \(Y\) through \(t\), and let \(R_t,C_t\) count flexible slots in those respective prefixes. The extreme completion has

\[
 P(t-1)-Q(t)=d_t+\min(R_t,k-a)-\max(0,k-b-S+C_t).
\]

The right side is the minimum over four affine expressions. Thus its nonnegativity is equivalent to

\[
\begin{gathered}
d_t+R_t\ge0,\quad k\ge a-d_t,\\
k\le b+S+d_t+R_t-C_t,\quad a\le b+S+d_t-C_t.
\end{gathered}
\]

Put

\[
\begin{aligned}
D&=\min(0,\min_t d_t),\\
E&=\min(0,\min_t(d_t-C_t)),\\
F&=\min(0,\min_t(d_t+R_t-C_t)).
\end{aligned}
\]

The extra zero in these minima merely adds inequalities already implied by the allowable range of \(k\). Hence a word pair with equal exposed counts, the endpoint sum bounds and valid allowances is feasible if and only if \(d_t+R_t\ge0\) for every \(t\), and

\[
 a\le b+S+E,\qquad
 \max(a,b,a-D)\le\min(a+R,b+S,b+S+F).
\]

All endpoints are integers. Any integer in this interval constructs a representative via the extreme completion.

## 3. Exact recurrence

Sum over the six endpoint parameters \((r_U,r_V,p,s_U,s_V,q)\in\{0,\dots,n\}^6\) satisfying the endpoint sum bounds. For each tuple start with weight 1 at the all-zero state and zero elsewhere. A state consists of nine integers

\[
(\Delta_U,\Delta_V,a',b',R',S',D,E,F).
\]

The first two are the differences in visible letter counts in scanned prefixes of \(X,Y\); the next four count forced \(U\)'s and flexible slots in those prefixes; the last three are the running minima.

At stage \(t=1,\ldots,n\), choose a letter on each axis. In \(X\), visible \(U\) or \(V\) is allowed only up to \(r_U\) or \(r_V\), respectively; \(H\) is allowed only if \(0<p\le t\). Force the corresponding letter at each positive endpoint. Apply analogous rules to \(Y\) with \(s_U,s_V,q\). Classify each \(H\) using the preceding allowances and reject impossible slots.

Associate to each letter the four contributions \((u,v,f,z)\): visible \(U\) is \((1,0,0,0)\), visible \(V\) is \((0,1,0,0)\), forced hidden \(U\) is \((0,0,1,0)\), flexible hidden is \((0,0,0,1)\), and forced hidden \(V\) is \((0,0,0,0)\). Write subscripts \(X,Y\) for the two contributions. Set

\[
 d=\Delta_U+a'-b'-u_Y-f_Y,\qquad C=S'+z_Y.
\]

Discard the transition if \(d+R'<0\). Otherwise add the current weight to the next state

\[
\begin{aligned}
(&\Delta_U+u_X-u_Y,\ \Delta_V+v_X-v_Y,\\
 &a'+f_X,\ b'+f_Y,\ R'+z_X,\ C,\\
 &\min(D,d),\ \min(E,d-C),\ \min(F,d+R'-C)).
\end{aligned}
\]

Thus \(d\) uses the previous \(X\) prefix and current \(Y\) prefix exactly as required.

After stage \(n\), sum weights of states having \(\Delta_U=\Delta_V=0\) and satisfying the interval criterion with \((a,b,R,S)=(a',b',R',S')\). Summing those totals over endpoint tuples gives \(A_n\). Every valid pair has one exact endpoint tuple and one history of states; the recurrence counts it once even when several hidden completions exist. This proves correctness.

There are at most \((n+1)^6\) endpoint tuples; all nine counters have ranges \(O(n+1)\), and a state has at most nine transitions per stage. The cost is \(O((n+1)^{16})\) arithmetic operations. Every state weight and the final count are bounded by \(3^{2n}\), giving the asserted bit bound.

## First values and finite check

For \(n=0,\ldots,13\), the counts are

\[
1,1,2,4,8,19,41,98,221,526,1215,2883,6743,15989.
\]

Insertion of a new maximum after any decreasing prefix generates every \(123\)-avoiding permutation exactly once. Counting distinct strict-excedance boards by this independent method reproduces all fourteen values of the recurrence.

## Related work

[Baril, Mansour and Petrossian (2014)](https://doi.org/10.4310/JOC.2014.v5.n4.a4) enumerate the corresponding classes for the other single patterns of length three. Their §3 leaves the \(123\) cardinality question open. The increasing-chain property of \(321\)-avoiding permutations is classical; the additional contribution is the exact hidden-completion interval and polynomial-state recurrence. [OEIS A261663](https://oeis.org/A261663) records the first values. We do not assert a closed generating function. Equivalence modulo descents or pure descents is a different relation.

**AI Usage.** OpenAI Dot developed the construction, proof and exact finite checks under the author's research direction.

**AI Reviewers.** A separate OpenAI Dot researcher independently reviewed the original statement, proof, priority and the finite values through \(n=13\). No formal verification or human referee report is claimed.

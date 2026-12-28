# Generalized taxicab seeds for large exponents (2019)

Alexey Kravatskiy

## Abstract
For each fixed integer \(t\ge2\), the eventual seed of the generalized taxicab sequence of Dinitz, Games and Roth equals \((t-1)(2^m+1)\), with seed value \(2^m(t-1)(2^m+1)\), for all sufficiently large exponents \(m\). The proof uses the established gcd theorem of Bugeaud, Corvaja and Zannier and elementary counting.

## The question
For positive integers \(n,m,t\), define \(T(n,m,t)\) as the smallest integer representable as a sum of exactly \(n\) positive integer \(m\)-th powers in at least \(t\) ways, up to permutation, when such an integer exists. Define the seed \(S(m,t)\) as the least positive \(s\) for which \(T(s+k,m,t)=T(s,m,t)+k\) for every \(k\ge0\), and set \(V(m,t)=T(S(m,t),m,t)\).

[Dinitz, Games and Roth (2019), Conjecture 5.2, p. 13](https://arxiv.org/pdf/1901.09053v1#page=13) asks whether for fixed \(t\) and sufficiently large \(m\), \(S(m,t)\) is the \((t-1)\)-st smallest value \(al_3+bl_4\) over nonnegative integers \(a,b\), and \(V(m,t)=2^mS(m,t)\), where
\[
d=\gcd(3^m-2^m,2^m-1),\quad l_3=(3^m-1)/d,\quad l_4=2^m+1.
\]
The construction in their Theorem 5.1 counts the all-twos representation separately; the list therefore consists of positive values, excluding \(a=b=0\). If zero were included, the printed rank would be off by one. The [journal version, Conjecture 16, p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL22/Dinitz/dinitz8.pdf#page=15) writes \(V(m,3)\) where the preprint uses \(V(m,t)\); the generic preprint notation is used here.

**Theorem.** For every fixed integer \(t\ge2\), for all sufficiently large \(m\),
\[
S(m,t)=(t-1)(2^m+1),\qquad V(m,t)=2^m(t-1)(2^m+1).
\]

## Proof
Write \(w_i=i^m-1\) for \(i\ge2\). Thus \(d=\gcd(w_2,w_3)\), \(l_3=w_3/d\), and \(l_4=w_4/w_2\). The theorem of [Bugeaud, Corvaja and Zannier (2003)](https://doi.org/10.1007/s00209-002-0449-z) bounds \(\gcd(a^m-1,b^m-1)\) by \(\exp(\varepsilon m)\) for multiplicatively independent integers \(a,b\ge2\), each \(\varepsilon>0\), and sufficiently large \(m\). Taking \(a=2,b=3\) and \(\varepsilon=\tfrac12\log(3/2)\) yields \(l_3/l_4\to\infty\). Also \(w_5/w_4\to\infty\). Fix \(t\) and take \(m\) large enough that
\[
l_3>(t-1)l_4,\qquad w_5>(t-1)w_4.
\]

Each representation of \(L\) in \(n\) positive \(m\)-th powers is uniquely specified by the nonnegative multiplicities \(c_i\) of \(i^m\) for \(i\ge2\); the remaining summands are ones. Thus
\[
E:=L-n=\sum_{i\ge2}c_iw_i,\qquad\sum_{i\ge2}c_i\le n.
\]
Call the first equation without the length constraint an excess representation.

Put \(E_*=(t-1)w_4\). For \(0\le E\le E_*\), the preceding inequalities exclude all \(i\ge5\), so \(E=c_2w_2+c_3w_3+c_4w_4\). In any two solutions the \(c_3\)-values are congruent modulo \(q=w_2/d\). If they differ then the larger is at least \(q\), contributing \(qw_3=w_2l_3>E_*\) on its own, impossible. Consequently for each fixed \(E\) the \(c_3\) is fixed. Each possible \(c_4\) fixes a unique \(c_2\), so the total number of excess representations is at most \(\lfloor E/w_4\rfloor+1\). For \(E<E_*\) this is at most \(t-1\), and imposing the length constraint cannot increase it. Hence \(T(n,m,t)\ge n+E_*\).

At \(E=E_*\) the solution with \(c_3=c_4=0\) exists; therefore every solution has \(c_3=0\). The complete list is
\[
c_4=j,\qquad c_2=(t-1-j)l_4,\qquad 0\le j\le t-1.
\]
Exactly \(t\) such solutions exist, and the largest count of non-one summands is \(N=(t-1)l_4\), attained at \(j=0\). For \(n\ge N\) every excess representation pads to length \(n\) with ones. Thus \(T(n,m,t)=n+E_*\). For \(n<N\), fewer than \(t\) solutions fit, so \(T(n,m,t)>n+E_*\) whenever defined.

An arithmetic tail beginning before \(N\) would have to share the eventual intercept \(E_*\), which is impossible. Consequently \(S(m,t)=N\), and \(V(m,t)=N+E_*=2^mN\). Since \(l_3>(t-1)l_4\), the first \(t-1\) positive values of \(al_3+bl_4\) are \(l_4,2l_4,\ldots,(t-1)l_4\), which proves the requested rank as well.

## Related Work
The 2019 paper establishes seed existence and explicit results when \(t=2,3\); its general construction supplies an upper bound. The matching lower bound above uses the established BCZ gcd theorem, not a new gcd estimate. There is no effective threshold for \(m\) claimed. The fixed-exponent exact-multiplicity question of Benfield, Lippard and Roy (2025) differs from the present at-least-\(t\) large-exponent question. No earlier full resolution was located in the inspected literature, including searches for 2025–2026 work.

## AI Usage
OpenAI Dot developed the argument and prepared the note.

## AI Reviewers
A separate OpenAI Dot agent independently checked the original source, gcd input and mathematical proof. No human or Lean verification is claimed.

## References
- Jeffrey H. Dinitz, Richard A. Games and Robert L. Roth. *Seeds for Generalized Taxicab Numbers*. [arXiv:1901.09053v1](https://arxiv.org/abs/1901.09053v1), 2019; *Journal of Integer Sequences* 22 (2019), Article 19.3.3.
- Yann Bugeaud, Pietro Corvaja and Umberto Zannier. An upper bound for the G.C.D. of \(a^n-1\) and \(b^n-1\). *Mathematische Zeitschrift* 243 (2003), 79–84. [DOI](https://doi.org/10.1007/s00209-002-0449-z).
- Brennan Benfield, Oliver Lippard and Arindam Roy. End behavior of Ramanujan's Taxicab numbers. *The Ramanujan Journal* 66 (2025), Article 17. [DOI](https://doi.org/10.1007/s11139-024-00968-6).

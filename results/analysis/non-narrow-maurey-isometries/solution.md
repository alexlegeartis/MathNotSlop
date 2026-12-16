# Non-narrow Maurey isometries on \(L_p[0,1]\) (2012)

**Alexey Kravatskiy · SLOP, MathNotSlop**

## Question

In [Problem 3.1, p. 206](https://matstud.org.ua/texts/2012/38_2/203-211.pdf#page=4), I. V. Krasikova asked whether a Maurey operator on \(L_p[0,1]\) can fail to be narrow when \(p\ne2\). The original section considers \(1\le p<\infty\). The answer is yes throughout this range: a single formula gives a non-narrow Maurey isometry for every \(p\).

## Definitions

Work with real \(L_p\) and Lebesgue measure \(\mu\). For a Borel set \(A\), let \(Z(A)\) consist of the functions \(h\) with \(h^2=\mathbf 1_A\) and \(\int h\,d\mu=0\). A bounded linear \(T:L_p\to L_p\) is **narrow** if for every \(A\) and every \(\varepsilon>0\) there exists \(h\in Z(A)\) with \(\|Th\|_p<\varepsilon\).

The raw upper and lower values are the \(\limsup\) and \(\liminf\) of \(\int h\,Th\,d\mu\) as \(h\in Z(A)\) tends to zero in \(\sigma(L_\infty,L_1)\). To see that \(0\) is in the weak-star closure of \(Z(A)\), split the intersection of \(A\) with each cell of the \(n\)-th dyadic partition into two sets of equal measure and take signs \(+1\) and \(-1\) there. The resulting sequence annihilates every dyadic step function eventually, and \(\|h\|_\infty\le1\). Dyadic step functions are dense in \(L_1\). Over finite Borel partitions of \(A\), take the infimum of sums of raw upper values and the supremum of sums of raw lower values. The resulting measures are the upper and lower Maurey measures. \(T\) is **Maurey** if both vanish identically. See [the original definitions, p. 205](https://matstud.org.ua/texts/2012/38_2/203-211.pdf#page=3).

## Theorem and proof

**Theorem.** For every \(1\le p<\infty\) there is a surjective real linear isometry on \(L_p[0,1]\) that is Maurey but not narrow.

Discarding the endpoint of measure zero, let \(\sigma(t)=t+\tfrac12\bmod1\) on \([0,1)\). Let \(a=1\) on the first half and \(a=-1\) on the second half. Define
\[
 (Tf)(t)=a(t)f(\sigma(t)).
\]
The map \(\sigma\) preserves Lebesgue measure, and \(a\circ\sigma=-a\). Therefore \(T\) is isometric and \(T^2=-I\), so it is onto. Every \(h\in Z(A)\) for \(\mu(A)>0\) has \(\|Th\|_p=\mu(A)^{1/p}\). Hence \(T\) is not narrow.

For any bounded real \(h\), substitution by \(\sigma\) changes the sign of \(\int a(t)h(t)h(\sigma(t))\,d\mu(t)\) without changing its value. The integral is therefore zero. This holds for every admissible \(h\), so each raw upper and lower value is zero, as are both partition-refined measures. Thus \(T\) is Maurey. ∎

## Related Work
[Maurey's 1974–1975 seminar, pp. III.2–III.5](https://www.numdam.org/item/SAF_1974-1975____A3_0.pdf#page=5) introduced the refined upper set function in the proof of the primarity theorem. [Krasikova and Popov (2010), pp. 39–40](https://media.chnu.edu.ua/media/o5fb5tj3/38-42-krasikova-popov.pdf#page=2) used the two derivatives to study which operators fix copies of \(L_p\). [Krasikova (2012), p. 122, Example 1](https://media.chnu.edu.ua/media/skboesq0/120-122-krasikova.pdf#page=3) gave the \(p=2\) example by pairing an orthonormal basis and rotating each pair. The proof here uses the same cancellation with two disjoint support subspaces, so the resulting operator is isometric for every exponent in the question.

[Gutnova, Deunezev and Pliev (2026)](https://www.mathnet.ru/eng/vmj1008) prove narrowness on Kӧthe–Bochner spaces under a strict density gap. That hypothesis does not apply to onto isometries of real $L_p[0,1]$, and their theorem does not use the Maurey measures.

**AI usage.** OpenAI Dot (Astra 6.3, Max reasoning) was used to find the construction, check the sources, and prepare this note.

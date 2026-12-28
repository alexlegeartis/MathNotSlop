# Maximal Subrepetitions in Binary Words: a Sharp Order Bound (2015)

## The question and theorem

A positive integer \(p\le |v|\) is a period of a word \(v\) if \(v_i=v_{i+p}\) whenever both indices occur in the word. Write \(p(v)\) for its least period and \(e(v)=|v|/p(v)\) for its exponent. A \(\delta\)-subrepetition, for \(0<\delta<1\), is an occurrence \(v=W[i..j]\) with \(1+\delta\le e(v)<2\); it is maximal when neither available one-letter extension retains its least period. Occurrences, not distinct word contents, are counted.

In [Corollary 3, p. 9 of their 2015 preprint](https://arxiv.org/pdf/1509.01221v1#page=9), Crochemore, Kolpakov and Kucherov proved an \(O(n/\delta)\) bound on the number of maximal \(\delta\)-subrepetitions and gave matching examples over unbounded alphabets for \(\delta\le1/2\). Their final [open question, p. 19](https://arxiv.org/pdf/1509.01221v1#page=19), repeated in [the 2019 journal article, §5](https://doi.org/10.1016/j.ic.2019.104434), asks whether the bound is sharp on a constant-size alphabet.

**Theorem.** Let \(M_2(n,\delta)\) be the largest possible number of maximal \(\delta\)-subrepetition occurrences in a binary word of length \(n\). There are absolute constants \(c,C>0\) such that for every \(n\ge8\) and \(0<\delta\le1/2\),

\[
c n\min\{n,1/\delta\}\le M_2(n,\delta)\le C n\min\{n,1/\delta\}.
\]

Moreover if \(1/2<\delta<1\) and \(n\ge8/(1-\delta)\), then \(c n/\delta\le M_2(n,\delta)\le C n/\delta\). In particular the original bound is sharp for every fixed \(0<\delta<1\) as \(n\to\infty\), and uniformly for \(1/n\le\delta\le1-8/n\).

The upper estimates follow from the original Corollary 3 and the elementary \(n(n+1)/2\) upper bound on all interval occurrences. An exponent strictly less than \(2\) is at most \(2-1/n\) for any such factor, so a lower bound uniform at all finite values of \(\delta\) arbitrarily close to \(1\) is impossible.

## A uniform border estimate

A proper border of a word of length \(L\) is a nonempty prefix which is also a suffix of equal length less than \(L\). The longest proper border has length \(L-p(v)\) if \(p(v)<L\).

**Lemma.** For every \(L\ge3\), a uniformly random binary length-\(L\) word has longest proper border of length one with probability at least \(1/32\).

For \(1\le \ell<L\), write \(B_\ell\) for the presence of a border of length \(\ell\). This is equivalent to having period \(L-\ell\). The periodicity constraints form exactly \(L-\ell\) residue-class chains of positions, even when the prefix and suffix overlap. Consequently \(\Pr(B_\ell)=2^{-\ell}\). In particular \(\Pr(B_1)=1/2\) and \(\Pr(B_\ell\mid B_1)\le2^{1-\ell}\).

When \(3\le L\le5\), summing the latter bound over \(2\le\ell<L\) gives at most \(7/8\). When \(L\ge6\), the event that the six letters in the first and last three positions are all equal lies in \(B_1\cap B_2\cap B_3\) and has unconditional probability \(1/32\). Thus \(\Pr(B_2\cap B_3\mid B_1)\ge1/16\). Grouping \(B_2,B_3\) before using the union bound gives

\[
\Pr\left(\bigcup_{\ell=2}^{L-1}B_\ell\mid B_1\right)
\le \sum_{\ell=2}^{L-1}2^{1-\ell}-1/16\le15/16.
\]

Multiplying the complementary probability by \(\Pr(B_1)=1/2\) proves the lemma.

## Lower bounds

For \(0<\delta\le1/2\), take a uniformly random binary word \(W\) of length \(n\). Put \(M=\min\{\lfloor1/\delta\rfloor,\lfloor n/2\rfloor\}\). For every period \(2\le p\le M\), and every strictly interior interval of length \(p+1\), the factor has least period exactly \(p\) with probability at least \(1/32\) by the lemma. Its exponent is \(1+1/p\in[1+\delta,2)\).

Conditioned on that entire factor \(W[i..i+p]\), the two outside letters \(W[i-1]\), \(W[i+p+1]\) are independent fair bits. Period \(p\) extends left exactly if the preceding letter equals \(W[i+p-1]\) and right exactly if the following letter equals \(W[i+1]\). Both extensions fail with conditional probability \(1/4\). An extension retaining period \(p\) cannot have a smaller period, since the original factor would then too. Thus each interval is a maximal \(\delta\)-subrepetition with probability at least \(1/128\). Independence between intervals is not required.

There are \(n-p-2\ge n/4\) strictly interior intervals for each \(p\), and \(M-1\ge\min\{n,1/\delta\}/8\) for \(n\ge8\). By linearity of expectation, the expected number of these distinct maximal occurrences is at least \(n\min\{n,1/\delta\}/4096\), and some binary word attains that bound.

For \(1/2<\delta<1\), let \(W=0^a1\,0^b\), with \(a+b=n-1\) and \(|a-b|\le1\). For each integer

\[
\left\lceil\frac1{1-\delta}\right\rceil \le p\le\min(a,b)+1=\left\lfloor\frac{n+1}{2}\right\rfloor,
\]

consider its centered occurrence \(0^{p-1}1\,0^{p-1}\). The longest proper border is \(p-1\) zeros: any longer proper border contains the unique \(1\) in both prefix and suffix at different relative positions. Therefore the minimum period is \(p\) and the exponent is \(2-1/p\in[1+\delta,2)\). Any existing one-letter extension fails to have period \(p\), since the extra zero is compared with the central \(1\) at distance \(p\). These are distinct maximal occurrences. When \(n\ge8/(1-\delta)\), there are at least \(n/4\) choices of \(p\), and \(n/4\ge n/(8\delta)\). The theorem follows with \(c=1/4096\).

## Related work

[Harborth (1974)](https://doi.org/10.1515/crll.1974.271.139), as credited by [Holub and Shallit (2016), §4.2, Theorem 8](https://doi.org/10.4230/LIPIcs.STACS.2016.44), had already provided the binary recurrence for longest border length one. Holub–Shallit give substantially stronger exact border-distribution results, which can replace the elementary lemma. The theorem here counts positional maximal subrepetitions using exterior-letter maximality and summation over periods. [Duchon, Nicaud and Pivoteau (2017)](https://doi.org/10.4230/LIPIcs.CPM.2017.21) treat ordinary gapped-repeat statistics in which the chosen period need not be minimal. [Kolpakov (2022)](https://doi.org/10.3390/math10193569) studies algorithms on polynomially bounded integer alphabets. [Julian Pape-Lange's 2023 thesis, §5.1.4, p. 50](https://d-nb.info/1309143757/34#page=58) records tightness at least for unbounded alphabets; its compressed distinct-factor bounds are different. No adjacent gapped-repeat conjecture is claimed.

## AI Usage and Reviewers

OpenAI Dot developed the counting argument, maximality conditions and large-\(\delta\) construction and prepared the exposition. A separate OpenAI researcher independently checked the original preprint and journal question, the proof and scoped prior work. No human peer review or proof-assistant verification is claimed.
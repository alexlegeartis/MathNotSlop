# Harmonious pairs and their sums have zero density

Kozek–Luca–Pollack–Pomerance (2015), Question 4.2, [author manuscript pp. 18–19](https://math.dartmouth.edu/~carlp/KozekLucaPollackPomeranceIJNTv4.pdf#page=18), ask if the count \(\Delta(x)\) of positive integers \(\delta\le x\) representable as \(a+b\) with \(a/\sigma(a)+b/\sigma(b)=1\) is \(o(x)\). They explicitly propose the stronger sufficient count \(H_{\rm pair}(x)=o(x)\), where \(a\le b\le x\). We prove both quantitatively.

**Theorem.** For every fixed \(\varepsilon>0\), for all sufficiently large \(x\),
\[
\Delta(x)\le H_{\rm pair}(x)\le x\exp(-(\log x)^{1/12-\varepsilon}).
\]

**Proof.** Write \(S\) for the integers in \([1,x]\) participating in at least one harmonious pair entirely in \([1,x]\). By the original paper's Theorem 1.1, \(|S|\le x\exp(-(\log x)^{1/12-\eta})\) for each fixed \(\eta>0\) and sufficiently large \(x\).

For rational \(r\), put \(c_r=\#\{a\in S:a/\sigma(a)=r\}\). The ordered harmonious count is \(\sum_r c_r c_{1-r}\). Its upper bound \(\sum_r c_r^2=|S|+2F(S)\) follows from \(2uv\le u^2+v^2\), where \(F(S)\) is the number of unordered distinct friendly pairs entirely in \(S\). A friendly pair \(u<v\) has \(\sigma(u)/u=\sigma(v)/v\). The bound includes diagonal harmonious pairs.

Every friendly pair \(a<b\) can be uniquely written \((a,b)=(du,dv)\) with \(\gcd(d,uv)=1\) and \((u,v)\) primitive, meaning no common unitary divisor greater than one. Strip off exactly the common prime powers whose positive exponents coincide. Multiplicativity preserves the abundance ratio; maximality gives primitivity.

By [Pollack–Pomerance (2016), Theorem 1.5](https://math.dartmouth.edu/~carlp/btran10.pdf#page=4), the count \(P(y)\) of primitive friendly pairs \(u<v\le y\) is at most \(y^{1/2+o(1)}\); in particular \(P(y)\ll y^{3/4}\). Dyadic summation gives the reciprocal tail \(\sum_{\rm primitive\;v>M}1/v\ll M^{-1/4}\). Their p. 4 credits Erdős (1959) for the convergence itself.

For each primitive pair \(u<v\le M\), at most \(|S|\) scalings contribute to \(F(S)\), since \(d\mapsto du\) injects into \(S\). For \(v>M\), at most \(x/v\) scalings contribute. Thus
\[
F(S)\le |S|P(M)+x\sum_{\rm primitive\;v>M}1/v
\ll |S|M^{3/4}+xM^{-1/4}.
\]
The reciprocal convergence alone already yields \(F(S)=o(x)\), letting \(x\to\infty\) before \(M\to\infty\).

For \(0<\varepsilon<1/12\), set \(L=(\log x)^{1/12-\varepsilon/2}\), \(M=e^L\), and use \(|S|\le xe^{-L}\). Then \(F(S)\ll xe^{-L/4}\). Hence \(H_{\rm pair}(x)\le |S|+2F(S)\ll xe^{-L/4}\le x\exp(-(\log x)^{1/12-\varepsilon})\) for large \(x\). Larger \(\varepsilon\) follow. Every sum \(a+b\le x\) has \(a,b\le x\), proving \(\Delta(x)\le H_{\rm pair}(x)\).

This does not establish the further asymptotic equivalence \(\Delta(x)\sim H_{\rm pair}(x)\sim H_{\rm single}(x)/2\) or answer Question 4.1. The original participation bound and the primitive-friendly-pair theorem are credited, not reproved. A subsequent AI reasoning pass independently checked the proof; no human or Lean certification is claimed.

## Related Work
The original paper, Thm. 1.1, supplies the bound for participating integers. Erdős (1959) supplies convergence of the primitive friendly-pair reciprocal sum; Pollack–Pomerance (2016), Thm. 1.5, strengthens the count. The new transfer counts pairs rather than vertices and answers Q4.2, not the conjectured asymptotic equivalence.

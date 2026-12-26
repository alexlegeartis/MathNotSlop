# A dense, uniformly distributed set with a zero-density binary reciprocal

Original question: Kevin O'Bryant, Dennis Eichhorn, Josh Cooper, Western Number Theory problem session 17 & 19 Dec 2004, Problem 004:16 p.7, https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-2004.pdf#page=7. Repeated as Conjecture 1.2 in Joshua N. Cooper, Dennis Eichhorn, Kevin O'Bryant, *Reciprocals of binary power series*, arXiv:math/0506496 (24 Jun 2005), p.4; Int. J. Number Theory 2 (2006),499–522, DOI10.1142/S1793042106000693. Primary https://arxiv.org/pdf/math/0506496#page=4. If a set of nonnegative integers A contains zero, is not eventually periodic and is uniformly distributed modulo every power of two, must its reciprocal B under the identity A(q)B(q)=1 in F₂[[q]] have positive natural density? The paper says not periodic; the 2004 source explicitly excludes eventually periodic indicators. We refute even that stronger condition.

**Theorem.** A=ℕ₀\{2^j:j≥0} has natural density one, is uniformly distributed modulo every positive integer and has a non-eventually-periodic indicator. Its reciprocal is
\[
 B=\{0,3\}\cup\{2^j-3,2^j-1:j\ge3\}.
\]
In particular B(N)=O(log N) and its natural density is zero. Moreover for every odd m≥3 there exists a set A_m, with gcd A_m=1 and natural density 2/m, uniformly distributed modulo each power of two and not eventually periodic, also with a reciprocal of counting function O_m(log N).

**Proof.** In F₂[[q]] put S=Σ_{j≥0}q^{2^j}. By Frobenius, S²+S=q. Set
\[
 a=\frac1{1+q}+S,\qquad d=(1+q)a=1+(1+q)S,\qquad d'=q+(1+q)S.
\]
The support of a is A. Expanding,
\[
 dd'=q+(1+q)^2(S+S^2)=q+q(1+q)^2=q^3.
\]
It follows that
\[
 a^{-1}=\frac{(1+q)d'}{q^3}
 =\frac{q+q^2+(1+q^2)S}{q^3}
 =1+q^3+\sum_{j\ge3}(q^{2^j-3}+q^{2^j-1}).
\]
In the last identity, q,q² cancel the first two terms of S, q⁴ cancels its shifted contribution, and q³ and q⁶ remain, respectively giving 1 and q³. All displayed tail exponents are distinct and exceed 3. Thus B contains O(log N) elements ≤N. The complement of A also has O(log N) elements ≤N, so for each fixed modulus r and residue c, |A∩[0,N]∩(c mod r)|=N/r+O(log N), while |A∩[0,N]|=N+O(log N). This proves uniform distribution modulo r. Eventual periodicity of A would make its complement eventually periodic, impossible because that complement is infinite of density zero.

For every odd m≥3, put a_m(q)=(1+q)a(q^m). Its support consists of numbers congruent to 0 or 1 modulo m with holes m·2^j and m·2^j+1. The two residues are disjoint, hence a_m has constant coefficient 1 and coefficient 1 at q (so gcd A_m=1), density 2/m, and is uniformly distributed modulo every 2^k by the Chinese remainder theorem and the O(log N) holes. If A_m were eventually periodic, the set of holes relative to its period-m background would be eventually periodic as well, impossible for an infinite zero-density set. Finally
\[
 a_m(q)^{-1}
 =\frac{1+q^{3m}}{1+q}
 +\sum_{j\ge3}q^{m(2^j-3)}\frac{1+q^{2m}}{1+q}.
\]
Each quotient is a polynomial over F₂ (1+q^r)/(1+q)=1+q+⋯+q^{r−1}. Thus for fixed m only O(log N) shifted polynomial blocks contribute through degree N, each containing at most 3m nonzero coefficients. B_m has density zero. QED.

**Prior and scope.** The original article already derives the sparse reciprocal of {0}∪{2^j}, Section 5, but this input set is not uniformly distributed modulo all powers of two. Our dense complement and odd-modulus families use the same Frobenius identity plus a quadratic-conjugate product. O'Bryant's MathOverflow question MO26839 restates Conj1.2 in 2010 and explicitly says Greg Kuperberg's probabilistic argument is persuasive but not a rigorous disproof; Kuperberg's answer says this itself (June 2010, https://mathoverflow.net/questions/26839/how-thick-is-the-reciprocal-of-the-squares). His approach predicts pseudorandom reciprocals of randomly sparse series; our counterexamples are deterministic. Do not claim resolution of Conj1.1 on quadratic polynomial ranges, the parity of partitions, or the reciprocal-of-squares density question asked directly in MO26839. This is one original Conj1.2 (same as WCN004:16), no prize. Exact searches in the current MathNotSlop catalogue, full Left to Solve feed, EulerSolve, aiXiv, ProbXiv and indexed Zenodo/arXiv/Hexagon material did not identify an earlier equivalent counterexample. Prasad's November 2026 work on Bacher's question concerns both reciprocal series being dense, a different condition. A current ProbXiv entry uses a different, non-formal-series reciprocal definition, so its status does not establish priority. Independent root-agent mathematical review verified the exact original question and the full argument; no human or Lean verification is asserted.
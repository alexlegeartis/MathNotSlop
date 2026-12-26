# Removing fixed divisors from recurrence–polynomial coprimality density (2018)

Original: Mastrostefano and Sanna, [§4.1, p. 7](https://arxiv.org/pdf/1805.05114#page=7), ask whether the no-fixed-divisor condition can be removed. Theorem: for any integral linear recurrence F, integer-valued rationally split polynomial G and positive h, the exact gcd set A={n≥1:gcd(F(n),G(n))=h} has zero natural density iff finite.

Proof: 
First suppose \(h=1\), \(F\) is nonzero and nondegenerate of recurrence order \(k\), and \(G\) is nonconstant. By Theorem 1.4 of~\cite{mastrostefanosanna2019}, the natural density exists without excluding fixed divisors. Suppose \(A_{F,G,1}\) is infinite. Lemma 2.2 of the same article ensures that \(G\) and the coefficient polynomials \(f_i\) in
\[
 F(n)=\sum_{i=1}^{r}f_i(n)\alpha_i^n
\]
have no nonconstant common factor.

Choose one coprime witness \(n_0>k\) with \(G(n_0)\ne0\). For each prime \(p\mid G(n_0)\), the recurrence state modulo \(p\) lies in the stable image of its companion matrix by index \(n_0\): the descending chain of images of powers of the \(k\)-dimensional matrix stabilizes after at most \(k\) steps. On the stable image the matrix is invertible, so there is a positive integer \(P_p\) such that
\[
 F(n_0+P_pt)\equiv F(n_0)\pmod p
 \qquad(t\ge0).
\]
Choose an integer \(B>0\) with \(BG\in\mathbb Z[X]\) and take a positive integer \(L\) divisible by \(B|G(n_0)|\) and all the periods \(P_p\). Define
\[
 \widetilde F(t)=F(n_0+Lt),\qquad
 \widetilde G(t)=\frac{G(n_0+Lt)}{G(n_0)}.
\]
The polynomial \(\widetilde G\) is integer-valued: \(BG(n_0+Lt)-BG(n_0)\) is divisible by \(L\). It has rational roots and \(\widetilde G(0)=1\), hence no fixed prime divisor. This remains true if the fixed divisor is defined only using positive indices, by periodicity modulo each prime after clearing denominators.

The recurrence \(\widetilde F\) is integral and nondegenerate, with characteristic roots \(\alpha_i^L\), and
\[
 \gcd(\widetilde F(t),G(n_0))=1.
\]
Consequently coprimality of \(\widetilde F(t),\widetilde G(t)\) is equivalent to coprimality of \(F(n_0+Lt),G(n_0+Lt)\).

Finally, the coefficient polynomials of \(\widetilde F\) are
\[
 \widetilde f_i(t)=\alpha_i^{n_0}f_i(n_0+Lt).
\]
Affine substitution and nonzero scalar multiplication preserve the absence of a common nonconstant factor with \(\widetilde G\). The positivity argument of~\cite{mastrostefanosanna2019}, equations (3.2)--(3.5) on the arXiv version, requires precisely this condition together with nondegeneracy, rational splitting, and absence of fixed divisors. It therefore gives positive density for the transformed coprime set. Returning to the original progression gives positive density for \(A_{F,G,1}\). This application uses the original positivity proof, not an assumption that the transformed set is already infinite.

For a nonzero constant \(G\), coprimality is eventually periodic modulo its finitely many prime factors. For general \(h\) and \(F\), apply the progression decomposition in Lemma 2.1 of~\cite{mastrostefanosanna2019}. Apart from finitely many indices, partition into arithmetic classes on which the recurrence is nondegenerate or identically zero and where both \(h\mid F(n)\) and \(h\mid G(n)\) hold. Each such class \(n=am+b\) has exact gcd \(h\) precisely when \(F(am+b)/h\) and \(G(am+b)/h\) are coprime. These are an integral recurrence and an integer-valued rationally split polynomial, respectively. If the recurrence is identically zero, the condition holds only finitely often for a nonconstant polynomial, and identically or never for a constant polynomial. Otherwise our preceding argument applies. An infinite original set must have an infinite component, which then has positive density on its progression. The original density exists by Theorem 1.4. The reverse implication is immediate.


The original existence and positivity sieve are credited to the source. Separate nonsplit-polynomial extension not settled. Independent root-agent mathematical PASS; no human/Lean review. Priority checks main, full LTS, EulerSolve, aiXiv, ProbXiv and modern literature found no exact prior.
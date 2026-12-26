# Proof

[Dales (1989), Problem 2, p. 354](https://maths.anu.edu.au/files/CMAProcVol21-OpenProblems.pdf#page=3) asks whether every prime ideal of the Fourier algebra \(A(\mathbb Z)\) is absolutely convex. The answer is negative even under arbitrarily tight pointwise comparison of the two sequences.

Normalize Haar measure. By the classical Wiener–Pitt theorem (Graham, 1974), there is a noninvertible \(\mu\in M(\mathbb T)\) with \(0<c\le|\widehat\mu(n)|\le C=\|\mu\|\). The measure \(\sigma=\mu*\mu^*\) is noninvertible, with coefficients in \([c^2,C^2]\). For large \(L\), the polynomial
\[
p(t)=\frac{1-(1-t/C^2)^L}{1-(1-c^2/C^2)^L}
\]
takes that interval into \([1,1+\eta]\). Since \(p(0)=0\), \(\nu=p(\sigma)\) remains noninvertible. Set \(u=\widehat\nu\). Its reciprocal \(1/u\) cannot be the Fourier sequence of a finite measure.

The Fejér sequence \(w_N(n)=(1-|n|/N)_+\) has \(A\)-norm one and tends coefficientwise to one. For every integer \(m\ge1\), \(\|w_N^m/u\|_A\to\infty\): otherwise weak-* compactness of a bounded sequence of the inverse Fourier polynomials as measures produces a measure with Fourier coefficients \(1/u\).

Choose \(\varepsilon_j=2^{-j}\) and \(N_j\) such that \(\|w_{N_j}^m/u\|_A>j\varepsilon_j^{1-m}\) simultaneously for \(1\le m\le j\). Translate the support sets to pairwise disjoint \(S_j=\{n:|n-c_j|<N_j\}\), writing \(W_j(n)=w_{N_j}(n-c_j)\), \(U_j(n)=u(n-c_j)\). Then
\[
a=\sum_j\varepsilon_jW_jU_j+r,\qquad b=\sum_j\varepsilon_jW_j+r,
\]
where \(r(n)=e^{-|n|}\mathbf1_{n\notin\cup_jS_j}\). Both sums converge absolutely in \(A\): \(\|W_jU_j\|_A\le\|\nu\|\) by convolution and modulation, and \(\|W_j\|_A=1\). Thus all coefficients of \(a,b\) are positive and \(b\le a\le(1+\eta)b\).

If \(b^m=ah\) in the unitization, then \(W_jh\), translated back, exactly equals \(\varepsilon_j^{m-1}w_{N_j}^m/u\). In particular \(\|W_jh\|_A>j\) for \(j\ge m\), contradicting \(\|W_jh\|_A\le\|h\|_{A^+}\). The ideal \(aA^+\) therefore avoids every power of \(b\), including 1 since \(a\in c_0\). Algebraic prime separation produces a proper prime \(P\subset A\) containing \(a\) but not \(b\). As \(a\) is nowhere zero, all finite sequences are in \(P\), so \(P\) is dense rather than closed.

For a finite discrete abelian group, the algebra is a finite product of copies of \(\mathbb C\), and every prime is a coordinate kernel. For a countably infinite discrete abelian group, the same construction applies using normalized overlap masks of finite Følner sets, whose norm is one and which tend coefficientwise to one. For any uncountable discrete abelian group, choose a countably infinite subgroup \(H\). Extension by zero and restriction on Fourier coefficients are contractive algebra homomorphisms between \(A(H)\) and \(A(\Gamma)\) and compose to the identity (via Haar pushforward and pullback along the compact dual quotient). Extending the witnesses by zero preserves their comparison and nondivisibility, by restriction. Thus the original property holds exactly for finite discrete abelian groups.

The Wiener–Pitt theorem and Fejér kernels are classical inputs. The full relevant chapter in Dales's later monograph was unavailable to check.

Research led by OpenAI Dot. A separate OpenAI Dot review checked the proof and the source.

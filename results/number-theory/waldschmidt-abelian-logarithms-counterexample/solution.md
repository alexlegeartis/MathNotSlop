# A Counterexample to Waldschmidt's Abelian Logarithm Conjecture (1994)

Written by Alexey Kravatskiy.

Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Abstract.** We construct four rationally independent periods on a geometrically simple abelian fourfold whose complex span has dimension three. The fourfold is the primitive order-20 factor of the Jacobian of \(y^4=1-x^5\). The same construction yields four logarithms of algebraic points independent modulo torsion and a rank-four subgroup contained in the exponential image of a complex three-plane. This refutes Waldschmidt's Conjecture 4.2 and its rank consequence as stated.

## Original question

Waldschmidt used questions on real density to motivate a complex linear-independence statement on a simple abelian variety. For an abelian variety \(A\) defined over \(K\subseteq\overline{\mathbb Q}\), let
\[
\mathcal L_K(A)=\exp_A^{-1}\bigl(A(K)\bigr)\subset \operatorname{Lie}(A_\mathbb C).
\]
His Conjecture 4.2 starts with \(d=\dim A\) elements \(u_1,\ldots,u_d\) of \(\mathcal L_K(A)\) linearly independent over \(\mathbb Q\), and concludes:

> « Alors \(u_1,\ldots,u_d\) sont linéairement indépendants sur \(\mathbb C\). »

[Waldschmidt, *Densité des points rationnels sur un groupe algébrique*, Experimental Mathematics 3 (1994), 329–352, p. 341](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ProjectEuclid/ExperimentalDensity.pdf#page=13). Periods are included in \(\mathcal L_K(A)\), and the text explicitly asks about the case where all \(u_i\) are periods. The [erratum (1995), p. 255](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ProjectEuclid/ExperimentalDensityErrata.pdf) corrects the comment about dimension two, not the conjecture's hypotheses. The same page also proposes \(n\geq\min(d,\ell)\) for a subgroup of rank \(\ell\) contained in the exponential image of a complex \(n\)-plane. The [1998 course notes, Chap. IV, p. 120](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/TPR.pdf#page=63) restate these respectively as Conjectures 4.2 and 4.3.

## Theorem

There is a geometrically simple abelian fourfold \(A/\mathbb Q\) and there are four \(\mathbb Q\)-linearly independent periods of \(A\) whose complex span has dimension three. Moreover, for a number field \(K\) there are four points of \(A(K)\) independent modulo torsion with logarithms contained in a complex three-plane.

### The fourfold

Let \(C/\mathbb Q\) be the smooth projective model of \(y^4=1-x^5\), and write \(J=\operatorname{Jac}(C)\). The degree-four map \(x:C\to\mathbb P^1\) is totally ramified at the five simple roots of \(1-x^5\) and at infinity. It is unramified elsewhere, so Riemann–Hurwitz gives \(2g(C)-2=-8+6\cdot 3=10\). Put \(\zeta=\zeta_{20}\), \(\zeta_5=\zeta^4\), and \(i=\zeta^5\). The automorphism \(\tau:(x,y)\mapsto(\zeta_5x,iy)\) fixes the unique point at infinity and induces an automorphism of \(J\) by push-forward of divisors. We use the same symbol for the induced automorphism. The Abel–Jacobi embedding based at infinity identifies its action on forms with pullback on \(C\).

The regular differentials \(x^{a-1}dx/y^b\) with \(a\ge1\), \(1\le b\le3\), and \(4a+1\le5b\) have \(\tau\)-eigenvalues \(\zeta^{4a-5b}\). To check regularity, at a zero of \(y\) the order of \(dx\) is three and that of \(y\) is one, whereas at infinity the orders of \(x,y,dx\) are \(-4,-5,-5\). There are no other possible poles. The six exponents, reduced modulo \(20\), are
\[
\begin{array}{c|c|c}
b & a & 4a-5b\bmod20\\ \hline
1 &1 &19\\
2 &1,2 &14,18\\
3 &1,2,3 &9,13,17.
\end{array}
\]
They are distinct, so the six differentials form a basis.

Define \(A=\operatorname{im}\Phi_{10}(\tau)\subset J_{\overline{\mathbb Q}}\), with \(\Phi_{10}\) the tenth cyclotomic polynomial. On the holomorphic part, \(\Phi_{10}(\tau)\) kills the two order-10 eigenspaces \(14,18\) and is invertible on the four order-20 eigenspaces \(9,13,17,19\). It does the same on their conjugates. Thus the image is the **order-20** summand, of dimension four. It is defined over \(\mathbb Q\): choose the rational idempotent \(e(T)\) in \(\mathbb Q[T]/(T^{20}-1)\) which is one on primitive twentieth roots and zero on all other twentieth roots. Galois sends \(\tau\) to \(\tau^u\) for \(u\in(\mathbb Z/20)^\times\), and \(e(T^u)=e(T)\) in this quotient. Clearing denominators in \(e(\tau)\) gives an endomorphism over \(\mathbb Q\) with the same image, since both images are connected and have the same complex Lie algebra.

### Geometric simplicity

The rational homology \(V=H_1(A(\mathbb C),\mathbb Q)\) has dimension eight, with each primitive twentieth root occurring once as a \(\tau\)-eigenvalue. Thus \(V\) is one-dimensional over \(F=\mathbb Q(\zeta)\), acting by \(\zeta\mapsto\tau|_A\). Let \(G=(\mathbb Z/20)^\times\); its elements index the eigenspaces on \(V\otimes\overline{\mathbb Q}\). The Hodge splitting on \(V\otimes\mathbb C\) partitions these eigenspaces into \(\Phi=\{9,13,17,19\}\) and its complex conjugate.

A rational Hodge endomorphism of \(V\) can have a nonzero entry from eigenspace \(s\) to eigenspace \(r\) only if \(r,s\) belong to the same Hodge side. By rationality, the translated entries from \(us\) to \(ur\) are nonzero for all \(u\in G\). Hence multiplication by \(rs^{-1}\) preserves \(\Phi\). Since \(\Phi\) contains three elements congruent to \(1\bmod4\) and only one congruent to \(3\bmod4\), a stabilizer must be \(1\bmod4\) and fix the unique minority element \(19\), so it is the identity. All rational Hodge endomorphisms therefore commute with \(F\). Their centralizer bound is \(\operatorname{End}_F(V)=F\). Since \(F\subseteq\operatorname{End}^0(A_\mathbb C)\), it follows that \(\operatorname{End}^0(A_\mathbb C)=F\). If \(A_\mathbb C\) had a proper nonzero abelian subvariety, Poincaré complete reducibility would give a nontrivial rational idempotent in this field. This proves geometric simplicity.

### Four independent periods in a three-plane

Put \(I=\tau^5|_A\), \(Z=\tau^4|_A\), and use the same symbols for their differentials. The four field elements \(1,i,\zeta_5,i\zeta_5\) are independent over \(\mathbb Q\), since \(\zeta_5\) has degree four and is not in \(\mathbb Q(i)\). Hence for any nonzero \(w\in\ker\exp_A\) the periods
\[
w,\ Iw,\ Zw,\ IZw
\]
are independent over \(\mathbb Q\): a nonzero field element acts invertibly on the rational period space.

On \(\operatorname{Lie}(A_\mathbb C)\), \(I\) has \(+i\)-eigenspace \(T_+\) of dimension three (exponents \(9,13,17\)) and \(-i\)-eigenspace \(T_-\) of dimension one (exponent \(19\)). Write \(w=w_++w_-\) accordingly. The \(T_+\) projections of the four vectors lie in \(\mathbb Cw_++\mathbb CZw_+\), and their \(T_-\) projections lie in \(T_-\). Equivalently, for \(\lambda=\zeta_5^{19}\) one has \((I-i)(Z-\lambda)=0\) on \(\operatorname{Lie}(A_\mathbb C)\), giving the explicit relation
\[
IZw-iZw-\lambda Iw+i\lambda w=0.
\]
The span is exactly three-dimensional for every nonzero period \(w\). In the identification \(V\simeq F\) sending \(w\) to \(1\), its projections to all eight eigenspaces after scalar extension are nonzero. The period embedding \(V\to\operatorname{Lie}(A_\mathbb C)\), extended complex-linearly, is the projection to the holomorphic tangent part; the four retained components are still nonzero. The three eigenvalues of \(Z\) on \(T_+\) are distinct, so \(w_+,Zw_+\) are independent. Also \(w_-\ne0\). The two projectors onto \(T_\pm\) are complex linear combinations of \(1,I\) and preserve the span, proving the dimension assertion.

### The nonperiod variant

Choose a nontorsion point \(P\in A(\overline{\mathbb Q})\). For existence, a finite linear projection of a projective embedding of \(A/\mathbb Q\) to \(\mathbb P^4\) gives infinitely many points of bounded field degree above rational points of the target. Torsion points of bounded field degree are finite by the canonical-height comparison and Northcott's theorem. Take a number field \(K\) over which \(P,I,Z\) are defined. The points \(P,IP,ZP,IZP\) are independent modulo torsion: a nonzero integer combination of the four endomorphisms is an isogeny and cannot send a nontorsion point to torsion. If \(w\) is any logarithm of \(P\), the four vectors \(w,Iw,Zw,IZw\) are logarithms of those points. The displayed relation holds for this \(w\) as well, so they lie in a complex three-plane. The generated group has rank four, contrary to the stated three-parameter rank bound.

## Related work

The fourfold itself is known. In fact \(u=x^5\) and \(v=xy\) give \(v^{20}=u^4(1-u)^5\) and generate the same function field (both covers of the \(u\)-line have degree 20). Its inertia triple \((4,5,11)\) is equivalent to \((1,4,15)\) after multiplying by \(11\) modulo \(20\) and permuting. [Aoki, *Tokyo J. Math.* 27 (2004), 313–335, p. 327](https://projecteuclid.org/journals/tokyo-journal-of-mathematics/volume-27/issue-2/The-Hodge-Conjecture-for-The-Jacobian-Varieties-of-Generalized-Catalan/10.3836/tjm/1244208392.pdf#page=15) gives the simplicity of that Fermat factor and the conjugate CM type \(\{1,3,7,11\}\). [Booher and Pries, *Supersingular curves via the Shimura–Taniyama method*, arXiv:2503.04878v2 (2025), Table 1](https://arxiv.org/html/2503.04878v2#S4) list the same triple for their classification of supersingular reductions.

The obstruction here is that rational linear independence does not see the unequal \(3+1\) multiplicities of the two embeddings of \(\mathbb Q(i)\) on the tangent space. The logarithms lie in one endomorphism line. Thus the example does not contradict the endomorphism-independence hypotheses in [Waldschmidt (1979), Conjecture 6.2.1](https://www.numdam.org/article/AST_1979__69-70__7_0.pdf#page=99) or [Goel (2026), Theorem 1.5](https://hexagonmath.org/pdf/2612.01642v1#page=5). Goel's §6 also discusses a different CM period obstruction (the product of scalar eigenperiods on an anti-Weyl fourfold). The present relation concerns four full logarithm vectors on one simple \(A\), and occurs with nontorsion algebraic points as well. It does not refute the real-density statement motivating the 1994 question or Lang's separate two-generator special case. Neither construction addresses the special mixed tuple singled out for the density application, with three periods and one logarithm of a nontorsion point.

**AI usage.** OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the argument and prepared this draft. The proof is an ordinary mathematical proof, not a Lean formalization.

# A weakly enabling ideal that is not enabling

Alexey Kravatskiy  
Research led by OpenAI Dot

A weakly enabling two-sided ideal need not be enabling. We give an example in the endomorphism ring of a countably generated free module over the ring of continuous real functions on the unit interval. The ideal consists of maps factoring through finite free modules. Weak enabling follows from finite-coordinate projections; enabling fails at an indecomposable projective direct summand that is not finitely generated.

## The question

All rings are associative and unital, and ideals are two-sided. Following Diesl, Dittmer and Nielsen ([2016, DOI:10.1142/S0219498816501127](https://doi.org/10.1142/S0219498816501127)), an ideal $I$ of $R$ is *enabling* if whenever $e^2=e\in R$ and $x-e\in I$, there exists an idempotent $f\in xR$ with $f-e\in I$. It is *weakly enabling* when this condition is required only for $e=1$.

The converse of the evident implication from enabling to weakly enabling was left open by Alkan, Nicholson and Özcan ([2011, DOI:10.1016/j.jpaa.2010.11.001](https://doi.org/10.1016/j.jpaa.2010.11.001)), p. 10 of their [author manuscript](https://drive.google.com/file/d/1fDpbZMVvDrCvXdAcAjtKP7AFHLSZdFYW/view). Their Theorem 21 identifies weak enabling with being a left or right partial summand, and Theorem 25 establishes the converse under the left SSP hypothesis. The question was explicit in Question 7.3 on p. 11 of the [author preprint of Diesl, Dittmer and Nielsen](https://mathdept.byu.edu/~pace/Enabling_web.pdf#page=11), received in 2015 and published in 2016:

> Is there an example of an ideal which is weakly enabling but not enabling?

**Theorem.** There is an associative unital ring $R$ with a proper two-sided ideal $I$ that is weakly enabling but not enabling.

The construction below combines a variation on the classical Kaplansky projective module (Lam, Example 2.12D; Weibel, Exercise I.2.15) with the finite-coordinate ideal of an endomorphism ring.

## 1. A projective module with no nontrivial idempotent endomorphism

Let A=C([0,1],R) be the ring of continuous real-valued functions under pointwise operations, U=(0,1), and let P be the A-ideal of functions with compact support contained in U. Equivalently, such a function vanishes on a neighborhood of each endpoint of [0,1]. It is not finitely generated: for any finite list of elements their supports have a union that is compact inside U, so every A-linear combination vanishes off that union, whereas P contains a nonzero bump function around any given point of U.

Here is an explicit splitting into a free module. Put d(t)=min(t,1−t); take θ₀=0 and, for n≥1,



$$
\theta_n(t)=\min\{1,\max\{0,n\,d(t)-1\}\}.
$$



The functions θ_n belong to P and increase pointwise to 1 on U, with θ_n eventually equal to 1 on each compact subset of U. Define φ_n=θ_n−θ_{n−1}≥0 and g_n=√φ_n∈P. Then the family φ_n is locally finite on U in the following strong form: for every compact K⊂U, only finitely many φ_n are nonzero anywhere on K. Also $\sum_n\phi_n(t)=1$ for t∈U. With $F=\bigoplus_{n\ge1}A$, define A-linear maps



$$
j:P\longrightarrow F,\qquad j(p)=(g_np)_{n\ge1},
\qquad
r:F\longrightarrow P,\qquad r((a_n))=\sum_n g_n a_n.
$$



For each p the first sequence has finite support, by compactness of supp(p); the second sum is finite by definition of F. Since $rj(p)=\sum_n g_n^2p=p$ on U and both sides vanish at the endpoints, rj=id_P. Thus P is countably generated projective and j identifies it with a direct summand $j(P)=eF$ of F, where $e=jr$ is idempotent in $\operatorname{End}_A(F)$. This establishes all needed facts constructively.

We claim that $\operatorname{End}_A(P)\cong C(U,\mathbb R)$, and in particular it has only the idempotents 0 and 1. For an A-linear endomorphism $T:P\to P$, and any t∈U, choose q∈P with q(t)≠0 and put $m(t)=T(q)(t)/q(t)$. For arbitrary p∈P, A-linearity and commutativity give



$$
qT(p)=T(qp)=pT(q).
$$



Therefore $T(p)(t)=m(t)p(t)$ for every p, and m(t) is independent of the choice of q (choose other q' in the identity). On an open neighborhood where q is nonzero, m=T(q)/q is continuous, so m is continuous throughout U. Conversely multiplication by any m∈C(U,R) maps each compactly supported p∈P to a continuous function of compact support inside U, extended by zero to the endpoints. This correspondence is a ring isomorphism. If m²=m, then m takes values only in {0,1}, and is constant because U is connected. Thus End_A(P) has no nontrivial idempotents; equivalently P is indecomposable. This argument also explains why the non-finite-generation property is compatible with projectivity.

## 2. A weakly enabling ideal

Take $R=\operatorname{End}_A(F)$, with multiplication by composition (ab=a∘b). Let



$$
I=\{i\in R: i \text{ factors through } A^n\text{ for some finite }n\}.
$$



This is an additive subgroup because two factorizations can be added by factoring through their finite direct sum. It is stable under composition on either side by R, so it is a two-sided ideal. Equivalently every image i(F) lies in a fixed finite coordinate summand of F: one implication follows because the finitely many images of the standard basis vectors of A^n have finite union of coordinate supports; conversely if the image lies in A^J for finite J, the inclusion through that summand gives a factorization. In the column-finite matrix presentation of R, I is the ideal of matrices with only finitely many nonzero rows. It contains each projection onto a finite set of coordinates. It is proper since the identity map of F has image F, not a finitely generated coordinate summand.

Given i∈I, choose a finite coordinate projection p∈I with pi=i, by the image characterization. For x=1−i, we have (1−p)i=0 and (1−p)x=1−p. Set



$$
f=x(1-p).
$$



Then $f^2=x(1-p)x(1-p)=x(1-p)^2=f$, and f∈xR. Moreover $f-1=-i-p+ip\in I$. This proves weak enabling on the exact right-sided convention in DDN, for every x≡1 mod I. The left-sided version also holds directly: $1-p=(1-p)x\in Rx$ is idempotent and is congruent to 1 mod I. No regularity or exchange hypothesis is imposed on the ring.

## 3. Failure of enabling

Use the idempotent $e=jr$ from Section 1. The corner ring eRe is isomorphic to $\operatorname{End}_A(P)$ by restriction to $eF=j(P)$, or by $u\mapsto ruj$ with inverse $T\mapsto jTr$. Hence its only idempotents are 0 and e. Also e∉I. Indeed if $e=ab$ factors through $A^n$ with $a:A^n\to F,\ b:F\to A^n$, then $ea:A^n\to eF$ is surjective, because $eab=e^2=e$. This would make eF≅P finitely generated, a contradiction.

Fix $t_0\in U$ and a function h∈P with h(t₀)=1 (for example a piecewise linear compactly supported bump). Denote by $m_h:P\to P$ multiplication by h and put $i=jm_hr\in eRe$. The map $m_h$ factors through A itself: $P\hookrightarrow A$, followed by $a\mapsto ha\in P$. Therefore i∈I. Put



$$
x=e-i=j(1-m_h)r .
$$



Then x≡e mod I and ex=xe=x. On eF≅P the map x is multiplication by $1-h$, which is not surjective: every element of its image vanishes at t₀, but some element of P has value 1 at t₀. In fact x(F)=j((1-h)P) is a proper subset of eF.

Suppose enabling held for this x and e. Then an idempotent f∈xR would satisfy f−e∈I. Since ex=x, we have ef=f. Thus $g=fe$ lies in eRe (sandwiching it by e fixes it) and



$$
g^2=fefe=f(ef)e=f^2e=fe=g.
$$



Also $g-e=(f-e)e\in I$. The only idempotents in eRe are 0 and e, and the first would imply e∈I. Consequently g=e. But f∈xR implies $fe\in xR$, hence e∈xR. Write e=xy for y∈R; then e(F)⊂x(F), impossible because x(F) is a proper subset of e(F). This contradiction proves that I is not enabling.

The construction therefore gives the exact requested ideal. Notice that the obstruction is at a genuine existing idempotent e, not at an idempotent of the quotient which fails to lift. The weak property at 1 holds for every x congruent to 1, and the full property fails at the explicitly specified e. No claim concerns the two separate adjacent questions.

## 4. Relation to earlier work

The projectivity of ideals of continuous functions supported away from an endpoint is a classical example due to Kaplansky, presented by Lam and Weibel. We use a version vanishing near both endpoints and give the explicit splitting to make the non-finite-generation and indecomposability transparent. The finite-row ideal of a column-finite matrix ring also has established precedents. Diesl, Dittmer and Nielsen (Theorem 6.11) use it in a smaller eventually-banded ring over a field in a perspectivity example, while Khurana, Lam and Nielsen (Remark 3.10) use the full column-finite ring over a division ring in a unit-lifting example. The latter ring is regular, so its ideals are enabling. The construction here uses the continuous-function base to obtain a non-finitely-generated projective corner with no nontrivial idempotent endomorphism. A finite-factor compression of this corner fails enabling while the finite-row ideal remains weakly enabling.

For additional special cases see Hiremath and Hegde (Propositions 2.17 and 3.1), concerning idempotent-free and uniquely $I$-clean situations. Altun Özarslan (2021) investigates lifting in formal triangular matrix rings; the abstract describes that different scope (the full text was not accessible for comparison). The present construction addresses only existence of an individual weakly enabling, non-enabling ideal. It does not answer Questions 7.1 or 7.2 of Diesl, Dittmer and Nielsen, nor the stronger problem from Alkan, Nicholson and Özcan concerning rings in which every ideal is weakly enabling.

## References

1. M. Alkan, W. K. Nicholson and A. Ç. Özcan. *Strong lifting splits*. Journal of Pure and Applied Algebra 215(8), 1879–1888 (2011). [DOI:10.1016/j.jpaa.2010.11.001](https://doi.org/10.1016/j.jpaa.2010.11.001).
2. A. J. Diesl, S. J. Dittmer and P. P. Nielsen. *Idempotent lifting and ring extensions*. Journal of Algebra and Its Applications 15(6), 1650112 (2016). [DOI:10.1142/S0219498816501127](https://doi.org/10.1142/S0219498816501127). [Author manuscript, Question 7.3, p. 11](https://mathdept.byu.edu/~pace/Enabling_web.pdf#page=11).
3. T. Y. Lam. *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer (1999), Example 2.12D. [DOI:10.1007/978-1-4612-0525-8](https://doi.org/10.1007/978-1-4612-0525-8).
4. C. A. Weibel. [*The K-book: An Introduction to Algebraic K-theory*](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf#page=25), Graduate Studies in Mathematics 145, AMS (2013), Ch. I, Exercise 2.15, p. 17.
5. D. Khurana, T. Y. Lam and P. P. Nielsen. *An ensemble of idempotent lifting hypotheses*. Journal of Pure and Applied Algebra 222(6), 1489–1511 (2018). [DOI:10.1016/j.jpaa.2017.07.008](https://doi.org/10.1016/j.jpaa.2017.07.008).
6. V. A. Hiremath and S. Hegde. *Using ideals to provide a unified approach to uniquely clean rings*. Journal of the Australian Mathematical Society 96(2), 258–274 (2014). [DOI:10.1017/S1446788713000591](https://doi.org/10.1017/S1446788713000591).
7. M. Altun Özarslan. *Lifting properties of formal triangular matrix rings*. RACSAM 115, article 104 (2021). [DOI:10.1007/s13398-021-01044-0](https://doi.org/10.1007/s13398-021-01044-0).

## AI Usage

OpenAI Dot developed the proof and prepared the mathematical exposition.

## AI Reviewers

An independent OpenAI Dot agent checked the complete mathematical proof, the exact primary question and its scope, and the relevant prior work.

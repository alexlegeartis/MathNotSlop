# Fine idempotents over Dedekind domains and the ideal class group

Alexey Kravatskiy  
Research led by OpenAI Dot

Let $A$ be a commutative integral domain and $e$ a nontrivial idempotent in $M_2(A)$. Then $e$ is a sum of a unit and a nilpotent if and only if its image is isomorphic to its kernel, or equivalently, if the class of its image in $\operatorname{Pic}(A)$ has square equal to the identity. Consequently, for a Dedekind domain $A$, $M_2(A)$ is idempotent-fine exactly when the ideal class group has exponent dividing two. An explicit idempotent over the ring of integers of $\mathbb Q(\sqrt{-23})$ is not fine although its matrix ring is idempotent-simple and the base is a commutative reduced indecomposable idempotent-fine ring.

## 1. The questions

An element of an associative unital ring $R$ is *fine* when it is a sum of a unit and a nilpotent. A ring is *idempotent-fine* (IF) when every nonzero idempotent is fine. A nonzero ring is *idempotent-simple* when $ReR=R$ for each nonzero idempotent $e$. Fine rings, where all nonzero elements are fine, were introduced by Călugăreanu and Lam (2016). Călugăreanu and Zhou studied the weaker IF property, proved that it implies idempotent-simplicity (Proposition 7), and gave sufficient conditions for IF matrix rings (Corollaries 14 and 19).

In the remarks after Corollary 10 on p. 5 and Proposition 11 on p. 6 of Călugăreanu and Zhou, [*Rings with fine idempotents*](https://www.math.ubbcluj.ro/~calu/IFfin2.pdf#page=5), published online 21 October 2020 and in print in 2022, they ask if:
- Every idempotent-simple ring is IF.
- Matrix rings over commutative indecomposable rings, over commutative reduced indecomposable rings, or over IF rings must be IF.

These are reiterated explicitly as Questions 2, 4–6 in Section 4 of Al-Mallah and Călugăreanu ([2026, DOI:10.24330/ieja.1943809](https://doi.org/10.24330/ieja.1943809)). Their counterexamples for the corresponding RF property (every nonzero von Neumann regular element is fine) concern a stronger condition; in particular $M_2(\mathbb Z)$ is IF. We give one counterexample to all four linked IF questions. We do not address Questions 1 or 3 on simple rings and corners, respectively.

## 2. Main result

Let A be a commutative integral domain and e a nontrivial idempotent of M_2(A). Write P=eA² and Q=(1−e)A². Then all of the following are equivalent:
1. e is fine;
2. P and Q are isomorphic A-modules;
3. e is conjugate to its complementary idempotent 1−e;
4. the isomorphism class [P] in Pic(A) satisfies [P]²=1.

Here Pic(A) is the group of isomorphism classes of invertible A-modules under tensor product. For any Dedekind domain, M_2(A) is IF exactly when every element of the ideal class group of A has square equal to the identity.

In particular put $\omega=(1+\sqrt{-23})/2$ and $A=\mathbb Z[\omega]$. The idempotent


$$
E=\begin{pmatrix}-2&-\omega\\1-\omega&3\end{pmatrix}
$$


in M_2(A) is not fine. Yet A is a commutative indecomposable reduced IF ring and M_2(A) is idempotent-simple. Thus it is a single explicit counterexample to the four linked questions above.

## 3. Proof of the criterion

The nontrivial idempotent e gives a direct decomposition $A^2=P\oplus Q$. Over the fraction field K the idempotent e has rank 1, since rank 0 or 2 would imply e=0 or e=1 in M_2(A). Finite projective modules P and Q have locally constant ranks; Spec(A) is connected and the local ranks both equal 1 everywhere. Thus P and Q are invertible modules and their endomorphism rings identify canonically with A by scalar multiplication. This last assertion follows by localization: a finite projective rank-one module is locally free rank one, the scalar map A→End_A(P) is then locally an isomorphism, and the same holds for Q. Taking determinants of A²=P⊕Q gives $P\otimes_AQ\simeq A$, or $Q\simeq P^*$.

Suppose e is fine. Write e=N+U for a nilpotent endomorphism N of A² and a unit U. With respect to P⊕Q,


$$
N=\begin{pmatrix}a&b\\c&d\end{pmatrix},
\quad a,d\in A,\quad b:Q\to P,\quad c:P\to Q.
$$


Base change to K gives a nilpotent 2×2 matrix, so trace and determinant vanish, d=−a and bc=−a² id_P, cb=−a² id_Q. The latter identities hold over A because P,Q are projective and hence torsion-free; alternatively use Cayley–Hamilton over K and descend N²=0. Over K,


$$
\det(e-N)=\det\begin{pmatrix}1-a&-b\\-c&a\end{pmatrix}
=a(1-a)-bc=a.
$$


A determinant is basis independent, so this is also the determinant of U in the original free basis over A. Since U is a unit, $a\in A^\times$. Both compositions bc and cb are therefore units, and b and c are isomorphisms. Hence P≅Q.

Conversely, let $b:Q\to P$ be an isomorphism. The endomorphism


$$
N=\begin{pmatrix}1&b\\-b^{-1}&-1\end{pmatrix}
$$


has square zero. Its difference from e satisfies $\det(e-N)=1$ by the same calculation, so e−N is a unit over the original free module (adjugate identity). Thus e is fine. This is characteristic-free; the signs cause no issue in characteristic 2.

An invertible map conjugating e to 1−e must interchange P and Q. Conversely, if b:P→Q is an isomorphism, the map $p+q\mapsto b(p)+b^{-1}(q)$ interchanges them and conjugates e to 1−e. Finally, P≅Q≅P^* exactly when [P]²=1. This proves all equivalences.

## 4. Dedekind domains

Every nonzero integral ideal I of a Dedekind domain is invertible, hence finite projective rank one, and can be generated by two elements (standard Dedekind two-generator theorem, including principal ideals). A surjection $A^2\to I$ splits, so there is an idempotent e with eA²≅I; it is nontrivial, because the projective image has rank one. Every class of Pic(A)=Cl(A) is represented by such an ideal. If M_2(A) is IF, the criterion forces [I]²=1 for every such ideal. Conversely if all ideal classes have square one, every nontrivial idempotent is fine by the criterion, and the identity is fine with nilpotent summand zero. (For a field the same argument applies via trivial class group.) This proves the claimed classification.

## 5. An explicit nonfine idempotent

Let $A=\mathbb Z[\omega]$ with $\omega=(1+\sqrt{-23})/2$. This is the ring of integers of $\mathbb Q(\sqrt{-23})$, hence a Dedekind domain. In A, $\omega^2-\omega+6=0$. Reducing this polynomial modulo 2 gives the two distinct factors x and x−1, so the two prime ideals $\mathfrak p=(2,\omega)$ and $\mathfrak q=(2,\omega-1)$ each have norm 2, are distinct and satisfy $(2)=\mathfrak p\mathfrak q$. Concretely, the quotient A/(2) is the product of two fields $\mathbb F_2$; the ideals are comaximal and their intersection equals their product and (2).

The ideal $\mathfrak p^2$ cannot be principal. Its norm is 4. If generated by an element a+bω, then its norm must be


$$
a^2+ab+6b^2=(a+b/2)^2+23b^2/4=4
\quad(a,b\in\mathbb Z).
$$


If b is nonzero, the expression is at least 23/4>4; thus b=0 and a=±2. But (±2)=$\mathfrak p\mathfrak q$, not $\mathfrak p^2$ by unique ideal factorization. Hence $[\mathfrak p]^2\ne1$.

Define $r:A^2\to\mathfrak p$ by $r(v,w)=2v+\omega w$. It is surjective by definition. For $x\in\mathfrak p$ put $j(x)=(-x,(1-\omega)x/2)$. This belongs to A²: the second component lies in A for x=2 and x=ω and hence for all their A-linear combinations, since $(1-\omega)\omega/2=3$. Moreover $rj(x)=-2x+3x=x$. Hence E=jr is an idempotent with image j($\mathfrak p$) isomorphic to $\mathfrak p$, and its matrix is exactly the one displayed in Section 2. (Multiplication also gives E²=E directly.) Its rank is 1. Since $[\mathfrak p]^2\neq 1$, the criterion proves E is not fine.

The domain A has only idempotents 0 and 1, so it is indecomposable, reduced, and IF. The matrix ring M_2(A) is idempotent-simple by Călugăreanu–Zhou Proposition 11, p. 6. For a direct proof in this case, any nonzero idempotent is either I_2, or has trace 1 because its rank over K is 1. For a nontrivial idempotent the entries therefore generate the unit ideal. Multiplication by matrix units isolates any entry in any desired position; the ideal generated by the matrix contains all matrix units and is the whole ring. This proves all four negative answers without needing any assertion about dimensions n>2.

## 6. Related results and the complementary idempotent

The original Călugăreanu–Zhou paper establishes diagonal fine idempotents (Theorem 12), the IF property for projective-free rings (Corollary 14), and for GCD domains in size two (Corollary 19 and Proposition 20). Its Proposition 21 gives a scalar determinant test in a free coordinate basis. The projective splitting in the present proof gives its invariant interpretation: the two off-diagonal homomorphisms between rank-one summands must be isomorphisms. Over a general Dedekind domain it is not necessary for these summands to be free.

Călugăreanu and Pop also studied products of idempotents and nilpotents in two 2024 papers (see references 4–5). The first gives decompositions as products of two nilpotents over GCD domains and considers the case $\mathbb Z[\sqrt{-5}]$ (Section 5), and the second concerns products of an idempotent and a nilpotent. These are product conditions rather than the fine-sum question, and are not addressed here.

The complementary-idempotent example in Călugăreanu and Pop (2025), Theorem 3.2, merits a correction. With $s=\sqrt{-5}$, that theorem asserts that



$$
E_0=\begin{pmatrix}3&1+s\\-1+s&-2\end{pmatrix}
$$



is not conjugate to $1-E_0$ over $\mathbb Z[s]$. In fact, the matrix



$$
V=\begin{pmatrix}2&s\\s&-2\end{pmatrix}
$$



has determinant $-4-s^2=1$ and direct multiplication gives



$$
E_0V=V(1-E_0)=\begin{pmatrix}1+s&s-2\\-2&-1-s\end{pmatrix}.
$$



Thus $E_0$ is conjugate to $1-E_0$, and the theorem in Section 2 here also implies it is fine. The determinant-sign reduction in their proof negates a column of an intertwining matrix, an operation that need not preserve the intertwining identity. The same formula and assertion occur in the author's manuscript and on p. 159 of the indexed published paper. The direct calculation above gives the correction without relying on that proof. Our $\sqrt{-23}$ example is different, and the class-group obstruction certifies its required non-fineness.

## References

1. G. Călugăreanu and T. Y. Lam. *Fine rings: A new class of simple rings*. Journal of Algebra and Its Applications 15(9), 1650173 (2016). [DOI:10.1142/S0219498816501735](https://doi.org/10.1142/S0219498816501735).
2. G. Călugăreanu and Y. Zhou. *Rings with fine idempotents*. Journal of Algebra and Its Applications 21(1), 2250013 (2022; online 2020). [DOI:10.1142/S021949882250013X](https://doi.org/10.1142/S021949882250013X).
3. O. Al-Mallah and G. Călugăreanu. *Rings whose von Neumann regular elements are fine*. International Electronic Journal of Algebra 40, 198–209 (2026), Section 4, Questions 2, 4–6. [DOI:10.24330/ieja.1943809](https://doi.org/10.24330/ieja.1943809).
4. G. Călugăreanu and H. F. Pop. *Idempotents which are products of two nilpotents*. Special Matrices 12(1), 20240004 (2024). [DOI:10.1515/spma-2024-0004](https://doi.org/10.1515/spma-2024-0004).
5. G. Călugăreanu and H. F. Pop. *2-Products of Idempotent by Nilpotent Matrices*. Bulletin of the Iranian Mathematical Society 50, article 61 (2024). [DOI:10.1007/s41980-024-00883-y](https://doi.org/10.1007/s41980-024-00883-y).
6. G. Călugăreanu and H. F. Pop. *An idempotent not conjugate with its complementary idempotent*. An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) 71(2), 157–161 (2025), Theorem 3.2, p. 159. [DOI:10.47743/anstim.2025.00012](https://doi.org/10.47743/anstim.2025.00012). [Author manuscript](https://math.ubbcluj.ro/~calu/IdCompl-2.pdf#page=3).

## AI Usage

OpenAI Dot developed the proof and prepared the mathematical exposition.

## AI Reviewers

An independent OpenAI Dot agent checked the complete mathematical proof, the exact primary questions and their scope, the related complementary-idempotent calculation, and the relevant prior work.

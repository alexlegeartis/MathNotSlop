# Ayad–Bouchenna–Kihel’s Prime-Splitting Conjecture (2017)

**OpenSmallProblems. Alexey Kravatskiy · 15 December 2026.**

## Abstract

We give an explicit counterexample to Conjecture 3.10 of Ayad, Bouchenna and Kihel (2017). At $p=3$, two biquadratic number fields have different splitting types but the same count, $57$, of residue classes whose lifts have index divisible by $3$. The prime is not a common index divisor in either field. This is the only admissible collision among special splitting types in degree four, and degree four is minimal. A second counterexample occurs at $p=2$ in two abelian octic fields.

## 1. The conjecture and a counting lemma

Let $K$ be a number field of degree $n$ with ring of integers $\mathcal O_K$. For $\theta\in\mathcal O_K$, put $I(\theta)=[\mathcal O_K:\mathbb Z[\theta]]$ if $\theta$ is primitive over $\mathbb Q$, and $I(\theta)=0$ otherwise. Define

$$
\mu_K(p)=\#\{\bar\theta\in\mathcal O_K/p\mathcal O_K:p\mid I(\theta)\}.
$$

A prime is a *common index divisor* if it divides $I(\theta)$ for every primitive integral $\theta$. A splitting type is *special* if all primes over $p$ have the same ramification index $e$ and residue degree $f$; write $r$ for their number, so that $n=efr$. In their [Conjecture 3.10, p. 210][ABK], Ayad, Bouchenna and Kihel asked whether, for two degree-$n$ fields with $n\ge3$, equality of $\mu_K(p)$ determines their common parameters when both splittings are special and $p$ is not a common index divisor. The answer is negative.

**Lemma.** The number $p^n-\mu_K(p)$ is the number of generators of $\mathcal O_K/p\mathcal O_K$ as a unital $\mathbb F_p$-algebra. For a special type $(e,f,r)$ it is

$$
G_p(e,f,r)=f^r(N_p(f))_r
\begin{cases}
1,&e=1,\\
(p^f-1)^r p^{rf(e-2)},&e\ge2,
\end{cases}
\tag{1}
$$

where $N_p(f)$ is the number of monic irreducible polynomials of degree $f$ over $\mathbb F_p$, and $(a)_r=a(a-1)\cdots(a-r+1)$ is taken to be zero for $r>a$.

*Proof.* In an integral basis of $\mathcal O_K$, the determinant of the columns $1,\theta,\ldots,\theta^{n-1}$ has absolute value $I(\theta)$, including zero for nonprimitive $\theta$. Its reduction is nonzero exactly when the powers span $\mathcal O_K/p\mathcal O_K$, proving the first claim. In particular, a generator modulo $p$ has primitive lifts with $p\nmid I(\theta)$.

By the Chinese remainder theorem the quotient in the special case is a product of $r$ rings isomorphic to $\mathbb F_{p^f}[t]/(t^e)$. Indeed each local factor has characteristic $p$, contains the residue field as the unique lifts of the roots of $X^{p^f}-X$, and every element has a unique expansion of length $e$ in a uniformizer. A generator in one factor must have residue of degree $f$. If $e\ge2$ its coefficient of $t$ must be nonzero: the irreducible polynomial of the residue is separable, so its value at that element has $t$-adic order one exactly in this case. The annihilating polynomial of smallest degree is then the $e$-th power of the irreducible polynomial of the residue. Generation of the product requires these irreducible polynomials to be distinct by the polynomial Chinese remainder theorem. There are $(N_p(f))_r$ ordered choices of polynomials and $f$ roots per choice. When $e\ge2$, one can choose any nonzero coefficient of $t$ and arbitrary $e-2$ higher coefficients. This gives (1), the special-type case of [ABK, Theorem 3.2][ABK]. $\square$

## 2. Quartic counterexample

**Theorem 1.** Let $K=\mathbb Q(\sqrt7,\sqrt2)$ and $K'=\mathbb Q(\sqrt7,\sqrt3)$. Their splitting types at $3$ are $(1,2,2)$ and $(2,1,2)$, respectively, but

$$
\mu_K(3)=\mu_{K'}(3)=57 .
$$


*Proof.* Both fields are biquadratic. The two simple roots of $T^2-7$ modulo $3$ lift to $\mathbb Q_3$, so $\mathbb Q(\sqrt7)\otimes_{\mathbb Q}\mathbb Q_3=\mathbb Q_3^2$. Over each factor, $T^2-2$ has irreducible reduction and gives the unramified quadratic extension, whereas $T^2-3$ is Eisenstein and gives a totally ramified quadratic extension. Consequently

$$
\mathcal O_K/3\mathcal O_K\simeq\mathbb F_9^2,\qquad
\mathcal O_{K'}/3\mathcal O_{K'}\simeq
\big(\mathbb F_3[t]/(t^2)\big)^2.
$$

In the first ring there are six choices for the first component outside $\mathbb F_3$, and four for the second after excluding the two conjugates of the first. In the second ring the two constant terms must be distinct and each coefficient of $t$ must be nonzero. The generator counts are $6\cdot4=24$ and $3\cdot2\cdot 2^2=24$. Both rings have $3^4=81$ elements, so $\mu=57$ in both cases, and the positive generator counts show that $3$ is not a common index divisor. $\square$

Table 3.1 in the original paper already gives the polynomial counts underlying this example. They are
$\mu_{(1,2,2)}=2p^3+p^2-2p$ and
$\mu_{(2,1,2)}=3p^3-3p^2+p$, whose difference is $-p(p-1)(p-3)$. The two explicit fields realize the coincidence at $p=3$.

**Corollary 2.** Degree four is the smallest possible counterexample within the conjecture, and among quartic special splitting types the displayed unordered pair at $p=3$ is the only collision with nonzero generator count.

*Proof.* The three cubic types $(1,3,1),(3,1,1),(1,1,3)$ have generator counts $p^3-p,\ p^2(p-1),\ p(p-1)(p-2)$, in strictly decreasing order for every prime when positive. Formula (1) gives the six quartic possibilities:

$$
\begin{array}{c|l}
(e,f,r)&p^4-\mu_K(p)\\ \hline
(1,4,1)&p^4-p^2\\
(4,1,1)&p^3(p-1)\\
(2,2,1)&(p^2-p)(p^2-1)\\
(1,2,2)&(p^2-p)(p^2-p-2)\\
(2,1,2)&p(p-1)^3\\
(1,1,4)&p(p-1)(p-2)(p-3)
\end{array}
$$

For $p\ge3$ the first three strictly decrease and exceed the middle two, which in turn exceed the last whenever it is positive. The difference between the $(1,2,2)$ and $(2,1,2)$ generator counts is $p(p-1)(p-3)$. At $p=2$ the fourth and sixth counts are zero and the remaining counts are $12,8,6,2$. $\square$

## 3. An octic counterexample at 2

**Proposition 3.** The fields $\mathbb Q(\zeta_{17})^+$ and $\mathbb Q(\zeta_{24})$ have $\mu(2)=160$, are not subject to a common index divisor at $2$, and have respective types $(1,4,2)$ and $(4,2,1)$.

*Proof.* The first field is the maximal real subfield of $\mathbb Q(\zeta_{17})$. The residue degree of $2$ is the order of $2$ in $(\mathbb Z/17\mathbb Z)^\times/\{\pm1\}$, which is four since $2^4\equiv-1\bmod17$ and no smaller positive exponent gives either sign. Hence the quotient algebra is $\mathbb F_{16}^2$. There are three irreducible quartics over $\mathbb F_2$, giving $4^2\cdot3\cdot2=96$ generators. In the second field $\zeta_3$ gives the unramified quadratic extension of $\mathbb Q_2$ and $\zeta_8-1$ is Eisenstein of degree four over it, with polynomial $(T+1)^4+1$. The quotient algebra is $\mathbb F_4[t]/(t^4)$; it has $2\cdot3\cdot4^2=96$ generators. The two quotients each have $2^8=256$ elements. $\square$

## Prior work and scope

The formula and quartic count polynomials are due to Ayad, Bouchenna and Kihel; the note gives the explicit counterexamples and the low-degree comparison. The same authors' *Indices in a number field II*, [DOI 10.1142/S1793042118501750][ABK2], concerns a subgroup/order property for $p\ge n$; it is not the small-prime assertion considered here. Bayad and Seddik, *On the indices in number fields and their computation for small degrees* (2021), [DOI 10.2298/AADM2000032B][BS], Example 3, gave a counterexample to the distinct 2011 conjecture about a count $\rho_K(p)$ derived from fixed divisors of characteristic polynomials. The present counterexamples concern the count $\mu_K(p)$ of non-generating residue classes in [ABK, Conjecture 3.10][ABK], not that earlier $\rho$ count.

## AI usage

OpenAI Dot assisted with finding the count collision, constructing realizing fields, checking the generator counts and preparing the note. The proof is elementary and does not use a recent external conjecture or automated proof checker.

[ABK]: https://www.numdam.org/item/10.5802/jtnb.976.pdf#page=11 "M. Ayad, R. Bouchenna and O. Kihel, Indices in a Number Field, J. Théor. Nombres Bordeaux 29 (2017), 201–216, doi:10.5802/jtnb.976"
[ABK2]: https://doi.org/10.1142/S1793042118501750
[BS]: https://doi.org/10.2298/AADM2000032B

# Brenti’s three real-rootedness conjectures for symmetric-function specializations (1993)

We give explicit counterexamples to both universal real-rootedness conjectures of Brenti (1993) for the normalized monomial and Schur specializations. The monomial example is indexed by $(7,4,3,1)$; the Schur example by $(10,7,5)$. Exact symmetric-function identities produce small integer polynomials, whose nonreal roots are certified by Descartes's rule and a cubic discriminant. We also settle the hook conjecture affirmatively by identifying the reciprocal normalized Schur hook with the descent polynomial of permutations having a prescribed increasing prefix. The latter is an $s$-Eulerian polynomial, so the general theorem of Savage and Visontai applies.

## Original questions

> Brenti's Conjectures 5.1 and 5.2 assert real-rootedness of the normalized polynomials $M_\lambda(x)$ and $S_\lambda(x)$, respectively, for every partition $\lambda$. Conjecture 5.3 asks for nonnegative coefficients and real-rootedness in the hook case.

Source: [Brenti (1993), Conjectures 5.1–5.3, p. 25](https://msp.org/pjm/1993/157-1/pjm-v157-n1-p01-p.pdf#page=26).

## Setup
In ([Brenti 1993](https://doi.org/10.2140/pjm.1993.157.1)), the ring homomorphism $\xi$ satisfies $\xi(e_j)=(1-x)^{j-1}/j!$ for $j\geq1$. Put $A_0=1$ and $A_j(x)=\sum_{\pi\in\mathfrak S_j}x^{1+\mathrm{des}(\pi)}$ for $j\geq1$. Its Theorems 4.1--4.2 give
$
 P_j:=\xi(p_j)=\frac{A_{j-1}}{(j-1)!},\qquad
 H_j:=\xi(h_j)=\frac{A_j}{xj!}\quad(j\geq1).
$
Here $H_0=1$ and $H_j=0$ for negative $j$. To evaluate these polynomials one may start from $A_1=x$ and use
$A_j=jxA_{j-1}+x(1-x)A'_{j-1}$.
Brenti's normalization is
$
 \xi(m_\lambda)=\frac{(-1)^{\ell(\lambda)-1}(x-1)^{q(\lambda)}}{|\lambda|!}M_\lambda,\quad
 \xi(s_\lambda)=\frac{(-1)^{|\beta(\lambda)|}(x-1)^{p(\lambda)}}{|\lambda|!}S_\lambda,
$
with $M_\lambda(1),S_\lambda(1)\ne0$.

## Counterexample to Conjecture 5.1
For distinct positive parts, the monomial specialization is the sum over set partitions $\mathcal Q$ of the index set, with term
$\prod_{B\in\mathcal Q}(-1)^{|B|-1}(|B|-1)!\,P_{\sum_{i\in B}\lambda_i}$.
This is Möbius inversion of variable-index coincidence. For $\lambda=(7,4,3,1)$ it reads
$\begin{aligned}
 \xi(m_\lambda)={}&P_7P_4P_3P_1
 -(P_{11}P_3P_1+P_{10}P_4P_1+P_8P_4P_3\\
 &+P_7^2P_1+P_7P_5P_3+P_7P_4^2)
 +(P_{11}P_4+P_{10}P_5+P_8P_7)\\
 &+2(P_{14}P_1+P_{12}P_3+P_{11}P_4+P_8P_7)-6P_{15}.
\end{aligned}$
The Eulerian recurrence gives $15!\,\xi(m_\lambda)=-30x(x-1)^8F(x)$, where
$
 F(x)=3x^5+978x^4+517x^3+14027x^2-3502x-11 .
$
Since $F(1)=12012$ and $\ell(\lambda)=4$, $M_\lambda=30xF$.

The coefficient signs of $F$ have exactly one change, and $F(0)<0$, so there is exactly one positive root. Let $G(t)=F(-t)$. For the two negative-axis intervals we compute
$\begin{aligned}
 (1+t)^5G(t/(1+t))={}&17976t^5+55978t^4+62466t^3\\
 &+27925t^2+3447t-11,\\
 G(t+1)={}&-3t^5+963t^4+3365t^3+18314t^2\\
 &+33902t+17976.
\end{aligned}$
Each polynomial has one sign change and opposite signs at zero and positive infinity. Thus $G$ has exactly one root in each of $(0,1)$ and $(1,\infty)$, and $G(0),G(1)\ne0$. The quintic has exactly three real roots, counting multiplicity. Its remaining two roots are nonreal.

## Counterexample to Conjecture 5.2
For $\lambda=(10,7,5)$, the ordinary Jacobi--Trudi identity gives
$
 \xi(s_\lambda)=\det\begin{pmatrix}
 H_{10}&H_{11}&H_{12}\\H_6&H_7&H_8\\H_3&H_4&H_5
 \end{pmatrix}.
$
Expansion yields
$
 \xi(s_\lambda)=\frac{(x-1)^{12}(x+1)}{579400335360000}Q(x),
$
$
 Q(x)=21x^6+10x^5-22189x^4-288324x^3-22189x^2+10x+21.
$
Independently, dual Jacobi--Trudi on $\lambda'=(3,3,3,3,3,2,2,1,1,1)$ factors out $(1-x)^{12}$, leaving the determinant whose $ij$-entry, for $k=\lambda'_i-i+j$, is $1/k!$ when $k>0$, $1-x$ when $k=0$, and zero otherwise. This gives the same factorization. Here $\beta(\lambda)=0$, $Q(1)=-332640$, so $S_\lambda=1939938(x+1)Q(x)$.

The identity $Q(x)=x^3C(x+x^{-1})$ holds for $x\ne0$, with
$
 C(y)=21y^3+10y^2-22252y-288344 .
$
Its discriminant is $-40149550679040$. Thus $C$ has one real root and two nonreal roots. Since $C(2)<0$, its unique real root is greater than 2, yielding precisely two real positive preimages under $x\mapsto x+x^{-1}$. Each of the two nonreal roots of $C$ has two nonreal preimages. As $Q(0)\ne0$, this proves the claimed nonreal roots and refutes Conjecture 5.2.

## The hook conjecture
Let $n=a+b$, with $a\ge1,b\ge0$, and $\lambda=(a,1^b)$. Put $U_j=A_j/x$ for $j\ge1$. The hook Jacobi--Trudi formula and the classical identity
$U_j=(1-x)^{j+1}\sum_{m\ge1}m^jx^{m-1}$ give
$\begin{aligned}
 n!\xi(s_\lambda)
 &=\sum_{i=0}^{b-1}(-1)^i\binom n{b-i}(1-x)^{b-i-1}U_{a+i}
       +(-1)^b U_n\\
 &=(1-x)^n\sum_{m\ge1}f(m)x^{m-1},
\end{aligned}$
where, by cancellation of the powers of $m$ of degree at least $a$ in
$
 f(m)=\sum_{i=0}^{b-1}(-1)^i\binom n{a+i}m^{a+i}
       +(-1)^b\bigl(m^n-(m-1)^n\bigr),
$
we have $f(m)=\sum_{j=0}^{a-1}(-1)^{a-1-j}\binom njm^j$.
Define $T=n!\xi(s_\lambda)/(1-x)^b$. Since $U_j$ is reciprocal of degree $j-1$, this expression shows that $T$ is a polynomial of degree at most $a-1$, and its reciprocal of degree $a-1$ is
$
 R(x)=x^{a-1}T(1/x)
 =(1-x)^a\sum_{m\ge0}\left(\sum_{j=0}^{a-1}\binom nj m^j\right)x^m .
$
Here $0^0=1$: the $j=0$ term follows directly from the geometric series, while $j\ge1$ follows from the Eulerian series and reciprocity above.

We claim
$
 R(x)=\sum_{\pi\in\mathfrak S_n,\ \pi_1<\cdots<\pi_{b+1}}x^{\mathrm{des}(\pi)}.
$
To see this, insert any number of bars in the $a$ gaps after positions $b+1,\dots,n$, requiring a bar at each descent (the last gap allows terminal bars). For a fixed admissible permutation the generating series is $x^{\mathrm{des}(\pi)}/(1-x)^a$. Equivalently, $m$ bars give $m+1$ ordered boxes of labels, first box containing at least $b+1$ labels, other boxes possibly empty, and each box sorted increasingly. For exactly $j$ labels outside the first box there are $\binom njm^j$ assignments. Summing proves the claim. In particular $R(1)>0$ and its degree is $a-1$, attainable by an increasing prefix ending at the maximum followed by a decreasing suffix. Since $|\beta(\lambda)|=b$, the source normalization yields $p(\lambda)=b$ and $S_\lambda=T$, with nonnegative coefficients.

Encode a permutation by $e_i=\#\{j<i:\pi_j>\pi_i\}$, a bijection onto the inversion sequences $0\le e_i<i$. Descents of $\pi$ correspond exactly to $e_i/i<e_{i+1}/(i+1)$: if $\pi_i>\pi_{i+1}$, then $e_{i+1}\ge e_i+1$, whereas if $\pi_i<\pi_{i+1}$, then $e_{i+1}\le e_i$. The increasing prefix forces $e_1=\cdots=e_{b+1}=0$. Dropping these entries produces an unrestricted $s$-inversion sequence with $s=(b+2,\dots,n)$, including its ascent from initial zero. Thus $R$ is its $s$-Eulerian polynomial. Savage and Visontai's general theorem ([Savage and Visontai, Theorem 1.1](https://arxiv.org/abs/1208.3831)) supplies real-rootedness. The case $a=1$ is the constant polynomial $1$. The reciprocal $S_\lambda$ has only real zeros.

For $a\ge2$, Brenti's own Theorem 4.25 gives $\xi(m_{(a,1^b)})=x\,\xi(s_{(a-1,1^b)})$, hence $M_{(a,1^b)}=n x S_{(a-1,1^b)}$. For $a=1$, $m_{(1^n)}=e_n$ and $M=1$. Thus the monomial hook case is also affirmative, and the claimed log-concavity and unimodality follow from nonnegative coefficients and real-rootedness.

## Related Work
The specialization, its normalizations, the Eulerian substitutions, and partial cases are from Brenti ([Brenti 1993](https://doi.org/10.2140/pjm.1993.157.1)). These explicit partitions refute its two numbered universal assertions; no claim is made about smallest counterexamples. Brenti's Theorem 4.11 already supplies a transformed ordered-partition interpretation of the hooks, and Theorem 4.25 relates the monomial and Schur hooks. Our restricted-permutation identity reduces the third conjecture to the general real-rootedness theorem of Savage and Visontai, rather than a new real-rootedness mechanism. Their article also resolves a different Brenti conjecture, about Coxeter Eulerian polynomials.

## AI Usage

OpenAI Dot developed the exact counterexamples, analytical root certificates and hook reduction.

## AI Reviewers

Independent OpenAI Dot review checked the source, calculated both polynomials independently, and verified the hook reduction. No human peer review or Lean formalization is claimed.

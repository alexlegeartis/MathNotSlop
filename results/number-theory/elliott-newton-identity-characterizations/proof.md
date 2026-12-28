# Characterizations of linear iteration by Newton-basis identities (2014)

One grouped original question. Exact source: Jesse Elliott, Newton Basis Relations and Applications to Integer-Valued Polynomials and q-Binomial Coefficients, Integers 14 (2014), A38, published 5 August 2014, printed p15 Corollary 4.4 and Problem 4.5, https://math.colgate.edu/~integers/o38/o38.pdf#page=15 (visual primary checked). Field K arbitrary, infinite distinct sequence a=(a_i)_{i>=0}. The source asks necessary and sufficient conditions on a separately for each of the four displayed identities, in particular whether each characterizes linear iterative sequences.

Theorem. Each identity, individually for all its specified indices, holds if and only if a is a linear iterative sequence: a_{i+1}=A+q a_i with fixed A,q∈K. In normalized coordinates a_0=0,a_1=1 this means a_{i+1}=1+q a_i, q=a_2−1. Distinctness remains a standing hypothesis. No claim on Problems 1.11 or other questions. The sufficiency is Elliott's Corollary 4.4; here all four converses are established.

Notation. Put P_n(x)=∏_{j=0}^{n−1}(x−a_j), F_n=P_n(a_n), B_n(x)=P_n(x)/F_n, P_0=F_0=B_0=1. Let [m,n,l] be coefficient of B_l in B_mB_n. Multinomial [k;k_1,...,k_s]_a=F_k/(∏F_{k_i}) when k=sum k_i. Define X_n=F_n/F_{n−1}, Y_n=a_n/X_n for n≥1; all nonzero after normalization by source Lemma 2.6. Then F_1=a_1=1. Set q=a_2−1, so a_2=1+q and q,q+1 nonzero.

The four source identities are, with l=m+n−r, max(m,n)≤l≤m+n (equivalently 0≤r≤min(m,n)):
(I) [m,n,l]= F_{2l−m−n}/(F_{l−m}F_{l−n}) B_r(a_l).
(II) [m,n,l]= F_l F_r/(F_m F_n) B_r(a_m)B_r(a_n).
(III) B_r(a_m)B_r(a_n)=F_mF_nF_{m+n−2r}/(F_r F_l F_{m−r}F_{n−r}) B_r(a_l).
(IV) the same equation (III) multiplied through by F_{m+n}/(F_mF_n); equivalence since all factors nonzero.

**Identity II.** For m=2,n≥2,l=n+1 the monic coefficient of P_{n+1} in P_2P_n is a_n+a_{n+1}−1, by expanding P_2 around the two next Newton factors. Indeed P_2=(x−a_n)(x−a_{n+1})+(a_n+a_{n+1}−1)(x−a_n)+P_2(a_n). The normalized coefficient [2,n,n+1] is this monic coefficient times F_{n+1}/(F_2F_n). II gives the same factor times a_2 a_n. Cancellation gives a_{n+1}=1+q a_n, also true n=0,1 by definition.

**Identities III/IV.** Set r=1, m,n≥1 in III. Cancelling factorials gives
a_m a_n=X_m X_n a_{m+n−1}/X_{m+n−1}.
Thus Y_mY_n=Y_{m+n−1}, Y_1=1,Y_2=1/q, so Y_n=q^{1−n}, X_n=q^{n−1}a_n for every n≥1. In particular
F_n=q^{n(n−1)/2}∏_{i=1}^n a_i.                         (1)
At r=2, m,n≥2, put l=m+n−2 and substitute these X factors. Since B_2(a_m)=a_m(a_m−1)/F_2, cancellation gives
(a_m−1)(a_n−1)=q a_{m−1}a_{n−1}(a_l−1)/a_{l−1}.
Equivalently Z_mZ_n=Z_{m+n−2}, Z_n=(a_n−1)/(q a_{n−1}), and Z_2=1. With s=Z_3, Z_n=s^{n−2}, hence
a_n=1+q s^{n−2}a_{n−1} (n≥2).                             (2)
From (1) at n=3, after cancelling a_3, (a_3−1)(a_3−a_2)=q^3 a_2. Substitution of (2) yields (s−1)((q+1)s+q)=0. Thus s=1 is the desired sequence. In the other branch s=−q/(q+1) and a_3=1−q², a_4=−(q²+1)(q²−q−1)/(q+1). The difference in the divided version of (1) for n=4 equals
∏_{j=1}^3(a_4−a_j)−q^6∏_{j=1}^3 a_j
=2q^6(q−1)(2q+1)^2(q²+1)/(q+1)^3.
This rational identity is checked simply by multiplying the three factors, and all denominators are powers of q+1. If char K≠2, the difference must vanish. q=1 implies a_3=0, while q²+1=0 implies a_4=0; each contradicts distinctness. If 2q+1=0, s=1 already. In char K=2 use instead the divided form of (1) at n=5:
D_5=∏_{j=1}^4(a_5−a_j)−q^{10}∏_{j=1}^4 a_j=0.
As a rational function of q over F_2, using (2) with s=q/(q+1), it is not identically zero: evaluate in F_8=F_2[z]/(z³+z+1) at q=z. Then (a_0,...,a_5)=(0,1,z+1,z²+1,z,z) and D_5=z²+1≠0. The repeated a_4=a_5 in this specialization is harmless: D_5 is an already cross-multiplied rational expression with only powers of q+1 in the denominator, not a division by F_i evaluated at the specialization. Consequently a solution with char K=2 in this branch has q algebraic over F_2. Equation (2) puts every a_n in the finite field F_2(q), contradicting infinitude of the distinct sequence. This proves III and IV.

**Identity I.** First a forced recurrence. Write S_N=∑_{i=0}^{N−1} a_i. For m+n=N+1, the coefficient of P_N in P_m P_n is S_{N+1}−S_m−S_n by comparing the second-highest coefficient. Formula I with r=1 gives
S_{N+1}−S_m−S_n=X_m X_n Y_N.                               (3)
For N≥5 compare (m,n)=(2,N−1) and (3,N−2). Their left sides differ by a_2−a_{N−2}≠0. Thus the denominator below is nonzero and both a_N,Y_N are forced by the preceding prefix:
Y_N=(a_2−a_{N−2})/(X_2 X_{N−1}−X_3 X_{N−2}),
a_N=X_2 X_{N−1}Y_N−a_{N−1}+1.                              (4)
If the prefix through N−1 equals C_i=∑_{j=0}^{i−1}q^j, then for j≤N−1, X_j=q^{j−1}C_j (from differences C_j−C_i=q^i C_{j−i}). The expected C_N satisfies (3) for all these m,n with Y_N=q^{1−N}, since S_{m+n}−S_m−S_n=C_m C_n for the C sequence (the identity C_{m+i}−C_i=q^i C_m proves it). No need to evaluate factorials at the potentially repeated C_N. Uniqueness in (4) gives a_N=C_N, and distinctness of the actual sequence then rules out repetitions. It is enough to prove a_3=C_3 and a_4=C_4.

Put b=a_3−1, c=a_4−1, t=b(b+1), u=t(b−q)=F_3, v=q(q+1)=F_2. Distinctness gives b,b+1,b−q,c,c+1,c−q,c−b,q,q+1 all nonzero. Taking (m,n,l)=(2,2,3) in I, using the monic coefficient already computed in II, yields
p=b(b−q)(b+q+1)−v³=(b−q(q+1))B=0,
B=b²+(q²+q+1)b+q²(q+1)².                                   (5)
For l=n+1 and m≤n, evaluation of B_m B_n at a_n and a_{n+1} shows that the normalized coefficient is
[m,n,n+1]=(B_m(a_{n+1})−B_m(a_n)) B_n(a_{n+1}).
Use (m,n,l)=(2,3,4) and (3,3,4) in I. Substituting B_2(1+c)=c(c+1)/v and B_3(1+c)=(c+1)c(c−q)/u yields
f=(c−b)(c+b+1)c(c−q)−u²=0,                                (6)
((1+c)c(c−q)−u)(c−q)−u²=0.                                (7)
Subtracting (6),(7) and dividing by c−q gives 
g=c(t−q(c+1))−u=0.                                        (8)

Here are small exact polynomial certificates for base elimination. In Z[q,b][c], the resultant in c of (6),(8) factors as
Res_c(f,g)= b³(q−b)³(b+1)^4(q²+q−b) R,
R=−b³−b²q²+2b²q−2b²+bq³−bq²+3bq−b+q.                     (9)
These identities are obtained by the Sylvester determinant of a quartic and quadratic; the formula is also checkable by ordinary polynomial division. In the localization where q≠0,
rem_c(f,g)=−b(q−b)(b+1)^2 (h c+k)/q³,
h=b²−bq+b−q²−q,
k=−b³−b²q³+b²q−b²+bq⁴+bq²+bq.                              (10)
All these are exact integer polynomial identities after multiplying by q³; for (9), the order is f,g. No division by a possible zero b or q since distinctness excludes them.

If b=q(q+1), then h=bq²≠0, so (10) forces c. Direct substitution yields c=q(q²+q+1), the required C_4−1. It remains to exclude b≠q(q+1). By (5),(9) we then have B=R=0. Reducing R modulo B gives
rem_b(R,B)=−q(−bq³+2bq−b+3q⁴+5q³+q²−q−1).
Their resultant is
Res_b(B,R)=q³ P(q),
P(q)=q⁹+5q⁸+14q⁷+27q⁶+27q⁵−q⁴−21q³−8q²+3q+2.             (11)
Again this follows by the Sylvester determinant or the displayed remainder and a quadratic resultant. In particular P(q)=0 and P is monic in all characteristics. In positive characteristic p, q is algebraic over F_p, then b is algebraic by its monic quadratic B, and c is algebraic by (8) (leading coefficient −q nonzero). Therefore the entire prefix and then all terms by (4) lie in the finite field F_p(q,b,c), impossible. This also handles p=2,3 and every exceptional coefficient without any assumption about the nonzero remainder of R.

In characteristic zero the following finite exact modular certificate rules out the branch. It is included to avoid numerical or approximate elimination. Work first in A=Z_(3)[Q]/(P(Q)), a free rank-nine Z_(3)-module, where Z_(3) is the ring of rationals with denominator not divisible by 3. An element with reduction coprime to P mod 3 is a unit of A: multiplication has invertible reduction, hence determinant a unit, so multiplication is bijective and 1 has a preimage. Any root q of P in a characteristic-zero field induces a homomorphism A→K by Q↦q. Thus any unit of A maps to a nonzero element of K.

In A, put d=Q³−2Q+1. By rem_b(R,B), b=(3Q⁴+5Q³+Q²−Q−1)/d. By (10), c=−k/h. To see the required d,h units and all subsequent units, the following calculations give complete small residue certificates in F_3[Q]/(Pbar), Pbar=Q⁹−Q⁸−Q⁷−Q⁴+Q²−1. Reduce using Q⁹=Q⁸+Q⁷+Q⁴−Q²+1, and use Euclidean gcd for monic Pbar and each proposed denominator (each gcd below is 1).
d = Q³+Q+1,
b = Q⁸−Q⁷−Q⁶−Q⁵+Q⁴+Q³+Q+1,
h = Q⁷+Q⁶−Q⁵+Q⁴+Q³−Q+1,
c = Q⁸−Q⁷+Q⁵−Q⁴+Q²−Q−1.
These residues are obtained from the two divisions above; their correctness can be checked by multiplying by the stated denominators and reducing. Define a_0=0,a_1=1,a_2=1+Q,a_3=1+b,a_4=1+c in A, F_i=∏_{j<i}(a_i−a_j) for 0≤i≤4, X_i=F_i/F_{i−1} (1≤i≤4).
F_0=F_1=1,
F_2=Q²+Q,
F_3=−Q⁸−Q⁷+Q⁶+Q⁴+1,
F_4=Q⁶+Q⁵−Q⁴−Q³−Q+1.
The required denominators F_0,F_1,F_2,F_3 are units by gcd. Let Δ=X_2 X_4−X_3², Y=(a_2−a_3)/Δ and x=X_2 X_4 Y−a_4+1 as forced by (4). Their residues are
Δ=−Q⁸+Q⁷−Q⁶−Q⁵+Q²−1,
Y=−Q⁸+Q⁷+Q⁶+Q⁵+Q⁴,
x=−Q⁷−Q⁶+Q⁵−Q⁴−Q³−Q²+Q.
Both Δ and Y have gcd 1 with Pbar, so they too are units. The final required identity Y= a_5 F_4/F_5 from (4) and its definition forces
D=∏_{j=1}^4(x−a_j)−F_4/Y=0.
The residue is
Dbar=−Q⁸−Q⁶+Q⁵+Q⁴−Q²+Q−1.
Its monic gcd with Pbar is 1. Hence D is a unit in A, mapping to a unit/nonzero in K, contradiction. This proves the branch excluded in characteristic zero. It also explains why no irreducibility assumption on P, numerical root testing, or hidden denominator exclusion is required. All modular table rows are verified by the stated polynomial arithmetic and exact gcd, and the two resultants of degrees ≤4 and ≤3 in their eliminated variables are exact small symbolic certificates. We conclude b=q(q+1), c=q(q²+q+1), hence the full sequence is linear iterative by (4).


## Related Work and Attribution
Elliott's Corollary 4.4 establishes sufficiency; this proof establishes the four individual converses. No claim concerns Problem 1.11.

## AI Usage
OpenAI Dot developed this mathematical argument and its exact elimination certificates.

## AI Reviewers
Independent OpenAI Dot researcher verified the primary source, proof, and scoped prior search, including exact symbolic identities, nine modular quantities, eight unit gcds and the characteristic-two calculation. No Lean certificate or human referee report is asserted.
